import SeedCore.L5_CFLInstabilityAndNonlinearFermat
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
Ważony operator optyczny na skończonym torusie SEED.
Mnożenie przez pierwiastek wagi przenosi iloczyn elektryczny do rzeczywistej
przestrzeni euklidesowej. Forma magnetyczna zachowuje czynnik 1/2, bo SEED
sumuje po obu orientacjach każdej plakietki.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants
open scoped RealInnerProductSpace

abbrev State (n : Fin 3 → ℕ) := LinkArray n × LinkArray n
abbrev LinkSpace (n : Fin 3 → ℕ) := EuclideanSpace ℝ (Fin 3 × Sites n)

/-- Dane materiału. Symetria dotyczy zamiany orientacji plakietki w tym samym węźle. -/
structure Medium (n : Fin 3 → ℕ) where
  ne : LinkArray n
  np : PlaqWeight n
  edge_pos : ∀ a x, 0 < ne a x
  face_pos : ∀ a b x, 0 < np a b x
  face_symm : ∀ a b x, np a b x = np b a x

variable {n : Fin 3 → ℕ}

namespace Medium

variable (M : Medium n)

def weight : LinkArray n ≃ₗ[ℝ] LinkSpace n where
  toFun A := WithLp.toLp 2 fun i => Real.sqrt (M.ne i.1 i.2) * A i.1 i.2
  invFun v a x := v (a, x) / Real.sqrt (M.ne a x)
  left_inv A := by
    funext a x
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (M.edge_pos a x)).ne'
  right_inv v := by
    ext ⟨a, x⟩
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (M.edge_pos a x)).ne'
  map_add' A B := by
    ext ⟨a, x⟩
    exact mul_add _ _ _
  map_smul' c A := by
    ext ⟨a, x⟩
    exact mul_left_comm _ _ _

theorem weight_apply (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    M.weight A (a, x) = Real.sqrt (M.ne a x) * A a x := rfl

/-- Kwadrat normy elektrycznej w jednostkach kratowych. -/
def mass (A : LinkArray n) : ℝ := ∑ a, ∑ x, M.ne a x * A a x ^ 2

theorem weight_inner (A B : LinkArray n) :
    ⟪M.weight A, M.weight B⟫ = ∑ a, ∑ x, M.ne a x * A a x * B a x := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Real.inner_apply, weight_apply, weight_apply]
  linear_combination A a x * B a x * Real.sq_sqrt (M.edge_pos a x).le

theorem norm_weight_sq (A : LinkArray n) : ‖M.weight A‖ ^ 2 = M.mass A := by
  rw [← real_inner_self_eq_norm_sq, weight_inner]
  simp only [mass, sq, mul_assoc]

theorem mass_pos {A : LinkArray n} (hA : A ≠ 0) : 0 < M.mass A := by
  rw [← norm_weight_sq]
  have hw : M.weight A ≠ 0 := by
    intro h
    exact hA (M.weight.injective (h.trans (map_zero M.weight).symm))
  exact pow_pos (norm_pos_iff.mpr hw) 2

theorem mass_smul (c : ℝ) (A : LinkArray n) :
    M.mass (c • A) = c ^ 2 * M.mass A := by
  rw [← norm_weight_sq, ← norm_weight_sq, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

variable [∀ a, NeZero (n a)]

/-- Dokładny operator przestrzenny z kroku SEED. -/
def K : Module.End ℝ (LinkArray n) where
  toFun A a x := (M.ne a x)⁻¹ * opticalCurlB M.np A a x
  map_add' A B := by
    funext a x
    simp only [Pi.add_apply, opticalCurlB]
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg ((M.ne a x)⁻¹ * ·) (Finset.sum_congr rfl fun b _ => ?_)
    simp only [flux, Pi.add_apply]
    ring
  map_smul' c A := by
    funext a x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, opticalCurlB]
    rw [mul_left_comm c]
    apply congrArg ((M.ne a x)⁻¹ * ·)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [flux, Pi.smul_apply, smul_eq_mul]
    ring

theorem K_apply (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    M.K A a x = (M.ne a x)⁻¹ * opticalCurlB M.np A a x := rfl

/-- Formuła Greena w iloczynie ważonym. -/
theorem weighted_green (A B : LinkArray n) :
    ⟪M.weight (M.K A), M.weight B⟫ =
      (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ x, flux A a b x * flux B a b x / M.np a b x := by
  rw [weight_inner, optical_ibp M.np M.face_symm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [K_apply, mul_inv_cancel_left₀ (M.edge_pos a x).ne', mul_comm]

theorem weighted_symmetric (A B : LinkArray n) :
    ⟪M.weight (M.K A), M.weight B⟫ = ⟪M.weight A, M.weight (M.K B)⟫ := by
  conv_rhs => rw [real_inner_comm]
  rw [weighted_green, weighted_green]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm])

/-- Dwukrotność części magnetycznej energii. -/
def stiffness (A : LinkArray n) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ x, flux A a b x ^ 2 / M.np a b x

theorem stiffness_eq (A : LinkArray n) :
    M.stiffness A = ⟪M.weight (M.K A), M.weight A⟫ := by
  rw [weighted_green]
  simp only [stiffness, sq]

theorem stiffness_nonneg (A : LinkArray n) : 0 ≤ M.stiffness A :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (M.face_pos a b x).le)

theorem stiffness_smul (c : ℝ) (A : LinkArray n) :
    M.stiffness (c • A) = c ^ 2 * M.stiffness A := by
  rw [stiffness_eq, stiffness_eq, map_smul, map_smul, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem stiffness_of_eigen {P : LinkArray n} {μ : ℝ} (h : M.K P = μ • P) :
    M.stiffness P = μ * M.mass P := by
  rw [stiffness_eq, h, map_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_weight_sq]

theorem energy_eq (A E : LinkArray n) :
    opticalEnergy M.ne M.np A E = (M.mass E + M.stiffness A) / 2 := by
  unfold opticalEnergy mass stiffness
  ring

theorem shadow_eq (dt : ℝ) (A E : LinkArray n) :
    shadowEnergy dt M.ne M.np A E =
      (M.mass E + M.stiffness A - dt ^ 2 / 4 * M.stiffness E) / 2 := by
  rw [shadowEnergy, energy_eq]
  unfold stiffness
  ring

/-- Leżący w jądrze potencjał ma zerowy strumień przez każdą plakietkę. -/
theorem stiffness_zero_iff (A : LinkArray n) :
    M.stiffness A = 0 ↔ ∀ a b x, flux A a b x = 0 := by
  have hn (a b : Fin 3) (x : Sites n) : 0 ≤ flux A a b x ^ 2 / M.np a b x :=
    div_nonneg (sq_nonneg _) (M.face_pos a b x).le
  constructor
  · intro h a b x
    have hs := (mul_eq_zero.mp h).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun y _ => hn i j y).mp hs a (Finset.mem_univ _)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun y _ => hn a j y).mp ha b (Finset.mem_univ _)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hn a b y).mp hb x (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right (M.face_pos a b x).ne')
  · intro h
    simp [stiffness, h]

theorem K_zero_iff (A : LinkArray n) :
    M.K A = 0 ↔ ∀ a b x, flux A a b x = 0 := by
  constructor
  · intro h
    rw [← M.stiffness_zero_iff, stiffness_eq, h, map_zero, inner_zero_left]
  · intro h
    funext a x
    simp [K_apply, opticalCurlB, h]

/-- Każdy mod o niezerowej wartości własnej spełnia ważone prawo Gaussa. -/
theorem gauss_of_eigen {P : LinkArray n} {μ : ℝ} (hμ : μ ≠ 0) (h : M.K P = μ • P)
    (x : Sites n) : opticalGauss M.ne P x = 0 := by
  have hcurl : opticalCurlB M.np P = fun a y => μ * (M.ne a y * P a y) := by
    funext a y
    have he := congrFun (congrFun h a) y
    rw [K_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul] at he
    rw [← mul_left_comm, ← he, mul_inv_cancel_left₀ (M.edge_pos a y).ne']
  have hz := divergence_opticalCurlB_zero M.np M.face_symm P x
  rw [hcurl] at hz
  apply (mul_eq_zero.mp (show μ * opticalGauss M.ne P x = 0 from ?_)).resolve_left hμ
  simpa only [opticalGauss, divergence, diff, Finset.mul_sum, mul_sub] using hz

end Medium
end SeedCore.V5.B5CFL
