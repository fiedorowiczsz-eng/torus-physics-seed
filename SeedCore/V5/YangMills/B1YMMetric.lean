import SeedCore.V5.YangMills.B1YMColor

set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Przestrzeń fazowa. Pęd elektryczny jest trywializowany przy początku
łącza. Obie składowe pędu korzystają z tej samej rzeczywistej metryki.
Normy topologiczne na produktach to normy maksimum. -/

abbrev Links (n : Fin 3 → ℕ) := NonAbelianLinks n 2
abbrev Scalar (n : Fin 3 → ℕ) := Sites n → Color
abbrev Electric (n : Fin 3 → ℕ) := Fin 3 → Sites n → Color
abbrev Mom (n : Fin 3 → ℕ) := Electric n × Scalar n
abbrev Fields (n : Fin 3 → ℕ) := Links n × Scalar n × DoubletField n
abbrev Phase (n : Fin 3 → ℕ) := Fields n × Mom n

/-- Parametry w jednostkach kratowych. Sprzężenie elektryczne, współczynnik
gradientu i odstęp kraty wynoszą 1. -/
structure Couplings where
  m : ℝ
  r : ℝ
  gY : ℝ
  lam : ℝ
  v : ℝ
  lam_nonneg : 0 ≤ lam

section Duality

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- W skończonym wymiarze nieosobliwa forma dodatnia identyfikuje
wektory z funkcjonałami. Tu nie potrzeba wyboru bazy algebry. -/
def duality (b : X →L[ℝ] X →L[ℝ] ℝ)
    (hp : ∀ x : X, x ≠ 0 → 0 < b x x) : X ≃L[ℝ] (X →L[ℝ] ℝ) := by
  have hi : Function.Injective b.toLinearMap := by
    intro x y he
    change b x = b y at he
    by_contra hn
    have h := hp (x-y) (sub_ne_zero.mpr hn)
    rw [map_sub b, he, sub_self, _root_.zero_apply] at h
    exact (lt_irrefl _ h)
  have he : Module.finrank ℝ X = Module.finrank ℝ (X →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := X) (F' := ℝ)).finrank_eq,
      Module.finrank_linearMap_self]
  exact (LinearEquiv.ofInjectiveOfFinrankEq b.toLinearMap hi he).toContinuousLinearEquiv

theorem duality_inverse (b : X →L[ℝ] X →L[ℝ] ℝ) (hp : ∀ x : X, x ≠ 0 → 0 < b x x)
    (l : X →L[ℝ] ℝ) : b ((duality b hp).symm l) = l :=
  (duality b hp).apply_symm_apply l

def continuousPair (b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) : X →L[ℝ] X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

end Duality

def colorMetric : Color →L[ℝ] Color →L[ℝ] ℝ :=
  continuousPair <| LinearMap.mk₂ ℝ (fun A B : Color => trPair A.val B.val)
    (fun _ _ _ => trPair_add_left _ _ _) (fun c _ _ => trPair_smul_left _ _ c)
    (fun _ _ _ => trPair_add _ _ _) (fun c _ _ => trPair_smul _ _ c)

def colorDual : Color ≃L[ℝ] (Color →L[ℝ] ℝ) :=
  duality colorMetric fun _ hx => trPair_pos hx

theorem colorDual_apply (A B : Color) : colorDual A B = trPair A.val B.val := rfl

theorem color_ext {A B : Color} (h : ∀ C : Color, trPair A.val C.val = trPair B.val C.val) :
    A = B := colorDual.injective (ContinuousLinearMap.ext h)

variable {n : Fin 3 → ℕ}

def momentumForm (p q : Mom n) : ℝ :=
  (∑ a, ∑ x, trPair (p.1 a x).val (q.1 a x).val) +
    ∑ x, trPair (p.2 x).val (q.2 x).val

theorem momentum_comm (p q : Mom n) : momentumForm p q = momentumForm q p := by
  unfold momentumForm
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => trPair_comm _ _
  · exact Finset.sum_congr rfl fun _ _ => trPair_comm _ _

theorem momentum_add (p q w : Mom n) :
    momentumForm p (q + w) = momentumForm p q + momentumForm p w := by
  simp only [momentumForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add,
    trPair_add, Finset.sum_add_distrib]
  ring

theorem momentum_smul (c : ℝ) (p q : Mom n) :
    momentumForm p (c • q) = c • momentumForm p q := by
  simp only [momentumForm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul,
    trPair_smul, smul_eq_mul, ← Finset.mul_sum, mul_add]

/-- Metryka używana do wyznaczania obu sił. -/
def metric : Mom n →L[ℝ] Mom n →L[ℝ] ℝ :=
  continuousPair <| LinearMap.mk₂ ℝ momentumForm
    (by intro p q w; rw [momentum_comm, momentum_add, momentum_comm w p, momentum_comm w q])
    (by intro c p q; rw [momentum_comm, momentum_smul, momentum_comm q p])
    momentum_add (fun c p q => momentum_smul c p q)

theorem metric_apply (p q : Mom n) : metric p q = momentumForm p q := rfl
theorem metric_comm (p q : Mom n) : metric p q = metric q p := momentum_comm _ _

theorem metric_nonneg (p : Mom n) : 0 ≤ metric p p := by
  rw [metric_apply, momentumForm]
  exact add_nonneg
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => trPair_nonneg (p.1 a x))
    (Finset.sum_nonneg fun x _ => trPair_nonneg (p.2 x))

theorem metric_bound (p : Mom n) : ‖p‖ ^ 2 ≤ 2 * metric p p := by
  have h := metric_nonneg p
  let R := Real.sqrt (2 * metric p p)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hs : R ^ 2 = 2 * metric p p := Real.sq_sqrt (by positivity)
  have he (a : Fin 3) : 0 ≤ ∑ x, trPair (p.1 a x).val (p.1 a x).val :=
    Finset.sum_nonneg fun _ _ => trPair_nonneg _
  have hp (x : Sites n) : 0 ≤ trPair (p.2 x).val (p.2 x).val := trPair_nonneg _
  have hb : ‖p‖ ≤ R := by
    rw [Prod.norm_def]
    apply max_le
    · refine (pi_norm_le_iff_of_nonneg hr).mpr fun a =>
        (pi_norm_le_iff_of_nonneg hr).mpr fun x => ?_
      have hl : trPair (p.1 a x).val (p.1 a x).val ≤ metric p p := by
        rw [metric_apply, momentumForm]
        exact le_trans (Finset.single_le_sum (f := fun y => trPair (p.1 a y).val (p.1 a y).val)
          (fun y _ => trPair_nonneg _) (Finset.mem_univ x))
          ((Finset.single_le_sum (fun i _ => he i) (Finset.mem_univ a)).trans
            (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hp i))))
      rw [trPair_color] at hl
      nlinarith
    · refine (pi_norm_le_iff_of_nonneg hr).mpr fun x => ?_
      have hl : trPair (p.2 x).val (p.2 x).val ≤ metric p p := by
        rw [metric_apply, momentumForm]
        exact (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ x)).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => he i)))
      rw [trPair_color] at hl
      nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq hs

theorem metric_pos (p : Mom n) (hp : p ≠ 0) : 0 < metric p p := by
  have hh : 0 < ‖p‖ ^ 2 := by positivity
  linarith [metric_bound p]

def momentumDual : Mom n ≃L[ℝ] (Mom n →L[ℝ] ℝ) := duality metric metric_pos

theorem metric_ext {p q : Mom n} (h : ∀ w : Mom n, metric p w = metric q w) :
    p = q := momentumDual.injective (ContinuousLinearMap.ext h)

/-- Suma kinetyki elektrycznej oraz kinetyki Higgsa. -/
def kinetic (p : Mom n) : ℝ := metric p p / 2

theorem kinetic_bound (p : Mom n) : ‖p‖ ^ 2 ≤ 4 * kinetic p := by
  unfold kinetic
  linarith [metric_bound p]

theorem quadratic_rate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : X →L[ℝ] X →L[ℝ] ℝ) (hb : ∀ x y, b x y = b y x)
    {p : ℝ → X} {v : X} {t : ℝ} (hd : HasDerivAt p v t) :
    HasDerivAt (fun s => b (p s) (p s) / 2) (b v (p t)) t := by
  have h := (b.hasFDerivAt.comp_hasDerivAt t hd).clm_apply hd
  refine (h.div_const 2).congr_deriv ?_
  simp only [Function.comp_apply, hb (p t) v]
  ring

theorem kinetic_rate {p : ℝ → Mom n} {v : Mom n} {t : ℝ} (hd : HasDerivAt p v t) :
    HasDerivAt (fun s => kinetic (p s)) (metric v (p t)) t :=
  quadratic_rate (metric (n := n)) metric_comm hd

end SeedCore.V5.B1YM
