import SeedCore.V5.YangMills.B1RestrictColour
import SeedCore.V5.YangMills.B1RestrictTangent

/-!
# Wariacja Higgsa i wymuszenie chiralne

Energia przestrzenna mierzy różnicę między transportem pola z sąsiada
a polem w początku łącza. Potencjał w każdym węźle ma postać
λ (⟨Φ,Φ⟩ − v²)². Współczynniki i znaki pochodzą z różniczki energii.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair} {K : Mat2}

def constantHiggs (u : SeedPair) : Sites n → Mat2 := fun _ => blochHiggs u

def changeHiggs (Φ D : Sites n → Mat2) (s : ℝ) : Sites n → Mat2 :=
  fun x => Φ x + (s : ℂ) • D x

def higgsPotential (lam v : ℝ) (Φ : Sites n → Mat2) : ℝ :=
  ∑ x, lam * (colourPair (Φ x) (Φ x) - v ^ 2) ^ 2

def AlgSites (D : Sites n → Mat2) : Prop := ∀ x, IsSu2Alg (D x)

theorem changeHiggs_alg {Φ D : Sites n → Mat2} (hΦ : AlgSites Φ) (hD : AlgSites D) (s : ℝ) :
    AlgSites (changeHiggs Φ D s) := by
  intro x
  constructor
  · rw [changeHiggs, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (hΦ x).1,
      (hD x).1, Complex.star_def, Complex.conj_ofReal]
  · rw [changeHiggs, Matrix.trace_add, Matrix.trace_smul, (hΦ x).2, (hD x).2,
      smul_zero, zero_add]

theorem MRate.norm_square_zero {P : ℝ → Mat2} {V : Mat2} (hp : MRate P V 0)
    (hz : P 0 = 0) : HasDerivAt (fun s => colourPair (P s) (P s)) 0 0 := by
  refine ((hp.mul hp).trace_re.div_const 2).congr_deriv ?_
  simp [hz]

theorem higgs_square_rate (u : SeedPair) (K : Mat2) :
    HasDerivAt (fun s : ℝ =>
      colourPair (blochHiggs u + (s : ℂ) • K) (blochHiggs u + (s : ℂ) • K))
      (2 * axis u K) 0 := by
  have h := MRate.line (blochHiggs u) K
  refine ((h.mul h).trace_re.div_const 2).congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.trace_add, Complex.add_re,
    Matrix.trace_mul_comm (blochHiggs u) K, axis, colourPair]
  ring

theorem higgsPotential_rate (hu : normSq u = 1) (lam v : ℝ) (D : Sites n → Mat2) :
    HasDerivAt (fun s => higgsPotential lam v (changeHiggs (constantHiggs u) D s))
      (∑ x, 4 * lam * (1 - v ^ 2) * axis u (D x)) 0 := by
  refine HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_
  refine ((((higgs_square_rate u (D x)).sub_const (v ^ 2)).pow 2).const_mul lam).congr_deriv ?_
  have h : colourPair (blochHiggs u) (blochHiggs u) = 1 := axis_self hu
  simp only [Complex.ofReal_zero, zero_smul, add_zero, h, Nat.cast_ofNat, Nat.reduceSub,
    pow_one]
  ring

theorem onsite_affine (m r gY : ℝ) (Φ K : Mat2) (X : IsoSpinor) (s : ℝ) :
    (jrInner X (onsite m r gY (Φ + (s : ℂ) • K) X)).re =
      (jrInner X (onsite m r gY Φ X)).re + s * (gY * axialSource K X) := by
  simp only [onsite, axialSource, actSpinor_add, actSpinor_smul, jrInner_add, jrInner_smul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem source_zero (X : IsoSpinor) : axialSource 0 X = 0 := by
  simp [axialSource, jrInner, actSpinor_apply, diracInner, pairInner]

theorem colourPair_zero_left (K : Mat2) : colourPair 0 K = 0 := by simp [colourPair]

def scalarResidual (u : SeedPair) (lam v gY : ℝ) (Ψ : DoubletField n)
    (x : Sites n) (K : Mat2) : ℝ :=
  4 * lam * (1 - v ^ 2) * axis u K + gY * axialSource K (Ψ x)

def scalarBalanced (u : SeedPair) (lam v gY : ℝ) (Ψ : DoubletField n) : Prop :=
  ∀ x K, IsSu2Alg K → scalarResidual u lam v gY Ψ x K = 0

/-- Dla czystej linii pozostaje jedno równanie radialne, które obejmuje
również potencjał poza minimum. -/
theorem scalarBalanced_pure (hu : normSq u = 1) (lam v gY : ℝ) (D : DiracField n) :
    scalarBalanced u lam v gY (join u 0 D) ↔
      ∀ x, 4 * lam * (1 - v ^ 2) = gY * (diracInner (D x) (axial (D x))).re := by
  constructor
  · intro h x
    have hh := h x (blochHiggs u) (axis_alg u)
    simp only [scalarResidual, join, Pi.zero_apply, pure_axial hu (axis_alg u),
      axis_self hu] at hh
    linarith
  · intro h x K hK
    simp only [scalarResidual, join, Pi.zero_apply, pure_axial hu hK, h x]
    ring

theorem scalarBalanced_zero (hu : normSq u = 1) (lam v : ℝ) (Ψ : DoubletField n)
    [∀ a, NeZero (n a)] :
    scalarBalanced u lam v 0 Ψ ↔ lam = 0 ∨ v ^ 2 = 1 := by
  constructor
  · intro h
    have hh := h 0 (blochHiggs u) (axis_alg u)
    simp only [scalarResidual, axis_self hu, mul_one, zero_mul, add_zero] at hh
    rcases mul_eq_zero.mp hh with h₁ | h₂
    · exact Or.inl ((mul_eq_zero.mp h₁).resolve_left (by norm_num))
    · exact Or.inr (sub_eq_zero.mp h₂).symm
  · rintro (hl | hv) x K _
    · simp [scalarResidual, hl]
    · simp [scalarResidual, hv]

variable [∀ a, NeZero (n a)]

def higgsSpatial (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) : ℝ :=
  ∑ a, ∑ x, (let R := U a x * Φ (after a x) * (U a x)ᴴ - Φ x
             colourPair R R / 2)

theorem higgsSpatial_zero (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    higgsSpatial (embed u q A) (constantHiggs u) = 0 := by
  have h (a x) := (embed_stabilizes hu q A a x).2
  simp [higgsSpatial, constantHiggs, h, colourPair]

/-- Gradient przestrzenny znika we wszystkich kierunkach, łącznie
z jednoczesnymi zmianami łączy i pola Higgsa. -/
theorem higgsSpatial_rate (hu : normSq u = 1) {q : ℝ} {A : LinkArray n}
    {γ : ℝ → NonAbelianLinks n 2} {Φ : ℝ → Sites n → Mat2}
    (hU : γ 0 = embed u q A) (hΦ : Φ 0 = constantHiggs u)
    {V : NonAbelianLinks n 2} {D : Sites n → Mat2}
    (dU : ∀ a x, MRate (fun s => γ s a x) (V a x) 0)
    (dΦ : ∀ x, MRate (fun s => Φ s x) (D x) 0) :
    HasDerivAt (fun s => higgsSpatial (γ s) (Φ s)) 0 0 := by
  have h (a : Fin 3) (x : Sites n) :
      HasDerivAt (fun s => let R := γ s a x * Φ s (after a x) * (γ s a x)ᴴ - Φ s x
                           colourPair R R / 2) 0 0 := by
    have hp := (((dU a x).mul (dΦ (after a x))).mul (dU a x).adj).sub (dΦ x)
    have hz : γ 0 a x * Φ 0 (after a x) * (γ 0 a x)ᴴ - Φ 0 x = 0 := by
      rw [hU, hΦ, constantHiggs, constantHiggs, (embed_stabilizes hu q A a x).2, sub_self]
    exact ((hp.norm_square_zero hz).div_const 2).congr_deriv (zero_div 2)
  unfold higgsSpatial
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ => h a x).congr_deriv ?_
  simp

/-- Wariacja rzeczywistej energii L5, bez zmieniania sprzężenia chiralnego. -/
theorem jr_higgs_rate (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ D : Sites n → Mat2)
    (Ψ : DoubletField n) :
    HasDerivAt (fun s => jrEnergy m r gY U (changeHiggs Φ D s) Ψ)
      (∑ x, gY * axialSource (D x) (Ψ x)) 0 := by
  simp only [jrEnergy_decomp, changeHiggs, onsite_affine]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_)
  simpa only [one_mul] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const (gY * axialSource (D x) (Ψ x))).const_add
      (jrInner (Ψ x) (onsite m r gY (Φ x) (Ψ x))).re)

def higgsMatter (lam v m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) : ℝ :=
  higgsSpatial U Φ + higgsPotential lam v Φ + jrEnergy m r gY U Φ Ψ

theorem higgsMatter_rate (hu : normSq u = 1) (lam v m r gY q : ℝ)
    (A : LinkArray n) (Ψ : DoubletField n) (D : Sites n → Mat2) :
    HasDerivAt (fun s => higgsMatter lam v m r gY (embed u q A)
      (changeHiggs (constantHiggs u) D s) Ψ)
      (∑ x, scalarResidual u lam v gY Ψ x (D x)) 0 := by
  have h0 : changeHiggs (constantHiggs u) D 0 = constantHiggs u := by
    funext x
    simp [changeHiggs]
  have hw := higgsSpatial_rate hu (γ := fun _ => embed u q A) (Φ := changeHiggs (constantHiggs u) D)
    (V := 0) (D := D) rfl h0 (fun _ _ => MRate.const _ _) (fun _ => MRate.line _ _)
  refine ((hw.add (higgsPotential_rate hu lam v D)).add
    (jr_higgs_rate m r gY _ _ D Ψ)).congr_deriv ?_
  rw [zero_add, ← Finset.sum_add_distrib]
  rfl

/-- Dla Π stale równego zero równanie kanoniczne jest równoważne
punktowemu bilansowi źródła i siły potencjału. -/
theorem frozen_higgs_iff (hu : normSq u = 1) (lam v m r gY q : ℝ)
    (A : LinkArray n) (Ψ : DoubletField n) :
    (∀ D : Sites n → Mat2, AlgSites D → HasDerivAt
      (fun s => higgsMatter lam v m r gY (embed u q A) (changeHiggs (constantHiggs u) D s) Ψ)
      0 0) ↔ scalarBalanced u lam v gY Ψ := by
  constructor
  · intro h x K hK
    let D : Sites n → Mat2 := fun y => if y = x then K else 0
    have hD : AlgSites D := by
      intro y
      by_cases he : y = x
      · simpa only [D, ite_eq_left he] using hK
      · simp [D, he, IsSu2Alg]
    have hs := (higgsMatter_rate hu lam v m r gY q A Ψ D).unique (h D hD)
    rw [Finset.sum_eq_single x] at hs
    · simpa only [D, ite_true] using hs
    · intro y _ hne
      simp [D, hne, scalarResidual, axis, colourPair_zero_left, source_zero]
    · simp
  · intro h D hD
    exact (higgsMatter_rate hu lam v m r gY q A Ψ D).congr_deriv
      (Finset.sum_eq_zero fun x _ => h x (D x) (hD x))

end SeedCore.V5.B1Restrict
