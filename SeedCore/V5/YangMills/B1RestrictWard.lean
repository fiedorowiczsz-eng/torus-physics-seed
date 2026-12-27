import SeedCore.V5.YangMills.B1RestrictForces
import SeedCore.V5.YangMills.B1RestrictHiggs
import SeedCore.V5.YangMills.B1RestrictGauss

/-!
# Zachowanie wszystkich składowych Gaussa na osi

Równanie Warda L5 rozdziela kowariantną dywergencję prądu i lokalny moment
siły Higgsa. Z równań poprzecznych wynika zanik tego momentu oraz redukcja
dywergencji bez postulowania zerowej początkowej gęstości poprzecznej.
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
variable {lam v m r gY q : ℝ} {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}

theorem conjugate_alg {U : Mat2} (hU : IsUnitaryMat U) (hK : IsSu2Alg K) :
    IsSu2Alg (U * K * Uᴴ) := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hK.1, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU.1, Matrix.one_mul, hK.2]

def orbitDirection (u : SeedPair) (K : Mat2) : Mat2 :=
  Complex.I • (K * blochHiggs u - blochHiggs u * K)

theorem orbit_alg (u : SeedPair) (hK : IsSu2Alg K) : IsSu2Alg (orbitDirection u K) := by
  constructor
  · rw [orbitDirection, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hK.1, blochHiggs_hermitian,
      Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  · rw [orbitDirection, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm K,
      sub_self, smul_zero]

theorem orbit_axis (u : SeedPair) (K : Mat2) : axis u (orbitDirection u K) = 0 := by
  have he : (blochHiggs u * K * blochHiggs u).trace =
      (K * blochHiggs u * blochHiggs u).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [axis, colourPair, orbitDirection, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.trace_smul, Matrix.trace_sub, he, sub_self, smul_zero, Complex.zero_re, zero_div]

theorem no_torque {P : DoubletField n} (hs : scalarBalanced u lam v gY P) (hK : IsSu2Alg K)
    (x : Sites n) :
    gY * (jrInner (P x) (isoActSpinor (K * blochHiggs u - blochHiggs u * K)
      (onSpin axial (P x)))).im = 0 := by
  have h := hs x _ (orbit_alg u hK)
  rw [scalarResidual, orbit_axis, mul_zero, zero_add, axialSource, orbitDirection,
    actSpinor_smul, jrInner_smul, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, mul_neg, neg_eq_zero] at h
  exact h

variable [∀ a, NeZero (n a)]

theorem covdiv_axis (hu : normSq u = 1) (hK : IsSu2Alg K)
    {P : DoubletField n} {B : LinkArray n}
    (hj : currentAligned u r (embed u q B) P) (x : Sites n) :
    jrCovDiv K r (embed u q B) P x =
      axis u K * divergence (jrCurrent (blochHiggs u) r (embed u q B) P) x := by
  unfold jrCovDiv divergence diff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hU : IsUnitaryMat (embed u q B a (before a x)) :=
    hopfRot_unitary _ (ne_zero_of_eq_one hu)
  rw [hj a x K hK, hj a (before a x) _ (conjugate_alg hU hK), axis_transport hu, mul_sub]

theorem balanced_density_rate (hu : normSq u = 1) (hK : IsSu2Alg K)
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    (hj : ∀ t, currentAligned u r (embed u q (A t)) (Ψ t))
    (hs : ∀ t, scalarBalanced u lam v gY (Ψ t)) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => colourDensity K (Ψ s x))
      (- (axis u K * divergence (jrCurrent (blochHiggs u) r (embed u q (A t)) (Ψ t)) x)) t := by
  have hU (s a y) : IsUnitaryMat (embed u q (A s) a y) :=
    hopfRot_unitary _ (ne_zero_of_eq_one hu)
  refine (jrCurrent_ward_rate hK.1 hd hU (fun _ _ => blochHiggs_hermitian u) t x).congr_deriv ?_
  rw [no_torque (hs t) hK x, covdiv_axis hu hK (hj t) x, zero_sub]

/-- Gęstość poprzeczna jest stała także przy niezerowym gY. -/
theorem transverse_density_constant (hu : normSq u = 1) (hK : IsSu2Alg K)
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    (hj : ∀ t, currentAligned u r (embed u q (A t)) (Ψ t))
    (hs : ∀ t, scalarBalanced u lam v gY (Ψ t)) (s t : ℝ) (x : Sites n) :
    colourDensity K (Ψ s x) - axis u K * colourDensity (blochHiggs u) (Ψ s x) =
    colourDensity K (Ψ t x) - axis u K * colourDensity (blochHiggs u) (Ψ t x) := by
  have h (τ : ℝ) : HasDerivAt (fun z => colourDensity K (Ψ z x) -
      axis u K * colourDensity (blochHiggs u) (Ψ z x)) 0 τ := by
    refine ((balanced_density_rate hu hK hd hj hs τ x).sub
      ((balanced_density_rate hu (axis_alg u) hd hj hs τ x).const_mul _)).congr_deriv ?_
    rw [axis_self hu, one_mul, mul_neg, sub_self]
  exact is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) s t

/-- Równanie podłużne przy dowolnej sile bezdywergencyjnej. -/
theorem axial_gauss_constant (hu : normSq u = 1)
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    {Z : ℝ → LinkArray n} (hz : ∀ t x, divergence (Z t) x = 0)
    (he : ∀ t a x, HasDerivAt (fun s => E s a x)
      (Z t a x - jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t)
    (b : Sites n → ℝ) (s t : ℝ) :
    jrGauss u q b (Ψ s,A s,E s) = jrGauss u q b (Ψ t,A t,E t) := by
  funext x
  have h (τ : ℝ) : HasDerivAt (fun z => jrGauss u q b (Ψ z,A z,E z) x) 0 τ := by
    let J := jrChargeCurrent u r q (embed u q (A τ)) (Ψ τ)
    have hdiv : HasDerivAt (fun z => divergence (E z) x)
        (divergence (Z τ - J) x) τ :=
      HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
        (he τ a x).sub (he τ a (before a x))
    have hsub : divergence (Z τ - J) x = divergence (Z τ) x - divergence J x := by
      unfold divergence diff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [hsub, hz, zero_sub] at hdiv
    exact (hdiv.sub ((jrCharge_rate hu hd τ x).sub_const (q * b x))).congr_deriv (sub_self _)
  exact is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) s t

def constraintAt (u : SeedPair) (q : ℝ) (b : Sites n → ℝ)
    (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) (t : ℝ) : Prop :=
  gaussLaw q (axisSite u b) (embed u q (A t)) (axisLinks u (E t)) (constantHiggs u) 0 (Ψ t)

/-- Każdy z trzech testów algebry jest stały, również dla niezerowej reszty. -/
theorem constraint_residual_constant (hu : normSq u = 1) (hK : IsSu2Alg K)
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    (hj : ∀ t, currentAligned u r (embed u q (A t)) (Ψ t))
    (hs : ∀ t, scalarBalanced u lam v gY (Ψ t))
    {Z : ℝ → LinkArray n} (hz : ∀ t x, divergence (Z t) x = 0)
    (he : ∀ t a x, HasDerivAt (fun s => E s a x)
      (Z t a x - jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t)
    (b : Sites n → ℝ) (s t : ℝ) (x : Sites n) :
    colourDivergence (embed u q (A s)) (axisLinks u (E s)) K x +
      q * (colourDensity K (Ψ s x) + colourPair K (axisSite u b x)) =
    colourDivergence (embed u q (A t)) (axisLinks u (E t)) K x +
      q * (colourDensity K (Ψ t x) + colourPair K (axisSite u b x)) := by
  rw [gauss_split hu, gauss_split hu, axial_gauss_constant hu hd hz he b s t,
    transverse_density_constant hu hK hd hj hs s t x]

theorem constraint_propagates (hu : normSq u = 1)
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    (hj : ∀ t, currentAligned u r (embed u q (A t)) (Ψ t))
    (hs : ∀ t, scalarBalanced u lam v gY (Ψ t))
    {Z : ℝ → LinkArray n} (hz : ∀ t x, divergence (Z t) x = 0)
    (he : ∀ t a x, HasDerivAt (fun s => E s a x)
      (Z t a x - jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t)
    (b : Sites n → ℝ) {s : ℝ} (h₀ : constraintAt u q b Ψ A E s) (t : ℝ) :
    constraintAt u q b Ψ A E t := by
  simp only [constraintAt, gaussLaw, Pi.zero_apply, colourPair_zero_left, mul_zero,
    sub_zero] at h₀ ⊢
  intro x K hK
  rw [constraint_residual_constant hu hK hd hj hs hz he b t s x, h₀ x K hK]

end SeedCore.V5.B1Restrict
