import SeedCore.V5.YangMills.B1YMJR

set_option autoImplicit false
set_option maxHeartbeats 350000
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

/-! Hamiltonian SU(2) na okresowym torusie v4 w jednostkach kratowych.
Na każdym wierzchołku trzy pary (a,a+1 mod 3) przebiegają trzy płaszczyzny.
Przyjmujemy współczynnik 1/2 przed działaniem z L3, tj. wkład jednej
plakietki wynosi 1 − Re Tr(P)/2. -/

open scoped ENat

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def wilson (U : Links n) : ℝ :=
  ∑ a : Fin 3, ∑ x, wilsonPlaquetteAction U a (a+1) x / 2

def covariantDiff (U : Links n) (Φ : Scalar n) (a : Fin 3) (x : Sites n) : Mat2 :=
  U a x * (Φ (after a x)).val * (U a x)ᴴ - (Φ x).val

def spatial (U : Links n) (Φ : Scalar n) : ℝ :=
  ∑ a, ∑ x, trPair (covariantDiff U Φ a x)ᴴ (covariantDiff U Φ a x) / 2

omit [∀ a, NeZero (n a)] in
def quartic (c : Couplings) (Φ : Scalar n) : ℝ :=
  ∑ x, c.lam * (trPair (Φ x).val (Φ x).val - c.v ^ 2) ^ 2

def bosonic (c : Couplings) (w : Fields n) : ℝ :=
  wilson w.1 + spatial w.1 w.2.1 + quartic c w.2.1

def potential (c : Couplings) (w : Fields n) : ℝ := bosonic c w + matter c w

def hamiltonian (c : Couplings) (s : Phase n) : ℝ := kinetic s.2 + potential c s.1

theorem wilson_nonneg {U : Links n} (h : ∀ a x, IsUnitaryMat (U a x)) :
    0 ≤ wilson U := by
  unfold wilson
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ =>
    div_nonneg (wilsonActionMat_nonneg (plaquette_unitary h a (a+1) x)) (by norm_num)

theorem spatial_nonneg (U : Links n) (Φ : Scalar n) : 0 ≤ spatial U Φ := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
  rw [trPair_norm]
  positivity

omit [∀ a, NeZero (n a)] in
theorem quartic_nonneg (c : Couplings) (Φ : Scalar n) : 0 ≤ quartic c Φ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg c.lam_nonneg (sq_nonneg _)

theorem bosonic_nonneg (c : Couplings) (w : Fields n) (h : ∀ a x, IsUnitaryMat (w.1 a x)) :
    0 ≤ bosonic c w := add_nonneg
  (add_nonneg (wilson_nonneg h) (spatial_nonneg _ _)) (quartic_nonneg _ _)

section Regularity

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞}

def reTrace : Mat2 →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ))

theorem pair_smooth {A B : X → Mat2} (hA : ContDiff ℝ k A) (hB : ContDiff ℝ k B) :
    ContDiff ℝ k (fun x => trPair (A x) (B x)) :=
  (reTrace.contDiff.comp (hA.mul hB)).div_const 2

theorem wilson_smooth : ContDiff ℝ k (wilson (n := n)) := by
  have h (a : Fin 3) (x : Sites n) : ContDiff ℝ k (fun U : Links n => U a x) := by fun_prop
  refine ContDiff.sum fun a _ => ContDiff.sum fun x _ => ContDiff.div_const ?_ 2
  change ContDiff ℝ k (fun U : Links n => ((2 : ℕ) : ℝ) - reTrace (plaquette U a (a+1) x))
  exact contDiff_const.sub (reTrace.contDiff.comp
    ((((h a x).mul (h (a+1) (after a x))).mul
      (daggerMap.contDiff.comp (h a (after (a+1) x)))).mul
      (daggerMap.contDiff.comp (h (a+1) x))))

theorem spatial_smooth :
    ContDiff ℝ k (fun w : Fields n => spatial w.1 w.2.1) := by
  refine ContDiff.sum fun a _ => ContDiff.sum fun x _ => ContDiff.div_const ?_ 2
  have hu : ContDiff ℝ k (fun w : Fields n => w.1 a x) := by fun_prop
  have hφ (y : Sites n) : ContDiff ℝ k (fun w : Fields n => (w.2.1 y).val) :=
    colorSpace.subtypeL.contDiff.comp
      (show ContDiff ℝ k (fun w : Fields n => w.2.1 y) by fun_prop)
  have he : ContDiff ℝ k (fun w : Fields n => covariantDiff w.1 w.2.1 a x) :=
    ((hu.mul (hφ (after a x))).mul (daggerMap.contDiff.comp hu)).sub (hφ x)
  exact pair_smooth (daggerMap.contDiff.comp he) he

omit [∀ a, NeZero (n a)] in
theorem quartic_smooth (c : Couplings) :
    ContDiff ℝ k (quartic (n := n) c) := by
  refine ContDiff.sum fun x _ => ContDiff.mul contDiff_const (ContDiff.pow ?_ 2)
  have hφ : ContDiff ℝ k (fun Φ : Scalar n => (Φ x).val) :=
    colorSpace.subtypeL.contDiff.comp (show ContDiff ℝ k (fun Φ : Scalar n => Φ x) by fun_prop)
  exact (pair_smooth hφ hφ).sub contDiff_const

theorem bosonic_smooth (c : Couplings) : ContDiff ℝ k (bosonic (n := n) c) :=
  ((wilson_smooth.comp contDiff_fst).add spatial_smooth).add
    ((quartic_smooth c).comp (contDiff_fst.comp contDiff_snd))

theorem potential_smooth (c : Couplings) : ContDiff ℝ k (potential (n := n) c) :=
  (bosonic_smooth c).add (matter_smooth c)

theorem potential_deriv (c : Couplings) (w : Fields n) :
    HasFDerivAt (potential c) (fderiv ℝ (potential c) w) w :=
  ((potential_smooth c (k := 1)).differentiable one_ne_zero w).hasFDerivAt

end Regularity

end SeedCore.V5.B1YM
