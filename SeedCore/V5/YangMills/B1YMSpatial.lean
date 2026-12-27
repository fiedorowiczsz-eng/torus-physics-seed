import SeedCore.V5.YangMills.B1YMEnergy
import SeedCore.V5.YangMills.B1YMTransport

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

/-! Jawna pochodna energii przestrzennej i lokalnego potencjału Higgsa.
Sumowanie przez części obejmuje też okresy długości jeden,
gdzie to samo pole występuje na obu końcach łącza. -/

variable {n : Fin 3 → ℕ}

theorem trPair_rate {A B : ℝ → Mat2} {V W : Mat2} {t : ℝ}
    (ha : HasDerivAt A V t) (hb : HasDerivAt B W t) :
    HasDerivAt (fun u => trPair (A u) (B u))
      (trPair V (B t) + trPair (A t) W) t := by
  refine ((reTrace.hasFDerivAt.comp_hasDerivAt t (ha.mul hb)).div_const 2).congr_deriv ?_
  change (trace (V * B t + A t * W)).re / 2 = _
  rw [trace_add,Complex.add_re,add_div]
  rfl

theorem trPair_square_rate {A : ℝ → Mat2} {V : Mat2} {t : ℝ}
    (ha : HasDerivAt A V t) :
    HasDerivAt (fun u => trPair (A u) (A u) / 2) (trPair (A t) V) t := by
  refine ((trPair_rate ha ha).div_const 2).congr_deriv ?_
  rw [trPair_comm V]
  ring

theorem quartic_rate (c : Couplings) {Φ : ℝ → Scalar n} {Y : Scalar n} {t : ℝ}
    (hd : HasDerivAt Φ Y t) : HasDerivAt (fun u => quartic c (Φ u))
      (∑ x, 4 * c.lam * (trPair (Φ t x).val (Φ t x).val - c.v ^ 2) *
        trPair (Φ t x).val (Y x).val) t := by
  refine HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_
  have h := color_deriv_iff.mp (hasDerivAt_pi.mp hd x)
  refine ((((trPair_rate h h).sub_const (c.v ^ 2)).pow 2).const_mul c.lam).congr_deriv ?_
  rw [trPair_comm (Y x).val]
  ring

variable [∀ a, NeZero (n a)]

theorem covariantDiff_herm (U : Links n) (Φ : Scalar n) (a : Fin 3) (x : Sites n) :
    (covariantDiff U Φ a x)ᴴ = covariantDiff U Φ a x := by
  simp only [covariantDiff,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
    herm,Matrix.mul_assoc]

theorem spatial_curve {U : ℝ → Links n} {Φ : ℝ → Scalar n} {V : Links n} {t : ℝ}
    (hd : ∀ a x, HasDerivAt (fun u => covariantDiff (U u) (Φ u) a x) (V a x) t) :
    HasDerivAt (fun u => spatial (U u) (Φ u))
      (∑ a, ∑ x, trPair (covariantDiff (U t) (Φ t) a x) (V a x)) t := by
  simp only [spatial,covariantDiff_herm]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ => trPair_square_rate (hd a x)

theorem spatial_scalar_rate (U : Links n) {Φ : ℝ → Scalar n} {Y : Scalar n} {t : ℝ}
    (hd : HasDerivAt Φ Y t) : HasDerivAt (fun u => spatial U (Φ u))
      (∑ a, ∑ x, trPair (covariantDiff U (Φ t) a x) (covariantDiff U Y a x)) t := by
  refine spatial_curve (U := fun _ => U) (Φ := Φ) (V := covariantDiff U Y) fun a x => ?_
  have hv (y : Sites n) := color_deriv_iff.mp (hasDerivAt_pi.mp hd y)
  exact (((hv (after a x)).const_mul (U a x)).mul_const (U a x)ᴴ).sub (hv x)

/-- Laplasjan na polu w reprezentacji dołączonej, ze znakiem Δ. -/
def adjointLaplacian (U : Links n) (Φ : Scalar n) (x : Sites n) : Mat2 :=
  ∑ a, (covariantDiff U Φ a x -
    (U a (before a x))ᴴ * covariantDiff U Φ a (before a x) * U a (before a x))

theorem laplacian_neighbors (U : Links n) (Φ : Scalar n)
    (hu : ∀ a x, IsUnitaryMat (U a x)) (x : Sites n) :
    adjointLaplacian U Φ x =
      ∑ a, (U a x * (Φ (after a x)).val * (U a x)ᴴ - (Φ x).val +
        ((U a (before a x))ᴴ * (Φ (before a x)).val * U a (before a x) - (Φ x).val)) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrArg Subtype.val (adj_inverse (hu a (before a x)) (Φ x))
  simp only [adj,conjTranspose_conjTranspose] at h
  simp only [covariantDiff,after_before,Matrix.mul_sub,Matrix.sub_mul,h]
  abel

theorem trPair_laplacian (U : Links n) (Φ : Scalar n) (x : Sites n) (K : Color) :
    trPair (adjointLaplacian U Φ x) K.val =
      ∑ a, (trPair (covariantDiff U Φ a x) K.val -
        trPair (covariantDiff U Φ a (before a x))
          (U a (before a x) * K.val * (U a (before a x))ᴴ)) := by
  have he (A : Fin 3 → Mat2) : trPair (∑ a, A a) K.val = ∑ a, trPair (A a) K.val := by
    simp only [trPair,Finset.sum_mul,trace_sum,Complex.re_sum,Finset.sum_div]
  rw [adjointLaplacian,he]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [trPair_sub_left]
  refine congrArg (fun r : ℝ => trPair (covariantDiff U Φ a x) K.val - r) ?_
  simpa only [conjTranspose_conjTranspose] using
    trPair_adjoint (covariantDiff U Φ a (before a x)) K.val (U a (before a x))ᴴ

theorem spatial_parts (U : Links n) (Φ Y : Scalar n) :
    (∑ a, ∑ x, trPair (covariantDiff U Φ a x) (covariantDiff U Y a x)) =
      -(∑ x, trPair (adjointLaplacian U Φ x) (Y x).val) := by
  simp only [trPair_laplacian]
  rw [Finset.sum_comm (f := fun x a => trPair (covariantDiff U Φ a x) (Y x).val -
    trPair (covariantDiff U Φ a (before a x))
      (U a (before a x) * (Y x).val * (U a (before a x))ᴴ)),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he (x : Sites n) :
      trPair (covariantDiff U Φ a x) (covariantDiff U Y a x) =
        trPair (covariantDiff U Φ a x) (U a x * (Y (after a x)).val * (U a x)ᴴ) -
        trPair (covariantDiff U Φ a x) (Y x).val := trPair_sub _ _ _
  let f := fun x => trPair (covariantDiff U Φ a x) (U a x * (Y (after a x)).val * (U a x)ᴴ)
  have ht : (∑ x, f (before a x)) = ∑ x, f x := Equiv.sum_comp (translation (n := n) a).symm f
  simp only [f,after_before] at ht
  simp only [he,Finset.sum_sub_distrib,ht,neg_sub]

theorem spatial_laplacian_rate (U : Links n) {Φ : ℝ → Scalar n} {Y : Scalar n} {t : ℝ}
    (hd : HasDerivAt Φ Y t) : HasDerivAt (fun u => spatial U (Φ u))
      (-(∑ x, trPair (adjointLaplacian U (Φ t) x) (Y x).val)) t :=
  (spatial_scalar_rate U hd).congr_deriv (spatial_parts U (Φ t) Y)

end SeedCore.V5.B1YM
