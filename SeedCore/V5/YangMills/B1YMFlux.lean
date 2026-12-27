import SeedCore.V5.YangMills.B1YMGauss
import SeedCore.V5.YangMills.B1YMOrbit

set_option autoImplicit false
set_option maxHeartbeats 400000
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

/-! Sumowanie przez części z transportem oraz pochodna części bozonowej
więzu. Rozdzielamy tożsamość w ustalonej chwili i różniczkowanie w czasie. -/

variable {n : Fin 3 → ℕ}

def testMatrix (K : Color) : Mat2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => trPair M K.val
      map_add' := fun _ _ => trPair_add_left _ _ _
      map_smul' := fun c _ => trPair_smul_left _ _ c }

theorem trPair_sum {ι : Type} [Fintype ι] (A : ι → Mat2) (K : Color) :
    trPair (∑ i, A i) K.val = ∑ i, trPair (A i) K.val :=
  map_sum (testMatrix K) A Finset.univ

theorem trPair_incoming (U : Mat2) (E K : Color) :
    trPair (Uᴴ * E.val * U) K.val = trPair E.val (U * K.val * Uᴴ) := by
  simpa only [conjTranspose_conjTranspose] using trPair_adjoint E.val K.val Uᴴ

theorem trPair_torque (Φ P K : Color) :
    trPair (bracket Φ P).val K.val = trPair P.val (bracket K Φ).val := by
  rw [trPair_comm, ← bracket_pair, trPair_comm]

theorem bracket_rate {Φ P : ℝ → Color} {t : ℝ} {v : Color}
    (hΦ : HasDerivAt Φ (P t) t) (hP : HasDerivAt P v t) :
    HasDerivAt (fun s => (bracket (Φ s) (P s)).val) (bracket (Φ t) v).val t := by
  have ha := color_deriv_iff.mp hΦ
  have hb := color_deriv_iff.mp hP
  refine (((ha.mul hb).sub (hb.mul ha)).const_smul Complex.I).congr_deriv ?_
  unfold bracket
  dsimp only
  rw [add_comm (v.val * (Φ t).val), add_sub_add_left_eq_sub]

variable [∀ a, NeZero (n a)]

def flux (w : Fields n) (p : Mom n) (x : Sites n) : Mat2 :=
  covDivE w.1 p.1 x - (bracket (w.2.1 x) (p.2 x)).val

theorem integration_by_parts (U : Links n) (E : Electric n) (K : Scalar n) :
    (∑ x, trPair (covDivE U E x) (K x).val) =
      ∑ a, ∑ x, (trPair (E a x).val (K x).val -
        trPair (E a x).val (U a x * (K (after a x)).val * (U a x)ᴴ)) := by
  simp only [covDivE, trPair_sum, trPair_sub_left, trPair_incoming]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  let f := fun x => trPair (E a x).val (U a x * (K (after a x)).val * (U a x)ᴴ)
  have he : (∑ x, f (before a x)) = ∑ x, f x :=
    Equiv.sum_comp (translation (n := n) a).symm f
  simp only [f, after_before] at he
  rw [he]

theorem flux_pair (w : Fields n) (p : Mom n)
    (h : ∀ a x, IsUnitaryMat (w.1 a x)) (K : Scalar n) :
    (∑ x, trPair (flux w p x) (K x).val) = -metric p (orbitMom w h K) := by
  simp only [flux, trPair_sub_left, trPair_torque, Finset.sum_sub_distrib]
  rw [integration_by_parts]
  simp only [metric_apply, momentumForm, orbitMom, Submodule.coe_sub, adj,
    trPair_sub, Finset.sum_sub_distrib]
  ring

theorem flux_rate {c : Couplings} {z : ℝ → Phase n} (hd : Evolves c z)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => flux (z s).1 (z s).2 x)
      (flux (z t).1 (force c (z t).1) x) t := by
  have hv : HasDerivAt z ((1 : ℝ) • rhs c (z t)) t := by rw [one_smul]; exact hd t
  have hu (a : Fin 3) (y : Sites n) :
      HasDerivAt (fun s => (z s).1.1 a y)
        (linkSpeed ((z t).1.1 a y) ((z t).2.1 a y)) t := by
    simpa only [one_smul] using scaled_link hv a y
  have hp := ((derivative_prod_iff _ _ _).mp (hd t)).2
  have he (a : Fin 3) (y : Sites n) :
      HasDerivAt (fun s => (z s).2.1 a y) ((force c (z t).1).1 a y) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp hp).1 a) y
  have hP : HasDerivAt (fun s => (z s).2.2 x) ((force c (z t).1).2 x) t :=
    hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp hp).2 x
  have hΦ : HasDerivAt (fun s => (z s).1.2.1 x) ((z t).2.2 x) t := by
    have hg := scaled_higgs hv
    rw [one_smul] at hg
    exact hasDerivAt_pi.mp hg x
  refine HasDerivAt.sub ?_ (bracket_rate hΦ hP)
  exact HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (color_deriv_iff.mp (he a x)).sub
      (incoming_rate (hu a (before a x)) (he a (before a x)))

end SeedCore.V5.B1YM
