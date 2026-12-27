import SeedCore.V5.Unification.GrowthUAccelerationForce

/-!
Sharpness of the polynomial upper bound, by an exact orbit with
nonzero matter. The common spinor phase is rot(12 t³), and the Higgs
coordinate along the unit colour axis is 12 t². All times are real.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

namespace Acceleration

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem colour_eigen (b : Mode) (i : Fin 2) :
    isoActSpinor axis.val (polarised b i) =
      (if i = 0 then (1 : ℂ) else -1) • polarised b i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [axis,fromSeed,blochHiggs_explicit,actSpinor_apply,polarised]

theorem onsite_eigen (b : Mode) (i : Fin 2) (c : ℂ) (q : ℝ) :
    onsiteY b ((pairModel b).y i) (q • axis) (c • polarised b i) =
      (((-3*q : ℝ) : ℂ)) • c • polarised b i := by
  rw [onsiteY,rotated_eigen,Submodule.coe_smul,← Complex.coe_smul q,actSpinor_smul,
    isoAct_complex,colour_eigen]
  simp only [smul_smul]
  congr 1
  fin_cases i <;> norm_num [Model.y,pairModel] <;> ring

theorem frozen_hopping (Φ : Scalar n) (X : IsoSpinor) (x : Sites n) :
    jrDiracH 0 0 0 (fun _ _ => 1) (asMatrices Φ) (fun _ => X) x = 0 := by
  have hh (a : Fin 3) : onSpin (hop 0 (-1) a) X = -onSpin (hop 0 1 a) X := by
    funext j
    simp [onSpin,hop]
  rw [jrDiracH_hopping]
  simp [onsite,actSpinor_one,hh]

def state (n : Fin 3 → ℕ) (b : Mode) (c : ℂ) (q p : ℝ) : World n (Fin 2) :=
  (withPair b c (fun _ _ => 1) (fun _ => q • axis) 0,(0,fun _ => p • axis),0)

theorem spin_term (b : Mode) (c : ℂ) (q p : ℝ) (i : Fin 2) (x : Sites n) :
    spinH (pairModel b) (state n b c q p).1 i x =
      ((-3*q : ℝ) : ℂ) • c • polarised b i := by
  have hv : linksAt (pairModel b) (state n b c q p).1 i = fun _ _ => 1 := by
    funext a y
    simp [state,linksAt,withPair,parallelLink,gridLink_zero]
  rw [spinH,op,Pi.add_apply,hv]
  change jrDiracH 0 0 0 (fun _ _ => 1) (asMatrices (n := n) (fun _ => q • axis))
    (fun _ => c • polarised b i) x +
      onsiteY b ((pairModel b).y i) (q • axis) (c • polarised b i) = _
  rw [frozen_hopping,zero_add,onsite_eigen]

theorem pair_current (b : Mode) (c : ℂ) (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    currentR (pairModel b) (withPair b c U Φ A) = 0 := by
  funext a x
  simp only [currentR,withPair,jrNumber_eval,bondAt,show (pairModel b).c.r = 0 from rfl,
    bond_zero,Complex.zero_im,neg_zero,mul_zero,Finset.sum_const_zero,Pi.zero_apply]

theorem state_speed (b : Mode) {c : ℂ} (h : star c * c = 1) (q p : ℝ) :
    speed (pairModel b) (state n b c q p) =
      (((0,fun _ => p • axis),0,fun i _ =>
        (-Complex.I) • ((-3*q : ℝ) : ℂ) • c • polarised b i),acceleration n,0) := by
  rw [speed]
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext (neg_zero) ?_))
    (Prod.ext (flat_force b h q) ?_)
  · funext a x
    change linkSpeed 1 0 = 0
    simp [linkSpeed]
  · funext i x
    exact congrArg (fun X => (-Complex.I) • X) (spin_term b c q p i x)
  · change magnetic (0 : LinkArray n) - currentR (pairModel b)
      (withPair b c (fun _ _ => 1) (fun _ => q • axis) 0) = 0
    rw [pair_current,sub_zero]
    funext a x
    exact magnetic_zero a x

def orbit (n : Fin 3 → ℕ) (b : Mode) (t : ℝ) : World n (Fin 2) :=
  state n b (rot (12*t^3)) (12*t^2) (24*t)

theorem spin_rate (t : ℝ) (X : IsoSpinor) :
    HasDerivAt (fun r : ℝ => rot (12*r^3) • X)
      ((-Complex.I) • ((-3*(12*t^2) : ℝ) : ℂ) • rot (12*t^3) • X) t := by
  have hθ : HasDerivAt (fun r : ℝ => 12*r^3) (36*t^2) t := by
    refine (((hasDerivAt_id' t).pow 3).const_mul 12).congr_deriv ?_
    ring
  have h := ((hasDerivAt_rot (12*t^3)).scomp t hθ).smul_const X
  refine h.congr_deriv ?_
  simp only [Complex.real_smul,smul_smul]
  congr 1
  push_cast
  ring

/-- Exact, genuinely coupled orbit, for each of the two mass operators. -/
theorem orbit_motion (b : Mode) : Motion (pairModel b) (orbit n b) := by
  intro t
  have hq : HasDerivAt (fun r : ℝ => 12*r^2) (24*t) t := by
    refine (((hasDerivAt_id' t).pow 2).const_mul 12).congr_deriv ?_
    ring
  have hp : HasDerivAt (fun r : ℝ => 24*r) 24 t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul 24
  change HasDerivAt _ (speed (pairModel b) (state n b (rot (12*t^3)) (12*t^2) (24*t))) t
  rw [state_speed b (rot_star_mul_self _)]
  exact (((hasDerivAt_const t (fun _ _ => 1 : Links n)).prodMk
    (hasDerivAt_pi.mpr fun _ => hq.smul_const axis)).prodMk
      ((hasDerivAt_const t (0 : LinkArray n)).prodMk (hasDerivAt_pi.mpr fun i =>
        hasDerivAt_pi.mpr fun _ => spin_rate t (polarised b i)))).prodMk
    (((hasDerivAt_const t (0 : Electric n)).prodMk
      (hasDerivAt_pi.mpr fun _ => hp.smul_const axis)).prodMk
        (hasDerivAt_const t (0 : LinkArray n)))

end Acceleration
end SeedCore.V5.GrowthU
