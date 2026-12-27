import SeedCore.V5.Sector.LockUShape
import SeedCore.V5.Sector.LockUDynamics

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
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.LockU

/-! The flow argument only uses uniqueness in the *unrestricted* Cauchy
problem.  We never assume that the evolved state remains axial.
E = 0 implies U' = 0, even when the initial central link has negative sign. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q : ℝ}
  {z : ℝ → World n Four} {t₀ : ℝ}

theorem Fixed.velocity {s : World n Four} (h : Fixed s) (c : Couplings) (b : Mode) (q : ℝ) :
    Fixed (speed (quartet c b q) s) := by
  intro k
  rw [← speed_transform, h k]

theorem Fixed.force_zero {s : World n Four} (h : Fixed s) (c : Couplings) (b : Mode) (q : ℝ) :
    (forceU (quartet c b q) s.1).1 = 0 :=
  (h.velocity c b q).electric_zero

theorem Fixed.force_radial {s : World n Four} (h : Fixed s) (c : Couplings) (b : Mode)
    (q : ℝ) : (forceU (quartet c b q) s.1).2 =
      radialField (amplitude (forceU (quartet c b q) s.1).2) :=
  (h.velocity c b q).piH

theorem trajectory_commutes (k : Mirror) (hz : Motion (quartet c b q) z)
    {w : ℝ → World n Four} (hw : Motion (quartet c b q) w)
    (hi : w t₀ = symmetry k (z t₀))
    (hu : ∃! y : ℝ → World n Four, y t₀ = w t₀ ∧ Motion (quartet c b q) y) :
    ∀ t, w t = symmetry k (z t) := by
  have he : w = fun t => symmetry k (z t) :=
    hu.unique ⟨rfl,hw⟩ ⟨hi.symm,motion_transform k hz⟩
  exact fun t => congrFun he t

theorem fixed_propagates (hz : Motion (quartet c b q) z)
    (hu : ∀ y, y t₀ = z t₀ → Motion (quartet c b q) y → y = z)
    (hi : Fixed (z t₀)) (t : ℝ) : Fixed (z t) := by
  intro k
  exact congrFun (hu _ (hi k) (motion_transform k hz)) t

theorem link_rate_zero (hz : Motion (quartet c b q) z) {t : ℝ} (he : (z t).2.1.1 = 0) :
    HasDerivAt (fun u => (z u).1.1.1) 0 t := by
  have h₁ := ((derivative_prod_iff _ _ _).mp (hz t)).1
  have h₂ := ((derivative_prod_iff _ _ _).mp h₁).1
  have h₃ := ((derivative_prod_iff _ _ _).mp h₂).1
  refine h₃.congr_deriv ?_
  change (fun a x => linkSpeed ((z t).1.1.1 a x) ((z t).2.1.1 a x)) = (0 : Links n)
  rw [he]
  funext a x
  simp [linkSpeed]

/-- Every central edge remains at exactly its initial value, no continuity
argument on a chosen angle or division by a coupling is required. -/
theorem fixed_links_constant (hz : Motion (quartet c b q) z)
    (hu : ∀ y, y t₀ = z t₀ → Motion (quartet c b q) y → y = z)
    (hi : Fixed (z t₀)) (t : ℝ) : (z t).1.1.1 = (z t₀).1.1.1 := by
  have hd (u : ℝ) := link_rate_zero hz (fixed_propagates hz hu hi u).electric_zero
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t t₀

theorem fixed_one_propagates (hz : Motion (quartet c b q) z)
    (hu : ∀ y, y t₀ = z t₀ → Motion (quartet c b q) y → y = z)
    (hi : Fixed (z t₀)) (hU : (z t₀).1.1.1 = fun _ _ => 1) (t : ℝ) :
    z t = lock (readP (z t).1.2.2) (readD (z t).1.2.2) (z t).1.2.1 (z t).2.2
      (amplitude (z t).1.1.2) (amplitude (z t).2.1.2) :=
  (fixed_propagates hz hu hi t).eq_lock ((fixed_links_constant hz hu hi t).trans hU)

/-- Initial data only. This statement also fixes the reconstructed
coordinates canonically at every time. -/
theorem lock_propagates (hz : Motion (quartet c b q) z)
    (hu : ∀ y, y t₀ = z t₀ → Motion (quartet c b q) y → y = z)
    {P D : DiracField n} {A E : LinkArray n} {φ πh : Sites n → ℝ}
    (hi : z t₀ = lock P D A E φ πh) (t : ℝ) :
    z t = lock (readP (z t).1.2.2) (readD (z t).1.2.2) (z t).1.2.1 (z t).2.2
      (amplitude (z t).1.1.2) (amplitude (z t).2.1.2) := by
  apply fixed_one_propagates hz hu
  · rw [hi]
    exact lock_fixed P D A E φ πh
  · exact congrArg (fun y : World n Four => y.1.1.1) hi

theorem lock_of_unique_motion (hz : Motion (quartet c b q) z)
    {P D : DiracField n} {A E : LinkArray n} {φ πh : Sites n → ℝ}
    (hi : z t₀ = lock P D A E φ πh)
    (hu : ∃! y : ℝ → World n Four, y t₀ = lock P D A E φ πh ∧ Motion (quartet c b q) y)
    (t : ℝ) : ∃ Pt Dt At Et φt πt, z t = lock Pt Dt At Et φt πt := by
  have hy : ∀ y, y t₀ = z t₀ → Motion (quartet c b q) y → y = z :=
    fun _ e m => hu.unique ⟨e.trans hi,m⟩ ⟨hi,hz⟩
  exact ⟨_,_,_,_,_,_,lock_propagates hz hy hi t⟩

end SeedCore.V5.LockU
