import SeedCore.V5.Sector.UniLocked
import SeedCore.V5.Sector.UniRadialTotal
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
namespace SeedCore.V5.Product

open SeedCore.V5.Onset

variable {n : Fin 3 → ℕ}

def lockDerivative : RadialState n →L[ℝ] World n Four :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => embedDir (toWorld 0) (toDir Y)
      map_add' := by
        intro X Y
        have h (x y : RadialState n) :
            toWorld (x + y) = toWorld x + embedDir (toWorld 0) (toDir y) :=
          subtract_state x y
        have he := h 0 (X+Y)
        rw [← add_assoc,h,h] at he
        exact (add_left_cancel (by rw [add_assoc] at he; exact he)).symm
      map_smul' := by
        intro c X
        rw [scale_dir,embedDir_smul]
        rfl }

theorem lock_affine (X : RadialState n) :
    toWorld X = lockDerivative X + toWorld 0 := by
  have he := subtract_state (0 : RadialState n) X
  rw [zero_add,add_comm] at he
  exact he

theorem lock_hasFDerivAt (X : RadialState n) : HasFDerivAt toWorld lockDerivative X := by
  rw [show (toWorld (n := n)) = fun Y => lockDerivative Y + toWorld 0 from funext lock_affine]
  exact lockDerivative.hasFDerivAt.add_const _

variable [∀ a, NeZero (n a)]

/-- The full vector field is tangent to the locked phase space. This is
a pointwise identity for all data, including nonzero Gauss values. -/
theorem locked_velocity (c : Couplings) (b : Mode) (q : ℝ) (s : RadialState n) :
    speed (quartet c b q) (toWorld s) =
      embedDir (toWorld s) (toDir (system c b q s)) := by
  obtain ⟨r,⟨hs,hr⟩,_⟩ := radial_global c b q s 0
  have ha := ((lock_eom c b q r).mpr hr) 0
  have hb := (lock_hasFDerivAt (r 0)).comp_hasDerivAt 0 (hr 0)
  have he := ha.unique hb
  simp only [Function.comp_apply,hs] at he
  exact he

theorem tangent_generator (c : Couplings) (b : Mode) (q : ℝ) (s : RadialState n) :
    generator (quartet c b q) (toWorld s) = toDir (system c b q s) := by
  apply embedDir_injective (lock_physical s)
  rw [realized,locked_velocity]

theorem reduced_exact (c : Couplings) (b : Mode) (q : ℝ) (s X : RadialState n) :
    (∀ Y, HasDerivAt (fun t : ℝ => reducedEnergy c b q (s + t • Y)) (reducedForm X Y) 0)
    ↔ X = system c b q s :=
  (on_radius c b q s X).symm.trans (reduced_generator c b q s _ (tangent_generator c b q s) X)

theorem radial_energy {c : Couplings} {b : Mode} {q : ℝ} {r : ℝ → RadialState n}
    (hr : Solves c b q r) (t u : ℝ) :
    reducedEnergy c b q (r t) = reducedEnergy c b q (r u) := by
  rw [← exact_reduced,← exact_reduced]
  exact energy_constant _ ((lock_eom _ _ _ _).mpr hr) t u

theorem radial_Euler (c : Couplings) (b : Mode) (q : ℝ) (r : ℝ → RadialState n) :
    Solves c b q r ↔
      ∀ t, ∃ X : RadialState n, HasDerivAt r X t ∧
        ∀ Y, HasDerivAt (fun a : ℝ => reducedEnergy c b q (r t + a • Y))
          (reducedForm X Y) 0 := by
  simp only [reduced_exact,exists_eq_right,Solves]

end SeedCore.V5.Product
