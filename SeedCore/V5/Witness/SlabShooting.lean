import SeedCore.V5.Witness.SlabBound
import SeedCore.V5.Witness.SlabContinuity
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

end SeedCore.V5.Product

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

open Real (pi)

/-- Initial divergence-free electric field with prescribed flux velocity.
The matter configuration does not depend on the target. -/
def kick (v : ℝ) : Variables := (seedMatter,0,pulse (-v))

theorem launch_velocity (v : ℝ) :
    induction (kick v) = 0 ∧ rate (kick v) = v := by
  simp [induction,rate,kick,sheet_flux,pulse,occupied,shifted_ne]

theorem launch_charge (r q v : ℝ) : drive r q (kick v) = -2*q := by
  have hh := initial_drive r q
  simp only [datum,pulse_zero] at hh
  exact hh

def targetMap (m r q v : ℝ) := induction (evolve m r q (kick v) (pi/4))

theorem target_continuous (m r q : ℝ) : Continuous (targetMap m r q) := by
  have hk : Continuous kick := by
    change Continuous (fun v => kick v)
    refine continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun x => ?_))
    exact continuous_neg.mul continuous_const
  have hb : Continuous induction := by
    change Continuous (fun w => induction w)
    simp only [induction,sheet_flux]
    fun_prop
  exact hb.comp ((evolve_at m r q _).comp hk)

def width (r q : ℝ) := ceilingJ r q * (pi/4)

theorem shooting_bound (m r q v : ℝ) :
    |2 * targetMap m r q v - v| ≤ width r q := by
  have hh := rotating_estimate (evolve_dynamics m r q (kick v))
    (by rw [evolve_zero]; exact initial_pop)
  rw [evolve_zero,(launch_velocity v).2] at hh
  exact hh

/-- An arbitrary real value, not just a sequence of large lower bounds,
can be prescribed at one and the same positive time. -/
theorem hit_target (m r q B : ℝ) :
    ∃ v, |v - 2*B| ≤ width r q ∧ targetMap m r q v = B := by
  let l := 2*B - width r q
  let u := 2*B + width r q
  have hw : 0 ≤ width r q := by unfold width ceilingJ; positivity
  have hlu : l ≤ u := by unfold l u; linarith
  have hl := (abs_le.mp (shooting_bound m r q l)).2
  have hu := (abs_le.mp (shooting_bound m r q u)).1
  have ht : B ∈ Set.Icc (targetMap m r q l) (targetMap m r q u) := by
    unfold l at hl ⊢
    unfold u at hu ⊢
    constructor <;> linarith
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hlu (target_continuous m r q).continuousOn ht
  change 2*B - width r q ≤ v ∧ v ≤ 2*B + width r q at hv
  exact ⟨v,abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩,he⟩

end SeedCore.V5.Slab
