import SeedCore.V5.Fock.B6CompactCriterion

/-! Compactness at finite energy versus unsmoothed rotation. -/
set_option autoImplicit false
noncomputable section

open SeedCore.L5_HydrogenLevels SeedCore.L5_CoulombCasimir
open Matrix
open SeedCore.V5.B6Cover SeedCore.V5.B6Hilbert
open scoped Topology InnerProductSpace

namespace SeedCore.V5.B6CompactTests
open SeedCore.V5.B6Action


open Filter

theorem identity_failure :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℂ Hilbert) ∧
    ¬ ContinuousAt (orbit (ContinuousLinearMap.id ℂ Hilbert)) 1 := by
  have hd : Diagonal (ContinuousLinearMap.id ℂ Hilbert) (fun _ => 1) :=
    fun x k => (one_smul ℂ (x k)).symm
  have hn : ¬Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 0) := fun h =>
    one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  exact ⟨fun h => hn (hd.vanish (compact_continuous h).continuousAt),fun h => hn (hd.vanish h)⟩

theorem energy_smoothing (e : ℝ) :
    Continuous (orbit (pauliH_hilbert e)) ∧ ¬ Continuous bounded :=
  ⟨(energy_continuous e).1,fun h => discontinuous h.continuousAt⟩

theorem no_offset (e : ℝ) (c : ℂ) :
    Continuous (orbit (pauliH_hilbert e + c • ContinuousLinearMap.id ℂ Hilbert)) ↔ c = 0 := by
  have hd : Diagonal (pauliH_hilbert e + c • ContinuousLinearMap.id ℂ Hilbert)
      (fun k => (energy e k:ℂ) + c) := by
    intro x k
    rw [add_smul]
    rfl
  constructor
  · intro h
    have hl := tendsto_nhds_unique ((energy_tendsto_zero e).add_const c)
      (hd.vanish h.continuousAt)
    rwa [zero_add] at hl
  rintro rfl
  exact hd.compact_iff.1.mp (hd.compact (by simpa only [add_zero] using energy_tendsto_zero e))

end SeedCore.V5.B6CompactTests
