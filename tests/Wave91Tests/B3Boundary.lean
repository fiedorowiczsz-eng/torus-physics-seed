import SeedCore.V5.Monopole.B3Boundary

/-! Boundary checks independent of a particular connection inside the ball. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Quantized.Tests

open B3Continuous B3Flux
open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open SeedCore.L5_UnifiedEYMHPlebanski SeedCore.L5_BPSProfiles

theorem no_contraction (y : B3Int.Sphere) :
    ¬Nonempty (ContinuousMap.Homotopy (ContinuousMap.id B3Int.Sphere)
      (ContinuousMap.const B3Int.Sphere y)) := by
  rintro ⟨H⟩
  have hh := invariant H
  rw [identity,constant] at hh
  exact one_ne_zero hh

theorem small_constant_shift (u : Space) {R : ℝ} (hR : 0 < R) (hu : ‖u‖ < bpsH R) :
    ∃ x : Space, ‖x‖ < R ∧ higgsVector x = u := by
  have hc : Continuous higgsVector := monopole_regular.2.continuous
  have hp (x : Space) (hx : R ≤ ‖x‖) : monopole.higgs x ≠ 0 := by
    change higgsVector x ≠ 0
    rw [← norm_pos_iff,higgsVector_norm]
    exact (profiles_bounds (hR.trans_le hx)).1.1
  obtain ⟨x,hx,he⟩ := one_ball monopole_sector_from_degree one_ne_zero monopole_vacuum
    hR hp (fun x => higgsVector x - u) (hc.sub continuous_const).continuousOn
    (by
      intro x hx
      change ‖higgsVector x - u - higgsVector x‖ < ‖higgsVector x‖
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,higgsVector_norm,hx]
      exact hu)
  exact ⟨x,hx,sub_eq_zero.mp he⟩

theorem no_fraction {p : SpatialFields} (hv : Vacuum p) : ¬ FluxSector (3/4) p := by
  intro hs
  obtain ⟨k,hk,_⟩ := sector_integer hs.regular hs.finite hv
  have he : (k : ℝ) = 3/4 := tendsto_nhds_unique hk.flux hs.flux
  have h : (0:ℤ) < k := by exact_mod_cast (show (0:ℝ) < k by rw [he]; norm_num)
  have h' : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by rw [he]; norm_num)
  omega

theorem monopole_not_subunit : ¬ spatialEnergy monopole < 1 := by
  intro he
  exact one_ne_zero (uncharged_of_small_energy monopole_sector_from_degree monopole_vacuum he)

end SeedCore.V5.B3Quantized.Tests
