import SeedCore.V5.EYMH.B4BirkExamples
import SeedCore.V5.EYMH.B4BirkElectrovac
import SeedCore.V5.EYMH.B4BirkKilling
import SeedCore.V5.EYMH.B4BirkSeed

/-! Independent checks of sign, normalization, gauge, charge and the horizon cases. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.Tests

open Areal Axis

/-- All sixteen entries vanish for a non-constant lapse. -/
theorem flat_but_changing :
    (∀ i j, warped.einsteinTensor ((1, 2), Real.pi / 2, 0) i j = 0) ∧
    warped.A (0, 2) < warped.A (1, 2) := by
  constructor
  · intro i j
    rw [einstein_eq (x := ((1, 2), Real.pi / 2, 0)) warped_regular (show ((1, 2) : Plane) ∈ halfPlane from
      ⟨Set.mem_univ _, by norm_num⟩)]
    exact warped_vacuum (1, 2) ⟨Set.mem_univ _, by norm_num⟩ (Real.pi / 2) (by simp) i j
  · rw [(warped_entries _).1, (warped_entries _).1]
    exact Real.exp_lt_exp.mpr (by norm_num)

/-- Data at t = r = 1 for the flat change T = (1 + r)t.
Both X_t and B_t are nonzero. The Hessian terms and the Christoffel
products in R_trtr cancel each other, not individually. -/
def tiltedJet : Data :=
  ⟨⟨4, 0, 4, 0, 0, 2⟩, ⟨-2, -2, -1, 0, -1, 0⟩, ⟨0, -2, 0, -2, 0, 0⟩,
    1, Real.pi / 2⟩

set_option maxHeartbeats 500000 in
theorem mixed_time_terms :
    tiltedJet.X.dt ≠ 0 ∧ tiltedJet.B.dt ≠ 0 ∧
    tiltedJet.CC t r r t = -1 ∧ tiltedJet.Equation 0 := by
  have hz : tiltedJet.Regular :=
    ⟨one_pos, by norm_num [tiltedJet, Data.D], by simp [tiltedJet, Data.s]⟩
  rw [tiltedJet.equation_iff hz]
  refine ⟨by norm_num [tiltedJet], by norm_num [tiltedJet], ?_, ?_, ?_⟩
  · norm_num [tiltedJet, Data.CC, Data.trace, Data.it, Data.ix, Data.F, Data.D,
      Data.C, Data.dg, block]
  · constructor <;> norm_num [tiltedJet, Data.S, Data.H, Data.C, Data.dg, block,
      Data.g, Data.ix, Data.F, Data.D]
  · norm_num [tiltedJet, Data.K, Data.R, Data.ddg, Data.CC, Data.trace, Data.L,
      Data.H, Data.C, Data.dg, block, Data.it, Data.ix, Data.F, Data.D]

/-- A genuinely charged field, with both charges nonzero and coupling distinct from one. -/
theorem dyon_solution :
    let m := nullCanonical 2 3
    let w := EM.coulomb m 1 2
    w.SourceFree m halfPlane ∧ w.Coupled m (3 / 5) halfPlane ∧
    w.charge m (0, 3) = 1 ∧ w.P (0, 3) = 2 := by
  have h := null_regular 2 3 half_open half_connected half_pos
  have hp : ((0, 3) : Plane) ∈ halfPlane := ⟨Set.mem_univ _, by norm_num⟩
  refine ⟨EM.coulomb_source_free h 1 2, ?_, EM.coulomb_charge h hp 1 2, rfl⟩
  apply ((EM.coulomb_on _ 1 2 _).coupled_iff h).mpr
  rw [show chargeTerm (3 / 5) 1 2 = 3 by norm_num [chargeTerm]]
  exact null_solves h

/-- The corrected mass stays at two on both horizons while the enclosed mass changes. -/
theorem two_horizons_mass :
    let m := nullCanonical 2 3
    m.F (0, 1) = 0 ∧ m.F (0, 3) = 0 ∧ m.F (0, 2) < 0 ∧
    m.mass 3 (0, 1) = 2 ∧ m.mass 3 (0, 3) = 2 ∧
    m.enclosed (0, 1) = 1 / 2 ∧ m.enclosed (0, 3) = 3 / 2 := by
  norm_num [mass, enclosed, F, D, nullCanonical, rn]

/-- At the outer horizon the full solution is still regular in null coordinates. -/
theorem charged_horizon :
    (nullCanonical 2 3).NullAt halfPlane 2 3 (0, 3) ∧
    ¬ (nullCanonical 2 3).DiagonalAt halfPlane 2 3 (0, 3) := by
  have hp : ((0, 3) : Plane) ∈ halfPlane := ⟨Set.mem_univ _, by norm_num⟩
  have hc := null_classification 2 3
  refine ⟨hc.null _ hp, ?_⟩
  rw [hc.diagonal _ hp, hc.radial _ hp]
  norm_num [rn]

/-- The extremal horizon has a double zero rather than a sign change. -/
theorem extremal_lapse (r : ℝ) (hr : 0 < r) : rn 1 1 r = (r - 1) ^ 2 / r ^ 2 := by
  unfold rn
  field_simp
  ring

/-- The Killing equation holds in the original coordinates of the warped example. -/
theorem warped_killing (x : Event) (hx : 0 < x.1.2) :
    (∀ i j, warped.lie x i j = 0) ∧ warped.pair x (warped.kodama x.1) (warped.kodama x.1) = -1 := by
  have he := (warped.vacuum_iff _).mp warped_vacuum
  have hk := (he.killing warped_regular).2 x ⟨Set.mem_univ _, hx⟩
  refine ⟨hk.1, ?_⟩
  rw [hk.2, F, D, (warped_entries _).1, (warped_entries _).2.1, (warped_entries _).2.2]
  simp [Real.exp_ne_zero]

/-- In isotropic radius two the charged exact lapse differs from Schwarzschild. -/
theorem charged_isotropic :
    isoRad 2 3 2 = 33 / 8 ∧ isoJac 2 3 2 = 15 / 16 ∧
    rn 2 3 (isoRad 2 3 2) = (5 / 11 : ℝ) ^ 2 := by
  norm_num [isoRad, isoRatio, isoJac, rn]

/-- At the outer horizon T = −t changes the sign of the electric coefficient.
Keeping its old value while pulling back the tensor gives a contradiction. -/
theorem outgoing_charge_sign :
    let m : Areal := ⟨fun q => rn 2 3 q.2, fun _ => -1, fun _ => 0⟩
    let T : Plane → ℝ := fun q => -q.1
    m.PullbackAt (nullCanonical 2 3) T (0, 3) ∧
    (EM.standard 1 2).PullbackAt (EM.standard (-1) 2) T (0, 3) ∧
    ¬ (EM.standard 1 2).PullbackAt (EM.standard 1 2) T (0, 3) := by
  intro m T
  have hd : HasFDerivAt T (form (-1) 0) (0, 3) := by
    have hf : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (0, 3) := hasFDerivAt_fst
    have he : form (-1) 0 = -ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro z
      simp [form_apply]
    rw [he]
    exact hf.neg
  refine ⟨?_, ?_, ?_⟩
  · apply Areal.pullback_of_entries hd <;> simp [m, nullCanonical, timeMap]
  · apply EM.pullback_of_entries hd <;> norm_num [EM.standard, timeMap]
  · intro h
    have hc := h (Real.pi / 2, 0) t.dir r.dir
    rw [liftTime_deriv hd.differentiableAt, liftTime_deriv hd.differentiableAt,
      hd.fderiv, form_apply, form_apply] at hc
    norm_num [EM.pair, EM.standard, liftTime, timeMap, dir, et, er] at hc

end SeedCore.V5.B4Birk.Tests
