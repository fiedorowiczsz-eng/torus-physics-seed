import SeedCore.V5.YangMills.B1Cap
import SeedCore.V5.YangMills.B1RestrictNoGo

/-! Testing two different nonflat sectors. Only the first has vanishing
background; in the second the magnetic field is generated from zero
by charged matter and we retain the compensating background. -/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1CapTests
open SeedCore.V5.B1Cap

variable {n : Fin 3 → ℕ}

open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open B1Restrict (capEnergy halfBranch currentAligned scalarBalanced capSmall plusConstraint
  chargeLayer layerBackground)
open B1Bridge (G plus axisPath axisState axis_physical match_background)
open B1General (motion total regular_cap invariant_cap)
variable [∀ b, NeZero (n b)] {c : Couplings} {q : ℝ} {u : SeedPair}
variable {s : ℝ → State n} {s₀ : State n} {b : Sites n → ℝ}

open SeedCore.L4_DiracWilsonConservation

def param (m r : ℝ) : Couplings := ⟨m,r,0,1,1,by norm_num⟩

theorem vacuum (hu : normSq u = 1) (m r : ℝ) (A : LinkArray n) (ha : flux A ≠ 0) :
    ∃ (q : ℝ) (s : ℝ → State n), 0 < q ∧ OneFlow m r q 0 (0,A,0) s ∧
      motion (param m r) (capEnergy q) q (plus u q s) ∧
      (∀ t x, G q (plus u q s t) x = 0) ∧ (∀ t, (s t).1 = 0) ∧
      ¬ B1Bridge.motion (param m r) q (plus u q s) := by
  obtain ⟨q,hq,hs⟩ := B1Restrict.cap_charge_exists hu m r 0 (liftState u (0,A,0))
  have hg : gaussDW (n := n) q 0 0 0 = 0 := by
    funext x
    simp [gaussDW,divergence,diff,diracDensity,normSq]
  obtain ⟨s,h,_⟩ := one_flow m r q 0 (0,A,0) hg
  have he := (B1Cap.exact_reduction (c := param m r) hu hq.ne' rfl (Or.inr (one_pow 2))
    hs h (plus u q s)).1.mpr rfl
  have hh := B1Trajectory.exact_matching (c := param m r) hu hq.ne' rfl h
  refine ⟨q,s,hq,h,he.2,fun t => (hh.2.1 t).mpr rfl,hh.2.2 rfl,fun hw => ha ?_⟩
  have hz := (hh.1.mp hw).1 0
  rw [h.start] at hz
  exact hz

theorem every_nontrivial_grid (hu : normSq u = 1) {j : Fin 3} (hj : 1 < n j) (m r : ℝ) :
    ∃ (q : ℝ) (z : ℝ → Phase n), 0 < q ∧ motion (param m r) (capEnergy q) q z ∧
      (∀ t x, G q (z t) x = 0) ∧ ¬ B1Bridge.motion (param m r) q z := by
  obtain ⟨i,hi⟩ := B1Restrict.other_axis j
  let A := B1Restrict.spike i (0 : Sites n) 1
  have ha : flux A ≠ 0 := by
    intro he
    have hh : flux A i j 0 = 1 := B1Restrict.spike_flux hi hj 1
    rw [he] at hh
    exact zero_ne_one hh
  obtain ⟨q,s,hq,_,hm,hg,_,hw⟩ := vacuum hu m r A ha
  exact ⟨q,_,hq,hm,hg,hw⟩

theorem from_zero_flux (hu : normSq u = 1) (hn : 1 < n 0) (m r : ℝ) :
    ∃ (q : ℝ) (s : ℝ → State n), 0 < q ∧
      OneFlow m r q layerBackground (chargeLayer,0,0) s ∧
      motion (param m r) (capEnergy q) q (plus u q s) ∧
      (∀ t, plusConstraint u q layerBackground (s t)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (s t).2.1 2 0 0 ≠ 0) ∧
      ¬ B1Bridge.motion (param m r) q (plus u q s) := by
  obtain ⟨q,s,hq,h,hc,hg,hf,hw⟩ := B1Restrict.cap_nonflat_example hu hn 1 m r
  exact ⟨q,s,hq,B1Trajectory.fields.mpr h,hc,hg,hf,hw⟩

end SeedCore.V5.B1CapTests
