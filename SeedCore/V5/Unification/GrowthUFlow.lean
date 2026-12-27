import SeedCore.V5.Unification.GrowthUCauchy
import SeedCore.V5.YangMills.B1YMHomeomorph

/-!
The domain is the SU(2) locus, with the subspace topology.  Uniqueness
in the ambient vector space gives the group law.  A C¹ comparison estimate
on a compact time window supplies joint continuity in time and data.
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

open Set

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable (d : Model ι)
  (hs : ContDiff ℝ 1 (speed (n := n) d))
  (he : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    HasDerivAt (fun u => energy d (z u)) 0 t)
  (hn : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    ∀ i, HasDerivAt (fun u => number ((z u).1.2.2 i)) 0 t)

include hs he hn in
/-- Cauchy theorem with the preserved quantities collected for downstream use. -/
theorem complete_dynamics (u : ℝ) (s : World n ι) (hv : valid s) :
    ∃ z : ℝ → World n ι, z u = s ∧ Motion d z ∧
      (∀ y : ℝ → World n ι, y u = s → Motion d y → y = z) ∧
      ∀ t, valid (z t) ∧ energy d (z t) = energy d s ∧
        particles d (z t) = particles d s ∧
        ∀ i, number ((z t).1.2.2 i) = number (s.1.2.2 i) := by
  obtain ⟨z,⟨h0,hz⟩,h⟩ := global_Cauchy_at d hs he hn u s hv
  refine ⟨z,h0,hz,fun y hy hy' => h y ⟨hy,hy'⟩,?_⟩
  intro t
  have hE := motion_energy he hz t u
  have hN := motion_number hn hz t u
  rw [h0] at hE hN
  exact ⟨motion_valid hz (u := u) (h0.symm ▸ hv) t,hE,particles_eq hN,hN⟩

abbrev ValidData (n : Fin 3 → ℕ) (ι : Type) := {s : World n ι // valid s}

def trajectory (s : ValidData n ι) : ℝ → World n ι :=
  (global_Cauchy d hs he hn s.val s.property).exists.choose

theorem trajectory_spec (s : ValidData n ι) :
    trajectory d hs he hn s 0 = s.val ∧ Motion d (trajectory d hs he hn s) :=
  (global_Cauchy d hs he hn s.val s.property).exists.choose_spec

theorem trajectory_valid (s : ValidData n ι) (t : ℝ) :
    valid (trajectory d hs he hn s t) := by
  obtain ⟨h0,hz⟩ := trajectory_spec d hs he hn s
  exact motion_valid hz (u := 0) (h0.symm ▸ s.property) t

def flow (t : ℝ) (s : ValidData n ι) : ValidData n ι :=
  ⟨trajectory d hs he hn s t, trajectory_valid d hs he hn s t⟩

theorem flow_zero (s : ValidData n ι) : flow d hs he hn 0 s = s :=
  Subtype.ext (trajectory_spec d hs he hn s).1

theorem flow_equation (s : ValidData n ι) :
    Motion d (fun t => (flow d hs he hn t s).val) :=
  (trajectory_spec d hs he hn s).2

/-- Identify any complete orbit from a single value at any time. -/
theorem flow_unique (s : ValidData n ι) {z : ℝ → World n ι} {u : ℝ}
    (h : z u = s.val) (hz : Motion d z) (t : ℝ) :
    z (t + u) = (flow d hs he hn t s).val := by
  have hh : (fun r => z (r + u)) = trajectory d hs he hn s :=
    (global_Cauchy d hs he hn s.val s.property).unique
      ⟨by simpa only [zero_add] using h,shift_motion d hz u⟩ (trajectory_spec d hs he hn s)
  exact congrFun hh t

theorem flow_add (s : ValidData n ι) (t u : ℝ) :
    flow d hs he hn (t+u) s = flow d hs he hn t (flow d hs he hn u s) :=
  Subtype.ext (flow_unique d hs he hn (flow d hs he hn u s)
    (z := fun r => (flow d hs he hn r s).val) (u := u) rfl (flow_equation d hs he hn s) t)

theorem flow_reverse (s : ValidData n ι) (t : ℝ) :
    flow d hs he hn (-t) (flow d hs he hn t s) = s := by
  rw [← flow_add, neg_add_cancel, flow_zero]

theorem flow_invariants (s : ValidData n ι) (t : ℝ) :
    energy d (flow d hs he hn t s).val = energy d s.val ∧
    particles d (flow d hs he hn t s).val = particles d s.val ∧
    ∀ i, number ((flow d hs he hn t s).val.1.2.2 i) = number (s.val.1.2.2 i) := by
  obtain ⟨h0,hz⟩ := trajectory_spec d hs he hn s
  have hE := motion_energy he hz t 0
  have hN := motion_number hn hz t 0
  rw [h0] at hE hN
  exact ⟨hE,particles_eq hN,hN⟩

theorem flow_stability (s : ValidData n ι) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ValidData n ι, dist u s * C < 1 →
      ∀ t ∈ Icc (-T) T, dist (flow d hs he hn t u) (flow d hs he hn t s) ≤ dist u s * C := by
  obtain ⟨C,hC,h⟩ := compare_solution (X := World n ι) (F := speed d) hs
    (z := trajectory d hs he hn s) (trajectory_spec d hs he hn s).2 hT
  refine ⟨C,hC,?_⟩
  intro u hu t ht
  have hh := h (trajectory d hs he hn u) (trajectory_spec d hs he hn u).2
  rw [(trajectory_spec d hs he hn u).1,(trajectory_spec d hs he hn s).1,← dist_eq_norm] at hh
  change dist (trajectory d hs he hn u t) (trajectory d hs he hn s t) ≤ dist u.val s.val * C
  rw [dist_eq_norm]
  exact hh hu t ht

theorem flow_time_continuous (s : ValidData n ι) :
    Continuous (fun t => flow d hs he hn t s) := by
  have hc : Continuous (fun t => (flow d hs he hn t s).val) :=
    continuous_iff_continuousAt.mpr fun t => (flow_equation d hs he hn s t).continuousAt
  exact hc.subtype_mk (fun t => (flow d hs he hn t s).property)

theorem flow_joint_continuous :
    Continuous (fun p : ℝ × ValidData n ι => flow d hs he hn p.1 p.2) :=
  continuous_family (flow d hs he hn) (flow_time_continuous d hs he hn)
    (flow_stability d hs he hn)

theorem flow_map_continuous (t : ℝ) :
    Continuous (flow d hs he hn t : ValidData n ι → ValidData n ι) :=
  (flow_joint_continuous d hs he hn).comp
    (show Continuous (fun s : ValidData n ι => (t,s)) from continuous_const.prodMk continuous_id)

def flowHomeomorph (t : ℝ) : ValidData n ι ≃ₜ ValidData n ι where
  toFun := flow d hs he hn t
  invFun := flow d hs he hn (-t)
  left_inv := fun s => flow_reverse d hs he hn s t
  right_inv := fun s => by simpa only [neg_neg] using flow_reverse d hs he hn s (-t)
  continuous_toFun := flow_map_continuous d hs he hn t
  continuous_invFun := flow_map_continuous d hs he hn (-t)

end SeedCore.V5.GrowthU
