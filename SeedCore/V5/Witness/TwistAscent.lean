import SeedCore.V5.Witness.TwistBarriers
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Twist

open SeedCore.V5.Product SeedCore.V5.PullGrid
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

variable {K r : ℝ}

theorem Orbit.seed (s : Orbit K) (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, a ∈ Set.Ioo 0 t ∧ 0 < s.u a ∧ 0 < s.v a := by
  obtain ⟨a,⟨ha,hv⟩,hp,hat⟩ :=
    ((s.launch hK).and ((eventually_mem_nhdsWithin).and
      ((gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨a,⟨hp,hat⟩,ha,hv⟩

theorem Orbit.ascending (s : Orbit K) (hK : 0 < K)
    (hu : ∀ t, 0 < t → s.u t ≤ r)
    (hb : ∀ x, 0 < x → x ≤ r → 0 < budget K x) :
    ∀ t, 0 < t → 0 < s.v t := by
  have hn (t : ℝ) (ht : 0 < t) (hz : s.v t = 0) : s.u t ≤ 0 := by
    by_contra! h
    have hc := hb _ h (hu t ht)
    rw [budget,← s.energy t,hz] at hc
    norm_num at hc
  intro t ht
  obtain ⟨a,ha,ha',hv⟩ := s.seed hK ht
  by_contra! h
  obtain ⟨b,hb',hv'⟩ := intermediate_value_Icc ha.2.le s.speed_continuous.neg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (-(s.v a)) (-(s.v t)) from ⟨by linarith,by linarith⟩)
  change -s.v b = 0 at hv'
  have hab : a < b := lt_of_le_of_ne hb'.1 (by rintro rfl; linarith)
  have h₀ := hn b (ha.1.trans hab) (by linarith)
  obtain ⟨c,hc,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (ha.1.trans hab).le) s.continuous.continuousOn
  have hp := ha'.trans_le (hmax (show a ∈ Set.Icc 0 b from ⟨ha.1.le,hab.le⟩))
  have hl := lt_of_le_of_ne hc.1 (by rintro rfl; linarith [s.flat])
  have hr := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  exact (not_le_of_gt hp) (hn c hl
    ((hmax.isLocalMax (Icc_mem_nhds hl hr)).hasDerivAt_eq_zero (s.speed c)))

theorem Orbit.exceeds_of_positive (s : Orbit K) (hK : 0 < K) (hr : 0 < r)
    (hb : ∀ x, 0 < x → x ≤ r → 0 < budget K x) :
    ∃ t : ℝ, 0 < t ∧ r < s.u t := by
  by_contra! hu
  have hv := s.ascending hK hu hb
  obtain ⟨a,ha,ha',_⟩ := s.seed hK zero_lt_one
  have hmono (t : ℝ) (ht : a < t) : s.u a ≤ s.u t := by
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope s.u s.v ht s.continuous.continuousOn
      (fun c _ => s.speed c)
    have h := hv c (ha.1.trans hc.1)
    rw [he,lt_div_iff₀ (sub_pos.mpr ht),zero_mul,sub_pos] at h
    exact h.le
  have hc : Continuous (budget K) := by unfold budget drop; fun_prop
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (hu a ha.1)) hc.continuousOn
  let d := Real.sqrt (budget K x)
  have hdp : 0 < d := Real.sqrt_pos.mpr (hb _ (ha'.trans_le hx.1) hx.2)
  let t := a + (r+1)/d
  have ht : a < t := lt_add_of_pos_right _ (by positivity)
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope s.u s.v ht s.continuous.continuousOn
    (fun c _ => s.speed c)
  have hde : d ≤ s.v c := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨(hv c (ha.1.trans hc'.1)).le,
      (hmin (show s.u c ∈ Set.Icc (s.u a) r from
        ⟨hmono c hc'.1,hu c (ha.1.trans hc'.1)⟩)).trans_eq (s.energy c).symm⟩
  rw [he,le_div_iff₀ (sub_pos.mpr ht)] at hde
  have hdt : d*(t-a) = r+1 := by unfold t; rw [add_sub_cancel_left,mul_div_cancel₀ _ hdp.ne']
  linarith [hu t (ha.1.trans ht)]

theorem Orbit.exceeds (s : Orbit K) (hK : 0 < K) (hr : 0 < r)
    (hr' : r ≤ pi) (hp : 0 < budget K r) : ∃ t : ℝ, 0 < t ∧ r < s.u t := by
  apply s.exceeds_of_positive hK hr
  intro x hx hxr
  rcases hxr.eq_or_lt with rfl | hl
  · exact hp
  · exact (mul_pos (pow_pos (div_pos hx hr) 2) hp).trans (budget_scale hK hx hl hr')

end SeedCore.V5.Twist
