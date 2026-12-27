import SeedCore.V5.EYMH.B4ExteriorRegion

/-! Exterior interval and its exact optical profile, including both limiting cases. -/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Optics
open SeedCore.V5.B4Metric Set Filter
open scoped Topology

namespace RN
variable {m K q r : ℝ}

theorem exterior_pos (h : r ∈ outside m K) : 0 < exteriorA m K r := by
  obtain ⟨⟨hp,hr,hs⟩,he⟩ := inv_radius h
  have ha := (exterior_isotropic hp hr hs).aPos
  rwa [he] at ha

theorem chart (m K : ℝ) :
    Chart (outside m K) (isotropic m K)
      (exteriorA m K) (exteriorB m K) (radius m K) (exteriorR m K) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,⟨?_⟩,?_,fun _ h => (inv_radius h).1,
    fun _ h => (radius_inv h).1,fun _ h => (inv_radius h).2,
    fun _ h => (radius_inv h).2,fun _ h => exterior_isotropic h.1 h.2.1 h.2.2⟩
  · intro q hq
    exact exterior_near hq.1 hq.2.1 hq.2.2
  · intro u hu v _ t ht
    exact outer_mono hu ht.1
  intro u hu v hv huv
  by_contra! h
  have hn := inv_radius hv
  rcases h.eq_or_lt with he|hl
  · have hh := hn.2
    rw [he,(inv_radius hu).2] at hh
    exact huv.ne hh
  have hh := increasing hn.1.1 hn.1.2.2 hl
  rw [hn.2,(inv_radius hu).2] at hh
  exact huv.not_ge hh.le

theorem transfer (m K : ℝ) :
    Transfer (isotropic m K) (exteriorA m K) (exteriorB m K) (radius m K) (exteriorR m K) :=
  (chart m K).transfer (fun _ hr => exteriorB_diff hr.1 (exterior_pos hr))

theorem index (h : q ∈ isotropic m K) :
    seedIndex (exteriorA m K) (exteriorR m K) q = scalar (exteriorIndex m K q) := by
  have hh := exterior_index_eq h.1 h.2.1 h.2.2
  rw [((chart m K).locally q h).index_eq] at hh
  unfold seedIndex SeedCore.L5_UnifiedEYMHPlebanski.isoOpticalIndex
  rw [isoPsi,Real.sq_sqrt (div_pos h.2.1 h.1).le]
  exact hh

theorem ordinary (hm : 0 ≤ m) (hk : K ≤ m^2) :
    outside m K = Ioi (m + Real.sqrt (m^2-K)) ∧
    isotropic m K = Ioi (Real.sqrt (m^2-K) / 2) := by
  constructor
  · ext t
    refine ⟨fun h => h.2.resolve_left hk.not_gt, fun ht => ?_⟩
    exact ⟨lt_of_le_of_lt (add_nonneg hm (Real.sqrt_nonneg (m^2-K))) ht, Or.inr ht⟩
  ext t
  constructor
  · intro h
    have hh := (Real.sqrt_lt' (by linarith [h.1] : 0 < 2*t)).mpr
      (show m^2-K < (2*t)^2 by nlinarith [(slope_iff h.1).mp h.2.2])
    exact (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith)
  change Real.sqrt (m^2-K) / 2 < t → _
  intro ht
  have hp : 0 < t := by linarith [Real.sqrt_nonneg (m^2-K)]
  have he := (Real.sqrt_lt' (by linarith : 0 < 2*t)).mp (by linarith : Real.sqrt (m^2-K) < 2*t)
  have hn := sub_nonneg.mpr hk
  exact ⟨hp,by unfold exteriorR; positivity,(slope_iff hp).mpr (by nlinarith)⟩

theorem superextreme (hm : 0 ≤ m) (hk : m^2 < K) :
    outside m K = Ioi 0 ∧ isotropic m K = Ioi ((Real.sqrt K - m) / 2) := by
  have hp : m < Real.sqrt K := (Real.lt_sqrt hm).mpr hk
  have hx (t : ℝ) (ht : 0 < t) :
      0 < exteriorR m K t ↔ (Real.sqrt K - m) / 2 < t := by
    have he : exteriorR m K t = ((2*t+m)^2-K)/(4*t) := by
      unfold exteriorR
      field_simp
      ring
    rw [he,lt_div_iff₀ (by positivity),zero_mul,sub_pos,
      ← Real.sqrt_lt' (show 0 < 2*t+m by positivity)]
    constructor <;> intro <;> linarith
  constructor
  · ext t
    exact ⟨fun h => h.1,fun ht => ⟨ht,Or.inl hk⟩⟩
  ext t
  refine ⟨fun h => (hx t h.1).mp h.2.1,fun ht => ?_⟩
  change (Real.sqrt K-m)/2 < t at ht
  have h : 0 < t := by linarith
  exact ⟨h,(hx t h).mpr ht,(slope_iff h).mpr (by nlinarith [sq_nonneg t])⟩

end RN
end SeedCore.V5.B4Optics
