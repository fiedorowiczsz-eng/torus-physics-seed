import SeedCore.V5.Optics.B5Crossing

/-!
For an incoming extremal only the positional asymptote is prescribed.
First bound transverse velocity using the angular momentum on a past
half-line. The sign of the longitudinal velocity follows from continuity
and the incoming position limit.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Stationary
open SeedCore.V5.B5Ray SeedCore.V5.B5Bend
open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_SUNConfinementAndOpticalMetric SeedCore.L5_UnifiedEYMHPlebanski
open scoped ContDiff

variable {n dn : ℝ → ℝ} {b : ℝ}

theorem orientation {X U : ℝ → ℝ} (hd : ∀ s, HasDerivAt X (U s) s)
    (hc : Continuous U) (hx : Tendsto X atBot atBot) (ha : Tendsto (fun s => |U s|) atBot (𝓝 1)) :
    Tendsto U atBot (𝓝 1) := by
  obtain ⟨T,hT⟩ := eventually_atBot.mp (ha.eventually (eventually_gt_nhds zero_lt_one))
  refine ha.congr' ?_
  filter_upwards [eventually_le_atBot T] with t ht
  apply abs_of_nonneg
  by_contra! hneg
  have hn (s : ℝ) (hs : s ≤ t) : U s ≤ 0 := by
    by_contra! hh
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hs hc.continuousOn
      (show (0:ℝ) ∈ Icc (U t) (U s) from ⟨hneg.le,hh.le⟩)
    exact (abs_pos.mp (hT v (hv.2.trans ht))) he
  have hanti : AntitoneOn X (Iic t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _) (f' := U)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hn s (interior_subset hs))
  obtain ⟨s,hs,h⟩ := ((eventually_le_atBot t).and (hx.eventually (eventually_lt_atBot (X t)))).exists
  exact h.not_ge (hanti hs (mem_Iic.mpr le_rfl) hs)

theorem direction {X Y U V I : ℝ → ℝ} {L : ℝ}
    (hd : ∀ s, HasDerivAt X (U s) s) (hc : Continuous U)
    (hx : Tendsto X atBot atBot) (hy : Tendsto Y atBot (𝓝 b))
    (hi : Tendsto I atBot (𝓝 1)) (hu : ∀ s, U s ^ 2 + V s ^ 2 = 1)
    (hl : ∀ᶠ s in atBot, I s * (X s * V s - Y s * U s) = L) :
    Tendsto U atBot (𝓝 1) ∧ Tendsto V atBot (𝓝 0) := by
  have ha := ((tendsto_const_nhds (x := L)).div hi one_ne_zero).div_atBot hx
  have hb := hy.div_atBot hx
  have hh : Tendsto V atBot (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have he := ha.abs.add hb.abs
    rw [abs_zero,add_zero] at he
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
    filter_upwards [hl,hx.eventually (eventually_lt_atBot 0),
      hi.eventually (eventually_gt_nhds zero_lt_one)] with s h hs ht
    have hu' : |U s| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hu s,sq_nonneg (V s)]
    have hv : V s = L / I s / X s + Y s / X s * U s := by
      rw [← h,mul_div_cancel_left₀ _ ht.ne']
      field_simp [hs.ne]
      ring
    change |V s| ≤ |L / I s / X s| + |Y s / X s|
    rw [hv]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu'))
  refine ⟨orientation hd hc hx ?_,hh⟩
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub (hh.pow 2)).sqrt
  norm_num at ht
  exact ht.congr fun s => by rw [show 1 - V s ^ 2 = U s ^ 2 by linarith [hu s],sqrt_sq_eq_abs]

theorem height_moment {X Y U V I : ℝ → ℝ} {L : ℝ}
    (hd : ∀ s, HasDerivAt X (U s) s) (hd' : ∀ s, HasDerivAt Y (V s) s)
    (hx : Tendsto X atBot atBot) (hy : Tendsto Y atBot (𝓝 b))
    (hi : Tendsto I atBot (𝓝 1)) (hu : Tendsto U atBot (𝓝 1))
    (hl : ∀ᶠ s in atBot, I s * (X s * V s - Y s * U s) = L) :
    L = -b := by
  let f := fun t => Y t / X t
  let g := fun t => (X t)⁻¹
  let df := fun t => (V t * X t - Y t * U t) / X t ^ 2
  let dg := fun t => -U t / X t ^ 2
  have hX := hx.eventually (eventually_lt_atBot 0)
  have hU := hu.eventually (eventually_gt_nhds zero_lt_one)
  have hf : ∀ᶠ t in atBot, HasDerivAt f (df t) t := by
    filter_upwards [hX] with t ht
    exact (hd' t).div (hd t) ht.ne
  have hg : ∀ᶠ t in atBot, HasDerivAt g (dg t) t := by
    filter_upwards [hX] with t ht
    exact (hd t).inv ht.ne
  have hne : ∀ᶠ t in atBot, dg t ≠ 0 := by
    filter_upwards [hX,hU] with t h₁ h₂
    exact div_ne_zero (neg_ne_zero.mpr h₂.ne') (pow_ne_zero 2 h₁.ne)
  have he : Tendsto (fun t => df t / dg t) atBot (𝓝 (-L)) := by
    have hc := (tendsto_const_nhds (x := -L)).div (hi.mul hu) (by norm_num)
    rw [one_mul,div_one] at hc
    refine hc.congr' ?_
    filter_upwards [hX,hU,hi.eventually (eventually_gt_nhds zero_lt_one),hl] with t h₁ h₂ h₃ hm
    change -L / (I t * U t) = _
    rw [← hm]
    unfold df dg
    rw [div_div_div_cancel_right₀ (pow_ne_zero 2 h₁.ne)]
    field_simp
  have hr := HasDerivAt.lhopital_zero_atBot hf hg hne
    (hy.div_atBot hx) (tendsto_inv_atBot_zero.comp hx) he
  have hs : Tendsto Y atBot (𝓝 (-L)) := by
    refine hr.congr' ?_
    filter_upwards [hX] with t ht
    unfold f g
    rw [div_inv_eq_mul,div_mul_cancel₀ _ ht.ne]
  exact neg_eq_iff_eq_neg.mp (tendsto_nhds_unique hs hy)

end SeedCore.V5.B5Stationary
