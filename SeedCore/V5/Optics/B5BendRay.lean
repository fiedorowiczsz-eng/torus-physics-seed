import SeedCore.V5.Optics.B5BendBranch

set_option autoImplicit false

/-!
# From the SEED Fermat equation to the exact longitudinal coordinate

Unit speed and exteriority are needed only at one time. Conservation on the
exterior and the optical barrier imply both on the entire maximal scattering
line supplied by the ray equation. The point of closest approach is derived.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

/-- Uniformly positive scalar derivative on the whole line. -/
theorem increasing_onto {f g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hd : ∀ s, HasDerivAt f (g s) s) (hg : ∀ s, a ≤ g s) :
    StrictMono f ∧ Tendsto f atBot atBot ∧ Tendsto f atTop atTop ∧ Function.Surjective f := by
  have hf : Differentiable ℝ f := fun s => (hd s).differentiableAt
  have hl : ∀ s, a ≤ deriv f s := fun s => (hd s).deriv.symm ▸ hg s
  have hm := strictMono_of_deriv_pos (f := f) fun s => ha.trans_le (hl s)
  have hbot : Tendsto f atBot atBot := by
    refine tendsto_atBot.2 fun A => ?_
    filter_upwards [eventually_le_atBot 0, eventually_le_atBot ((A - f 0) / a)] with s h₁ h₂
    linarith [mul_sub_le_image_sub_of_le_deriv hf hl h₁, (le_div_iff₀ ha).mp h₂]
  have htop : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((A - f 0) / a)] with s h₁ h₂
    linarith [mul_sub_le_image_sub_of_le_deriv hf hl h₁, (div_le_iff₀ ha).mp h₂]
  exact ⟨hm, hbot, htop, hf.continuous.surjective htop hbot⟩

/-- The data at s = 0 may be prescribed anywhere on the exterior arc. -/
structure Ray {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  vx : ℝ → ℝ
  vy : ℝ → ℝ
  law : IsFermatSphericalRay n dn x y vx vy
  exterior0 : E.cut ≤ √(x 0 ^ 2 + y 0 ^ 2)
  speed0 : vx 0 ^ 2 + vy 0 ^ 2 = 1
  impact : opticalAngularMomentum n x y vx vy 0 = -b

namespace Ray

variable {n dn : ℝ → ℝ} {b : ℝ} {E : Outer n dn b} (P : Ray E)

def r (s : ℝ) : ℝ := √(P.x s ^ 2 + P.y s ^ 2)

def proj (s : ℝ) : ℝ := P.x s * P.vx s + P.y s * P.vy s

/-- q is dimensionless. The physical optical momentum projected onto x is b q. -/
def q (s : ℝ) : ℝ := n (P.r s) * P.proj s / b

theorem r_pos (s : ℝ) : 0 < P.r s := (P.law s).1

theorem r_sq (s : ℝ) : P.r s ^ 2 = P.x s ^ 2 + P.y s ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem r_deriv (s : ℝ) : HasDerivAt P.r (P.proj s / P.r s) s := by
  obtain ⟨_, _, hx, hy, _, _⟩ := P.law s
  have h : P.x s ^ 2 + P.y s ^ 2 ≠ 0 := by
    rw [← P.r_sq]
    exact (sq_pos_of_pos (P.r_pos s)).ne'
  refine (((hx.pow 2).add (hy.pow 2)).sqrt h).congr_deriv ?_
  unfold proj r
  norm_num
  ring

theorem r_cont : Continuous P.r :=
  continuous_iff_continuousAt.mpr fun s => (P.r_deriv s).continuousAt

theorem momentum (s : ℝ) : opticalAngularMomentum n P.x P.y P.vx P.vy s = -b :=
  (fermat_bouguer_conserved P.law s 0).trans P.impact

theorem cross (s : ℝ) : n (P.r s) * (P.x s * P.vy s - P.y s * P.vx s) = -b :=
  P.momentum s

/-- Energy error written in optical momentum variables. -/
def energy (s : ℝ) : ℝ :=
  (n (P.r s) * P.vx s) ^ 2 + (n (P.r s) * P.vy s) ^ 2 - n (P.r s) ^ 2

theorem energy_deriv {s : ℝ} (hs : E.cut ≤ P.r s) : HasDerivAt P.energy 0 s := by
  obtain ⟨_, _, _, _, hpx, hpy⟩ := P.law s
  have hn := (E.deriv _ hs).comp s (P.r_deriv s)
  have h := ((hpx.pow 2).add (hpy.pow 2)).sub (hn.pow 2)
  refine h.congr_deriv ?_
  change 2 * (n (P.r s) * P.vx s) ^ (2 - 1) * (dn (P.r s) / P.r s * P.x s) +
    2 * (n (P.r s) * P.vy s) ^ (2 - 1) * (dn (P.r s) / P.r s * P.y s) -
    2 * (n (P.r s)) ^ (2 - 1) * (dn (P.r s) * (P.proj s / P.r s)) = 0
  unfold proj
  norm_num
  ring

theorem speed_iff (s : ℝ) : P.energy s = 0 ↔ P.vx s ^ 2 + P.vy s ^ 2 = 1 := by
  have hn : n (P.r s) ≠ 0 := (P.law s).2.1
  rw [show P.energy s = n (P.r s) ^ 2 * (P.vx s ^ 2 + P.vy s ^ 2 - 1) by
    unfold energy; ring, mul_eq_zero, or_iff_right (pow_ne_zero 2 hn), sub_eq_zero]

theorem lagrange {s : ℝ} (hu : P.vx s ^ 2 + P.vy s ^ 2 = 1) :
    opticalRadius n (P.r s) ^ 2 = b ^ 2 * (1 + P.q s ^ 2) := by
  have hq : b * P.q s = n (P.r s) * P.proj s := by
    rw [q, mul_div_cancel₀ _ E.hb.ne']
  have hc : (n (P.r s) * (P.x s * P.vy s - P.y s * P.vx s)) ^ 2 = b ^ 2 := by
    rw [P.cross, neg_sq]
  unfold opticalRadius
  rw [mul_add, mul_one, ← mul_pow, hq, ← hc, mul_pow, P.r_sq]
  unfold proj
  linear_combination -(P.x s ^ 2 + P.y s ^ 2) * n (P.r s) ^ 2 * hu

theorem no_edge {s : ℝ} (hs : E.cut ≤ P.r s) (h : P.energy s = 0) : E.cut < P.r s := by
  refine lt_of_le_of_ne hs fun he => ?_
  have hLag := P.lagrange ((P.speed_iff s).mp h)
  rw [← he] at hLag
  have hpos : 0 < opticalRadius n E.cut := mul_pos E.hcut (E.n_pos le_rfl)
  nlinarith [sq_lt_sq' (show -b < opticalRadius n E.cut by linarith [E.hb]) E.edge,
    mul_nonneg (sq_nonneg b) (sq_nonneg (P.q s))]

/-- The energy identity propagates before the barrier can be crossed.
No smoothness is required inside the cutoff. -/
theorem exterior_energy (s : ℝ) : E.cut < P.r s ∧ P.energy s = 0 := by
  let S := {t | E.cut ≤ P.r t}
  let U := {t | E.cut < P.r t}
  have hS : IsClosed S := isClosed_le continuous_const P.r_cont
  have hU : IsOpen U := isOpen_lt continuous_const P.r_cont
  have hclosed : IsClosed (S ∩ P.energy ⁻¹' {0}) :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (fun _ ht => (P.energy_deriv ht).continuousAt.continuousWithinAt) hS isClosed_singleton
  have hopen : IsOpen (U ∩ P.energy ⁻¹' {0}) :=
    hU.isOpen_inter_preimage_of_deriv_eq_zero
      (fun _ ht => (P.energy_deriv (le_of_lt ht)).differentiableAt.differentiableWithinAt)
      (fun _ ht => (P.energy_deriv (le_of_lt ht)).deriv) {0}
  have heq : S ∩ P.energy ⁻¹' {0} = U ∩ P.energy ⁻¹' {0} :=
    Set.ext fun t => ⟨fun h => ⟨P.no_edge h.1 h.2, h.2⟩,
      fun h => ⟨(show E.cut < P.r t from h.1).le, h.2⟩⟩
  rw [← heq] at hopen
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨0, P.exterior0, (P.speed_iff 0).mpr P.speed0⟩
  change s ∈ U ∩ P.energy ⁻¹' {0}
  rw [← heq, hall]
  trivial

theorem outside (s : ℝ) : E.cut < P.r s := (P.exterior_energy s).1

theorem unit (s : ℝ) : P.vx s ^ 2 + P.vy s ^ 2 = 1 :=
  (P.speed_iff s).mp (P.exterior_energy s).2

theorem opt_eq (s : ℝ) : opticalRadius n (P.r s) = b * scale (P.q s) := by
  have h₁ : 0 < opticalRadius n (P.r s) :=
    mul_pos (P.r_pos s) (E.n_pos (P.outside s).le)
  have h₂ := mul_pos E.hb (scale_pos (P.q s))
  have hs : opticalRadius n (P.r s) ^ 2 = (b * scale (P.q s)) ^ 2 := by
    rw [P.lagrange (P.unit s), mul_pow, scale_sq]
  nlinarith

theorem radius_q (s : ℝ) : E.radius (P.q s) = P.r s := by
  rw [Outer.radius, ← P.opt_eq, E.inv_left (P.outside s).le]

/-- Derivative of q computed directly from d(n v)/ds, including at the turn. -/
theorem q_deriv (s : ℝ) : HasDerivAt P.q (slope n dn (P.r s) / b) s := by
  obtain ⟨_, _, hx, hy, hpx, hpy⟩ := P.law s
  have he : P.q = fun t =>
      (P.x t * (n (P.r t) * P.vx t) + P.y t * (n (P.r t) * P.vy t)) / b := by
    funext t; unfold q proj; ring
  rw [he]
  refine (((hx.mul hpx).add (hy.mul hpy)).div_const b).congr_deriv ?_
  apply congrArg (· / b)
  change P.vx s * (n (P.r s) * P.vx s) + P.x s * (dn (P.r s) / P.r s * P.x s) +
    (P.vy s * (n (P.r s) * P.vy s) + P.y s * (dn (P.r s) / P.r s * P.y s)) =
      n (P.r s) + P.r s * dn (P.r s)
  field_simp [(P.r_pos s).ne']
  linear_combination P.r s * n (P.r s) * P.unit s - dn (P.r s) * P.r_sq s

theorem q_ranges : StrictMono P.q ∧ Tendsto P.q atBot atBot ∧ Tendsto P.q atTop atTop ∧
    Function.Surjective P.q :=
  increasing_onto (div_pos E.hlo E.hb) P.q_deriv fun s =>
    div_le_div_of_nonneg_right (E.slopeBounds _ (P.outside s).le).1 E.hb.le

theorem radial_speed (s : ℝ) :
    HasDerivAt P.r (b * P.q s / (P.r s * n (P.r s))) s := by
  refine (P.r_deriv s).congr_deriv ?_
  unfold q
  field_simp [E.hb.ne', (E.n_pos (P.outside s).le).ne', (P.r_pos s).ne']

/-- Exactly one turn. Both branches reach every larger radius. -/
theorem turning :
    ∃ t, P.q t = 0 ∧ P.r t = E.radius 0 ∧ HasDerivAt P.r 0 t ∧
      (∀ s, s ≠ t → P.r t < P.r s) ∧
      (∀ s, s < t → deriv P.r s < 0) ∧ (∀ s, t < s → 0 < deriv P.r s) := by
  obtain ⟨t, ht⟩ := P.q_ranges.2.2.2 0
  have hm := P.q_ranges.1
  refine ⟨t, ht, by rw [← P.radius_q, ht], ?_, ?_, ?_, ?_⟩
  · simpa only [ht, mul_zero, zero_div] using P.radial_speed t
  · intro s hs
    rw [← P.radius_q t, ht, ← P.radius_q s]
    exact E.turn_lt (fun h => hs (hm.injective (h.trans ht.symm)))
  · intro s hs
    rw [(P.radial_speed s).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg E.hb ((hm hs).trans_eq ht))
      (mul_pos (P.r_pos s) (E.n_pos (P.outside s).le))
  · intro s hs
    rw [(P.radial_speed s).deriv]
    exact div_pos (mul_pos E.hb (ht ▸ hm hs : 0 < P.q s))
      (mul_pos (P.r_pos s) (E.n_pos (P.outside s).le))

end Ray
end SeedCore.V5.B5Bend
end

/-!
# The singular radial scattering integral

After changing variables on q > 0 its integrand is the sum of the curvature
kernel and the flat angle density. This proves absolute convergence at the
turning radius and at infinity, including simultaneous endpoint limits.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology

/-- Positive swept polar angle per unit radius on the outgoing branch. -/
def polarDensity (n : ℝ → ℝ) (b r : ℝ) : ℝ :=
  b / (r * √(opticalRadius n r ^ 2 - b ^ 2))

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

theorem radius_top : Tendsto E.radius atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [eventually_ge_atTop (A * E.hi / b)] with q hq
  have hscale : q ≤ scale q := by nlinarith [scale_pos q, scale_sq q]
  apply le_of_mul_le_mul_right _ E.hi_pos
  calc
    A * E.hi ≤ q * b := (div_le_iff₀ E.hb).mp hq
    _ ≤ b * scale q := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hscale E.hb.le
    _ = E.radius q * n (E.radius q) := (E.radial_eq q).symm
    _ ≤ E.radius q * E.hi := mul_le_mul_of_nonneg_left
      (E.indexBounds _ (E.radius_gt q).le).2 (E.radius_pos q).le

theorem radius_bot : Tendsto E.radius atBot atTop := by
  simpa only [Function.comp_def, radius_neg] using E.radius_top.comp tendsto_neg_atBot_atTop

theorem radius_image : E.radius '' Ioi 0 = Ioi (E.radius 0) := by
  refine Subset.antisymm ?_ (intermediate_value_Ioi E.radius_cont.continuousOn E.radius_top)
  rintro _ ⟨q, hq, rfl⟩
  exact E.turn_lt (ne_of_gt hq)

theorem radius_mono : MonotoneOn E.radius (Ioi 0) := by
  intro u hu v _ huv
  apply (E.opt_strict.le_iff_le (E.radius_gt u).le (E.radius_gt v).le).mp
  rw [E.radial_eq, E.radial_eq]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (le_of_lt hu) huv 2) 1)) E.hb.le

theorem radicand_pos {r : ℝ} (hr : E.radius 0 < r) : 0 < opticalRadius n r ^ 2 - b ^ 2 := by
  have hx := E.opt_strict (E.radius_gt 0).le ((E.radius_gt 0).trans hr).le hr
  rw [E.turn_eq] at hx
  exact sub_pos.mpr (pow_lt_pow_left₀ hx E.hb.le (by decide))

theorem radial_root {q : ℝ} (hq : 0 < q) :
    √(opticalRadius n (E.radius q) ^ 2 - b ^ 2) = b * q := by
  rw [E.radial_eq, mul_pow, scale_sq,
    show b ^ 2 * (1 + q ^ 2) - b ^ 2 = (b * q) ^ 2 by ring,
    Real.sqrt_sq (mul_pos E.hb hq).le]

theorem polar_change {q : ℝ} (hq : 0 < q) :
    (b * (q / scale q) / slope n dn (E.radius q)) • polarDensity n b (E.radius q) =
      E.kernel q + weight q := by
  have hR : E.radius q * n (E.radius q) = b * scale q := E.radial_eq q
  rw [smul_eq_mul, polarDensity, E.radial_root hq, kernel, ← mul_add_one, E.gain_add_one,
    weight_eq]
  field_simp [E.hb.ne', hq.ne', (E.radius_pos q).ne', (scale_pos q).ne',
    (E.slope_pos (E.radius_gt q).le).ne']
  linear_combination -hR

theorem polar_integrable : IntegrableOn (polarDensity n b) (Ioi (E.radius 0)) := by
  rw [← E.radius_image, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi (fun q _ => (E.radius_deriv q).hasDerivWithinAt) E.radius_mono]
  exact (E.kernel_integrable.add weight_int).integrableOn.congr_fun
    (fun _ hq => (E.polar_change hq).symm) measurableSet_Ioi

theorem polar_half :
    (∫ r in Ioi (E.radius 0), polarDensity n b r) = (E.angle + π) / 2 := by
  rw [← E.radius_image, integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi (fun q _ => (E.radius_deriv q).hasDerivWithinAt) E.radius_mono,
    setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (g := fun q => E.kernel q + weight q) (fun _ hq => E.polar_change hq)]
  have he : (fun q => E.kernel |q| + weight |q|) = fun q => E.kernel q + weight q := by
    funext q
    rcases le_total 0 q with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, E.kernel_neg]
      simp [weight]
  have hi := integral_comp_abs (f := fun q => E.kernel q + weight q)
  rw [he, integral_add E.kernel_integrable weight_int, weight_integral] at hi
  unfold angle
  linarith

theorem polar_formula :
    E.angle = 2 * (∫ r in Ioi (E.radius 0), polarDensity n b r) - π := by
  rw [E.polar_half]
  ring

/-- The two cutoffs may approach the endpoints at unrelated rates. -/
theorem improper_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a z : ι → ℝ} (ha : Tendsto a l (𝓝[>] E.radius 0)) (hz : Tendsto z l atTop) :
    Tendsto (fun i => 2 * (∫ r in a i..z i, polarDensity n b r) - π) l (𝓝 E.angle) := by
  have ha' := tendsto_nhds_of_tendsto_nhdsWithin ha
  have hc : AECover (volume.restrict (Ioi (E.radius 0))) l (fun i => Ioc (a i) (z i)) :=
    (aecover_Ioi_of_Ioi ha').inter (aecover_Iic hz)
  have ht := hc.integral_tendsto_of_countably_generated E.polar_integrable
  have hi : Tendsto (fun i => ∫ r in a i..z i, polarDensity n b r) l
      (𝓝 (∫ r in Ioi (E.radius 0), polarDensity n b r)) := by
    refine ht.congr' ?_
    filter_upwards [ha.eventually self_mem_nhdsWithin, ha'.eventually
      (eventually_lt_nhds (show E.radius 0 < E.radius 0 + 1 by linarith)),
      hz.eventually (eventually_ge_atTop (E.radius 0 + 1))] with i hi h₁ h₂
    rw [intervalIntegral.integral_of_le (h₁.le.trans h₂),
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (a i) (z i) ⊆ Ioi (E.radius 0) from
        fun _ h => lt_trans hi h.1)]
  rw [E.polar_formula]
  exact (hi.const_mul 2).sub_const π

end Outer
end SeedCore.V5.B5Bend
end

/-!
# Measured deflection

The signed deflection is the clockwise rotation of the unit tangent in the
SEED convention L = -b. The scattering integral is proved to be its actual
change from the incoming to the outgoing asymptotic velocity.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, f u) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem pullback {f df g : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt f (df s) s) (hm : Monotone f) (hs : Function.Surjective f)
    (hg : Integrable g) :
    Integrable (fun s => df s * g (f s)) ∧ (∫ s, df s * g (f s)) = ∫ q, g q := by
  have hd' : ∀ s ∈ univ, HasDerivWithinAt f (df s) univ s :=
    fun s _ => (hd s).hasDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd' (hm.monotoneOn univ) g
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd' (hm.monotoneOn univ) g
  rw [image_univ, Set.range_eq_univ.mpr hs, integrableOn_univ, integrableOn_univ] at hi
  rw [image_univ, Set.range_eq_univ.mpr hs, setIntegral_univ, setIntegral_univ] at he
  exact ⟨hi.mp hg, he.symm⟩

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

def phase (q : ℝ) : ℝ := ∫ u in (0 : ℝ)..q, E.kernel u

theorem phase_deriv (q : ℝ) : HasDerivAt E.phase (E.kernel q) q :=
  primitive_deriv E.kernel_cont q

@[simp] theorem phase_zero : E.phase 0 = 0 := by simp [phase]

theorem phase_neg (q : ℝ) : E.phase (-q) = -E.phase q := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := q) E.kernel
  simp only [kernel_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-q)] at h
  unfold phase
  rw [h, neg_neg]

theorem phase_top : Tendsto E.phase atTop (𝓝 (E.angle / 2)) := by
  have h : E.angle = 2 * ∫ q in Ioi 0, E.kernel q := by
    have h₁ : (fun q => E.kernel |q|) = E.kernel := by
      funext q
      rcases le_total 0 q with hq | hq
      · rw [abs_of_nonneg hq]
      · rw [abs_of_nonpos hq, kernel_neg]
    have h₂ := integral_comp_abs (f := E.kernel)
    rw [h₁] at h₂
    exact h₂
  rw [h, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact intervalIntegral_tendsto_integral_Ioi 0 E.kernel_integrable.integrableOn tendsto_id

theorem phase_bot : Tendsto E.phase atBot (𝓝 (-(E.angle / 2))) := by
  simpa only [Function.comp_def, E.phase_neg, neg_neg] using
    (E.phase_top.comp tendsto_neg_atBot_atTop).neg

theorem kernel_change (q : ℝ) :
    slope n dn (E.radius q) / b * E.kernel q =
      -b * dn (E.radius q) / (n (E.radius q) ^ 2 * E.radius q) := by
  have h := (E.radius_gt q).le
  have hw : scale q = E.radius q * n (E.radius q) / b := by
    rw [eq_div_iff E.hb.ne', mul_comm]
    exact (E.radial_eq q).symm
  rw [kernel, weight_eq, hw, gain]
  field_simp [E.hb.ne', (E.slope_pos h).ne', (E.n_pos h).ne', (E.radius_pos q).ne']

end Outer

namespace Ray

variable {n dn : ℝ → ℝ} {b : ℝ} {E : Outer n dn b} (P : Ray E)

/-- Negative of the oriented curvature in v4, a positive rate for an attractive
lens passed above the centre. This is measured in arclength. -/
def rate (s : ℝ) : ℝ := P.vy s * deriv P.vx s - P.vx s * deriv P.vy s

theorem n_deriv (s : ℝ) :
    HasDerivAt (fun t => n (P.r t)) (dn (P.r s) * (P.proj s / P.r s)) s :=
  (E.deriv _ (P.outside s).le).comp s (P.r_deriv s)

theorem velocity_diff (s : ℝ) : DifferentiableAt ℝ P.vx s ∧ DifferentiableAt ℝ P.vy s := by
  obtain ⟨_, _, _, _, hpx, hpy⟩ := P.law s
  have hp (t : ℝ) : n (P.r t) ≠ 0 := (P.law t).2.1
  have aux (v : ℝ → ℝ) (hv : DifferentiableAt ℝ (fun t => n (P.r t) * v t) s) :
      DifferentiableAt ℝ v s := by
    have hh := hv.div (P.n_deriv s).differentiableAt (hp s)
    have he : (fun t => n (P.r t) * v t) / (fun t => n (P.r t)) = v := by
      funext t
      exact mul_div_cancel_left₀ _ (hp t)
    rwa [he] at hh
  exact ⟨aux P.vx hpx.differentiableAt, aux P.vy hpy.differentiableAt⟩

theorem rate_eq (s : ℝ) : P.rate s = -b * dn (P.r s) / (n (P.r s) ^ 2 * P.r s) := by
  obtain ⟨hx, hy⟩ := P.velocity_diff s
  have h := fermat_ray_exact_curvature P.law (P.n_deriv s) hx.hasDerivAt hy.hasDerivAt
  change P.vx s * deriv P.vy s - P.vy s * deriv P.vx s =
    -(dn (P.r s) / (n (P.r s) ^ 2 * P.r s)) * opticalAngularMomentum n P.x P.y P.vx P.vy s at h
  rw [P.momentum] at h
  unfold rate
  linear_combination -h

theorem rate_pullback :
    P.rate = fun s => slope n dn (P.r s) / b * E.kernel (P.q s) := by
  funext s
  have h := E.kernel_change (P.q s)
  rw [P.radius_q] at h
  exact (P.rate_eq s).trans h.symm

theorem rotation_integral :
    Integrable P.rate ∧ (∫ s, P.rate s) = E.angle := by
  rw [P.rate_pullback]
  exact pullback P.q_deriv P.q_ranges.1.monotone P.q_ranges.2.2.2 E.kernel_integrable

theorem scattering_formula : Integrable P.rate ∧
    IntegrableOn (polarDensity n b) (Ioi (E.radius 0)) ∧
    (∫ s, P.rate s) = 2 * (∫ ρ in Ioi (E.radius 0), polarDensity n b ρ) - π :=
  ⟨P.rotation_integral.1, E.polar_integrable, P.rotation_integral.2.trans E.polar_formula⟩

theorem scattering_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a z : ι → ℝ} (ha : Tendsto a l atBot) (hz : Tendsto z l atTop) :
    Tendsto (fun i => ∫ s in a i..z i, P.rate s) l (𝓝 E.angle) := by
  rw [← P.rotation_integral.2]
  exact intervalIntegral_tendsto_integral P.rotation_integral.1 ha hz

theorem escapes : Tendsto P.r atBot atTop ∧ Tendsto P.r atTop atTop := by
  have he : E.radius ∘ P.q = P.r := funext P.radius_q
  have h₁ := E.radius_bot.comp P.q_ranges.2.1
  have h₂ := E.radius_top.comp P.q_ranges.2.2.1
  rw [he] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem impact_at_infinity (hn : Tendsto n atTop (𝓝 1)) :
    Tendsto (fun s => P.y s * P.vx s - P.x s * P.vy s) atBot (𝓝 b) ∧
    Tendsto (fun s => P.y s * P.vx s - P.x s * P.vy s) atTop (𝓝 b) := by
  have he : (fun s => P.y s * P.vx s - P.x s * P.vy s) = fun s => b / n (P.r s) := by
    funext s
    rw [eq_div_iff (E.n_pos (P.outside s).le).ne']
    linear_combination -P.cross s
  rw [he]
  have aux {l : Filter ℝ} (h : Tendsto P.r l atTop) :
      Tendsto (fun s => b / n (P.r s)) l (𝓝 b) := by
    simpa only [Function.comp_def, div_one] using!
      (tendsto_const_nhds (x := b)).div (hn.comp h) one_ne_zero
  exact ⟨aux P.escapes.1, aux P.escapes.2⟩

/-- Continuous lift of the clockwise turn with zero incoming value. -/
def turn (s : ℝ) : ℝ := E.phase (P.q s) + E.angle / 2

theorem turn_deriv (s : ℝ) : HasDerivAt P.turn (P.rate s) s := by
  refine (((E.phase_deriv _).comp s (P.q_deriv s)).add_const (E.angle / 2)).congr_deriv ?_
  rw [P.rate_pullback]
  exact mul_comm _ _

theorem turn_limits : Tendsto P.turn atBot (𝓝 0) ∧ Tendsto P.turn atTop (𝓝 E.angle) := by
  constructor
  · simpa only [Function.comp_def, neg_add_cancel] using!
      (E.phase_bot.comp P.q_ranges.2.1).add_const (E.angle / 2)
  · simpa only [Function.comp_def, add_halves] using!
      (E.phase_top.comp P.q_ranges.2.2.1).add_const (E.angle / 2)

theorem velocity_deriv (s : ℝ) :
    HasDerivAt P.vx (P.rate s * P.vy s) s ∧
    HasDerivAt P.vy (-(P.rate s * P.vx s)) s := by
  obtain ⟨hx, hy⟩ := P.velocity_diff s
  have h := (hx.hasDerivAt.pow 2).add (hy.hasDerivAt.pow 2)
  have he : (fun t => P.vx t ^ 2 + P.vy t ^ 2) = fun _ => (1 : ℝ) := funext P.unit
  have hu : 2 * P.vx s * deriv P.vx s + 2 * P.vy s * deriv P.vy s = 0 := by
    have h' : HasDerivAt (fun t => P.vx t ^ 2 + P.vy t ^ 2)
        (2 * P.vx s * deriv P.vx s + 2 * P.vy s * deriv P.vy s) s := by
      refine h.congr_deriv ?_
      norm_num
    rw [he] at h'
    exact h'.unique (hasDerivAt_const _ _)
  constructor
  · refine hx.hasDerivAt.congr_deriv ?_
    unfold rate
    linear_combination P.vx s / 2 * hu - deriv P.vx s * P.unit s
  · refine hy.hasDerivAt.congr_deriv ?_
    unfold rate
    linear_combination P.vy s / 2 * hu - deriv P.vy s * P.unit s

theorem direction :
    ∃ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 ∧
      (∀ s, P.vx s = X * cos (P.turn s) + Y * sin (P.turn s)) ∧
      (∀ s, P.vy s = Y * cos (P.turn s) - X * sin (P.turn s)) := by
  let f := fun s => P.vx s * cos (P.turn s) - P.vy s * sin (P.turn s)
  let g := fun s => P.vy s * cos (P.turn s) + P.vx s * sin (P.turn s)
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    obtain ⟨hx, hy⟩ := P.velocity_deriv s
    refine ((hx.mul (P.turn_deriv s).cos).sub (hy.mul (P.turn_deriv s).sin)).congr_deriv ?_
    ring
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    obtain ⟨hx, hy⟩ := P.velocity_deriv s
    refine ((hy.mul (P.turn_deriv s).cos).add (hx.mul (P.turn_deriv s).sin)).congr_deriv ?_
    ring
  have hf₀ (s : ℝ) := is_const_of_deriv_eq_zero
    (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 0 s
  have hg₀ (s : ℝ) := is_const_of_deriv_eq_zero
    (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) 0 s
  refine ⟨f 0, g 0, ?_, ?_, ?_⟩
  · dsimp only [f, g]
    linear_combination (P.vx 0 ^ 2 + P.vy 0 ^ 2) * Real.sin_sq_add_cos_sq (P.turn 0) + P.unit 0
  · intro s
    rw [hf₀ s, hg₀ s]
    dsimp only [f, g]
    linear_combination -P.vx s * Real.sin_sq_add_cos_sq (P.turn s)
  · intro s
    rw [hf₀ s, hg₀ s]
    dsimp only [f, g]
    linear_combination -P.vy s * Real.sin_sq_add_cos_sq (P.turn s)

/-- The outgoing asymptotic tangent is the incoming one rotated by -angle. -/
theorem asymptotic_velocity :
    ∃ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 ∧
      Tendsto P.vx atBot (𝓝 X) ∧ Tendsto P.vy atBot (𝓝 Y) ∧
      Tendsto P.vx atTop (𝓝 (X * cos E.angle + Y * sin E.angle)) ∧
      Tendsto P.vy atTop (𝓝 (Y * cos E.angle - X * sin E.angle)) := by
  obtain ⟨X, Y, hu, hx, hy⟩ := P.direction
  have ⟨hm, hp⟩ := P.turn_limits
  have hcm : Tendsto (fun s => cos (P.turn s)) atBot (𝓝 (cos 0)) :=
    (Real.continuous_cos.tendsto _).comp hm
  have hsm : Tendsto (fun s => sin (P.turn s)) atBot (𝓝 (sin 0)) :=
    (Real.continuous_sin.tendsto _).comp hm
  have hcp : Tendsto (fun s => cos (P.turn s)) atTop (𝓝 (cos E.angle)) :=
    (Real.continuous_cos.tendsto _).comp hp
  have hsp : Tendsto (fun s => sin (P.turn s)) atTop (𝓝 (sin E.angle)) :=
    (Real.continuous_sin.tendsto _).comp hp
  rw [funext hx, funext hy]
  refine ⟨X, Y, hu, ?_, ?_, ?_, ?_⟩
  · simpa using (hcm.const_mul X).add (hsm.const_mul Y)
  · simpa using (hcm.const_mul Y).sub (hsm.const_mul X)
  · exact (hcp.const_mul X).add (hsp.const_mul Y)
  · exact (hcp.const_mul Y).sub (hsp.const_mul X)

end Ray
end SeedCore.V5.B5Bend
end
