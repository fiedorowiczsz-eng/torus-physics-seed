import SeedCore.V5.Monopole.B3FluxBase

/-!
# Prądy przez sfery i kontrola ogona energii

Wszystkie całki w tym module używają miary i prądów z SEED. Dwa kroki
analityczne są odrębne. Ogon dywergencji kontroluje zmianę strumienia
pomiędzy sferami. Skończona całka w przestrzeni daje dowolnie małe
całki po wybranych sferach, bez wniosku o ich zbieżności dla wszystkich promieni.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

abbrev Current := Fin 3 → Space → ℝ

theorem norm_radial_unit {R : ℝ} (hR : 0 ≤ R) (n : UnitSphere) :
    ‖R • (n : Space)‖ = R := by
  rw [norm_smul, show ‖(n : Space)‖ = 1 by simp, Real.norm_eq_abs, abs_of_nonneg hR, mul_one]

theorem integrable_angle {f : UnitSphere → ℝ} (h : Continuous f) :
    Integrable f solidAngle :=
  integrableOn_univ.mp (h.continuousOn.integrableOn_compact isCompact_univ)

private def normal (J : Current) (R : ℝ) (n : UnitSphere) :=
  ∑ i : Fin 3, (n : Space) i * J i (R • (n : Space))

private theorem normal_integrable {J : Current} (hJ : ∀ i, Continuous (J i)) (R : ℝ) :
    Integrable (normal J R) solidAngle := by
  apply integrable_angle
  unfold normal
  fun_prop

theorem sphereCurrent_congr {J K : Current} {R : ℝ} (hR : 0 ≤ R)
    (he : ∀ i, ∀ x : Space, ‖x‖ = R → J i x = K i x) :
    sphereCurrent J R = sphereCurrent K R := by
  unfold sphereCurrent
  simp only [he _ _ (norm_radial_unit hR _)]

theorem sphereCurrent_sub {J K : Current} (hJ : ∀ i, Continuous (J i))
    (hK : ∀ i, Continuous (K i)) (R : ℝ) :
    sphereCurrent (J - K) R = sphereCurrent J R - sphereCurrent K R := by
  have he : normal (J - K) R = normal J R - normal K R := by
    funext n
    simp [normal, mul_sub, Finset.sum_sub_distrib]
  change R ^ 2 * ∫ n, normal (J - K) R n ∂solidAngle =
    R ^ 2 * (∫ n, normal J R n ∂solidAngle) - R ^ 2 * ∫ n, normal K R n ∂solidAngle
  simp only [he, Pi.sub_apply]
  rw [integral_sub (normal_integrable hJ R) (normal_integrable hK R), mul_sub]

theorem sphereCurrent_add {J K : Current} (hJ : ∀ i, Continuous (J i))
    (hK : ∀ i, Continuous (K i)) (R : ℝ) :
    sphereCurrent (J + K) R = sphereCurrent J R + sphereCurrent K R := by
  have he := sphereCurrent_sub (J := J + K) (K := K) (fun i => (hJ i).add (hK i)) hK R
  rw [add_sub_cancel_right] at he
  exact (sub_eq_iff_eq_add.mp he.symm)

private theorem abs_unit_le_one (n : UnitSphere) (i : Fin 3) : |(n : Space) i| ≤ 1 := by
  have he : ∑ j : Fin 3, (n : Space) j ^ 2 = 1 ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, show ‖(n : Space)‖ = 1 by simp]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs, ← he]
  exact Finset.single_le_sum (f := fun j => (n : Space) j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ _)

/-- Liniowa kontrola dowolnego prądu przez skalarne ograniczenie jego składowych. -/
theorem sphereCurrent_le_layer {J : Current} {f : Space → ℝ} {R : ℝ}
    (hJ : ∀ i, Continuous (J i)) (hf : Continuous f) (hR : 0 ≤ R)
    (hb : ∀ i : Fin 3, ∀ x : Space, ‖x‖ = R → |J i x| ≤ f x) :
    |sphereCurrent J R| ≤ 3 * sphericalLayer f R := by
  have h (n : UnitSphere) : |normal J R n| ≤ 3 * f (R • (n : Space)) := by
    calc
      _ ≤ ∑ i : Fin 3, |(n : Space) i * J i (R • (n : Space))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, f (R • (n : Space)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_unit_le_one n i)).trans
          (hb i _ (norm_radial_unit hR n))
      _ = _ := by simp
  have hi : Integrable (fun n : UnitSphere => f (R • (n : Space))) solidAngle :=
    integrable_angle (by fun_prop)
  have he := abs_integral_le_integral_abs.trans
    (integral_mono (normal_integrable hJ R).abs (hi.const_mul 3) h)
  rw [integral_const_mul] at he
  change |R ^ 2 * ∫ n, normal J R n ∂solidAngle| ≤ _
  rw [abs_mul, abs_of_nonneg (sq_nonneg R), sphericalLayer, mul_left_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem layer_const_mul (f : Space → ℝ) (c R : ℝ) :
    sphericalLayer (fun x => c * f x) R = c * sphericalLayer f R := by
  rw [sphericalLayer, sphericalLayer, integral_const_mul, mul_left_comm]

/-- Twierdzenie Gaussa na powłoce i oszacowanie przez ogon całki przestrzennej. -/
theorem sphereCurrent_change {J : Current} {E : Space → ℝ}
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) (hi : Integrable E) (hn : ∀ x, 0 ≤ E x)
    {r R : ℝ} (hr : 0 ≤ r) (hle : r ≤ R)
    (hb : ∀ x : Space, r ≤ ‖x‖ → |cartesianDiv J x| ≤ E x) :
    |sphereCurrent J R - sphereCurrent J r| ≤
      (∫ x, E x) - ∫ x in Metric.ball (0 : Space) r, E x := by
  have hd := continuous_ball_integrable (cartesianDiv_continuous hJ) R
  have hs : Metric.ball (0 : Space) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball hle
  rw [← gauss_ball hJ (hr.trans hle), ← gauss_ball hJ hr,
    ← setIntegral_sdiff measurableSet_ball hd hs]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x in Metric.ball (0 : Space) R \ Metric.ball 0 r, E x := by
      apply setIntegral_mono_on ((hd.mono_set Set.sdiff_subset).abs) hi.integrableOn
        (measurableSet_ball.diff measurableSet_ball)
      intro x hx
      exact hb x (by simpa [Metric.mem_ball] using hx.2)
    _ ≤ _ := by
      rw [setIntegral_sdiff measurableSet_ball hi.integrableOn hs]
      exact sub_le_sub (setIntegral_le_integral hi (Eventually.of_forall hn)) le_rfl

theorem tail_small {E : Space → ℝ} (hi : Integrable E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, (∫ x, E x) - (∫ x in Metric.ball (0 : Space) r, E x) < ε := by
  have hc : AECover volume atTop (fun r : ℝ => Metric.ball (0 : Space) r) :=
    aecover_ball tendsto_id
  have ht := hc.integral_tendsto_of_countably_generated hi
  filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hε))] with r hr
  linarith

/-- Sfery z dowolnie małą energią występują dowolnie daleko. -/
theorem small_layers {E : Space → ℝ} (hc : Continuous E) (hi : Integrable E)
    (hn : ∀ x, 0 ≤ E x) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ r : ℝ in atTop, sphericalLayer E r < ε := by
  intro h
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp h
  obtain ⟨r, hr, htail⟩ := ((eventually_ge_atTop (max 0 r₀)).and (tail_small hi hε)).exists
  obtain ⟨hr, hr'⟩ := max_le_iff.mp hr
  have hs := sphericalLayer_continuous hc
  have hm := intervalIntegral.integral_mono_on (μ := volume) (a := r) (b := r + 1) (by linarith)
    (intervalIntegrable_const (c := ε)) (hs.intervalIntegrable _ _)
    (fun x hx => le_of_not_gt (hr₀ x (hr'.trans hx.1)))
  rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at hm
  have hu := setIntegral_le_integral (s := Metric.ball (0 : Space) (r + 1)) hi
    (Eventually.of_forall hn)
  rw [polar_ball (by linarith) hi.integrableOn,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hs.intervalIntegrable 0 r) (hs.intervalIntegrable r (r + 1))] at hu
  rw [polar_ball hr hi.integrableOn] at htail
  linarith

/-- Jedyny możliwy limit, gdy błąd jest kontrolowany przez warstwy całkowalnej gęstości. -/
theorem eq_of_layer_control {E : Space → ℝ} (hc : Continuous E) (hi : Integrable E)
    (hn : ∀ x, 0 ≤ E x) {F : ℝ → ℝ} {a q : ℝ} (ht : Tendsto F atTop (𝓝 a))
    (he : ∀ᶠ r : ℝ in atTop, |F r - q| ≤ sphericalLayer E r) : a = q := by
  by_contra hne
  have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hl := (ht.sub_const q).abs.eventually
    (lt_mem_nhds (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hne))))
  obtain ⟨r, hx, hr, hy⟩ := ((small_layers hc hi hn hp).and_eventually (he.and hl)).exists
  exact (not_lt_of_ge hr) (hx.trans hy)

end SeedCore.V5.B3Flux
