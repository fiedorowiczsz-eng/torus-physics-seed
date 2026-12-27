import SeedCore.V5.Monopole.B3FluxCOne
import SeedCore.V5.Monopole.B3FluxExact

/-!
# Relacja strumień–stopień bez założenia stałości stopnia

Wystarczają regularność SEED, skończona energia i granica modułu Higgsa.
Stałość na powłokach bez zer wynika z objętościowej postaci całki stopnia.
Dla konkretnej konfiguracji jedno obliczenie tej całki na dowolnej sferze
obejmującej wszystkie zera wyznacza sektor.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real

variable {p : SpatialFields} {r R q : ℝ}

/-- Gładkie w sensie C¹ przedłużenie kierunku z otoczenia dowolnego zbioru
zwartego, na którym pole jest niezerowe. Poza tym otoczeniem wartości
przedłużenia nie muszą leżeć na sferze. -/
theorem unitHiggs_extension (hp : ContDiff ℝ 1 p.higgs) {K : Set Space} (hK : IsCompact K)
    (hu : ∀ x ∈ K, p.higgs x ≠ 0) :
    ∃ f : Space → Space, ContDiff ℝ 1 f ∧ ∀ x ∈ K,
      ∀ᶠ y in 𝓝 x, f y = unitHiggs p y ∧ ‖f y‖ = 1 := by
  rcases K.eq_empty_or_nonempty with h | h
  · subst K
    exact ⟨p.higgs, hp, fun _ hx => hx.elim⟩
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn h hp.continuous.norm.continuousOn
  have hn := norm_pos_iff.mpr (hu a ha)
  let k := ‖p.higgs a‖⁻¹
  have hk : 0 < k := inv_pos.mpr hn
  let w := weighted p (fun _ => k)
  have hw : ContDiff ℝ 1 w.higgs :=
    (show ContDiff ℝ 1 (fun _ : Space => k) from contDiff_const).smul hp
  have hm : ContDiff ℝ 1 Smooth.scale := Smooth.scale_contDiff.of_le (by norm_num)
  refine ⟨(normalized w).higgs, (hm.comp (hw.norm_sq ℝ)).smul hw, fun x hx => ?_⟩
  have hx' : 1 / 2 < ‖w.higgs x‖ := by
    change 1 / 2 < ‖k • p.higgs x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (hmin hx) hk.le)
    rw [show k * ‖p.higgs a‖ = 1 from inv_mul_cancel₀ hn.ne']
    norm_num
  filter_upwards [(hw.continuous.norm.tendsto x).eventually (lt_mem_nhds hx')] with y hy
  exact ⟨(normalized_higgs (p := w) hy.le).trans (congrFun (unitHiggs_rescale p hk) y),
    normalized_unit hy.le⟩

private theorem current_on_shell {f : Space → Space} (hf : ContDiff ℝ 1 f)
    (hr : 0 ≤ r) (hle : r ≤ R)
    (hu : ∀ x : Space, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ᶠ y in 𝓝 x, ‖f y‖ = 1) :
    sphereCurrent (degreeCurrent f) R = sphereCurrent (degreeCurrent f) r := by
  have hi := continuous_ball_integrable (f := fun x => 3 * jacobian3 f x)
    (continuous_const.mul (jacobian3_continuous hf)) R
  rw [← degree_gauss hf (hr.trans hle), ← degree_gauss hf hr, ← sub_eq_zero,
    ← setIntegral_sdiff measurableSet_ball hi (Metric.ball_subset_ball hle)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hx₀ : ‖x‖ < R := by simpa [Metric.mem_ball] using hx.1
  have hx₁ : r ≤ ‖x‖ := by simpa [Metric.mem_ball] using hx.2
  rw [jacobian3_zero_of_unit hf (hu x hx₁ hx₀.le), mul_zero]

/-- Brak zer Higgsa w powłoce domkniętej wystarcza do równości obu całek.
Twierdzenie nie wymaga żadnych własności koneksji. -/
theorem sphereDegree_eq_of_annulus (hp : ContDiff ℝ 1 p.higgs)
    (hr : 0 ≤ r) (hle : r ≤ R)
    (hu : ∀ x : Space, r ≤ ‖x‖ → ‖x‖ ≤ R → p.higgs x ≠ 0) :
    sphereDegree p R = sphereDegree p r := by
  let K := Metric.closedBall (0 : Space) R \ Metric.ball (0 : Space) r
  have hm (x : Space) : x ∈ K ↔ ‖x‖ ≤ R ∧ r ≤ ‖x‖ := by
    simp [K, Metric.mem_closedBall, Metric.mem_ball]
  have hK : IsCompact K := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  obtain ⟨f, hf, he⟩ := unitHiggs_extension hp hK
    (fun x hx => hu x ((hm x).mp hx).2 ((hm x).mp hx).1)
  have hf' (t : ℝ) (ht : r ≤ t) (ht' : t ≤ R) :
      sphereDegree p t = sphereCurrent (degreeCurrent f) t / (4 * π) := by
    rw [sphereCurrent_degree hf t, sphereDegree]
    congr 1
    funext θ φ
    have hx : t • sphere θ φ ∈ K := by
      rw [hm, norm_radial_sphere (hr.trans ht)]
      exact ⟨ht', ht⟩
    exact (he _ hx).self_of_nhds.1.symm
  have h := current_on_shell hf hr hle (fun x hx hx' =>
    (he x ((hm x).mpr ⟨hx', hx⟩)).mono fun _ hy => hy.2)
  rw [hf' R hle le_rfl, hf' r le_rfl hle, h]

theorem sphereDegree_zero_radius (p : SpatialFields) : sphereDegree p 0 = 0 := by
  simp [sphereDegree, degree, direction, det3_coords]

theorem sphereDegree_zero_of_no_zero (hp : ContDiff ℝ 1 p.higgs) (hR : 0 ≤ R)
    (hu : ∀ x : Space, ‖x‖ ≤ R → p.higgs x ≠ 0) : sphereDegree p R = 0 := by
  rw [sphereDegree_eq_of_annulus hp le_rfl hR (fun x _ hx => hu x hx), sphereDegree_zero_radius]

/-- Formuła dla pojedynczej sfery, gdy wszystkie zera pola są wewnątrz niej. -/
theorem fluxSector_of_exterior (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) (hr : 0 ≤ r) (hu : ∀ x : Space, r ≤ ‖x‖ → p.higgs x ≠ 0) :
    FluxSector (sphereDegree p r) p := by
  apply fluxSector_of_degree hp hi hv
  filter_upwards [eventually_ge_atTop r] with R hR
  exact sphereDegree_eq_of_annulus hp.2 hr hR (fun x hx _ => hu x hx)

/-- Na wszystkich dostatecznie dużych sferach całka stopnia wyznacza sektor.
Nie ma przesłanki o istnieniu ani o wartości granicy którejkolwiek całki. -/
theorem fluxSector_sphereDegree (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) : ∀ᶠ R : ℝ in atTop, FluxSector (sphereDegree p R) p := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp hv.on_spheres
  filter_upwards [eventually_ge_atTop (max 0 r)] with R hR
  obtain ⟨hpos, hfar⟩ := max_le_iff.mp hR
  apply fluxSector_of_exterior hp hi hv hpos
  intro x hx
  have hn := (hr _ (hfar.trans hx) x rfl).1
  exact norm_pos_iff.mp (by linarith)

theorem sphereDegree_eq_fluxValue (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) : ∀ᶠ R : ℝ in atTop, sphereDegree p R = fluxValue p :=
  (fluxSector_sphereDegree hp hi hv).mono fun _ hs =>
    tendsto_nhds_unique hs.flux (spatialFlux_tendsto hp hi)

/-- Zbieżność różnicy dla wszystkich promieni, niezależna od tempa zbieżności modułu. -/
theorem spatialFlux_sub_degree_tendsto (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) : Tendsto (fun R => spatialFlux p R - sphereDegree p R) atTop (𝓝 0) := by
  have ht : Tendsto (sphereDegree p) atTop (𝓝 (fluxValue p)) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm (sphereDegree_eq_fluxValue hp hi hv))
  have hs : Tendsto (spatialFlux p) atTop (𝓝 (fluxValue p)) := spatialFlux_tendsto hp hi
  simpa only [sub_self] using hs.sub ht

theorem fluxSector_iff_degree (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) : FluxSector q p ↔ ∀ᶠ R : ℝ in atTop, sphereDegree p R = q :=
  ⟨fun hq => (fluxSector_sphereDegree hp hi hv).mono fun _ hs =>
    tendsto_nhds_unique hs.flux hq.flux, fluxSector_of_degree hp hi hv⟩

/-- Niezerowy sektor wymusza co najmniej jedno zero pola w przestrzeni. -/
theorem exists_higgs_zero (hs : FluxSector q p) (hv : Vacuum p) (hq : q ≠ 0) :
    ∃ x : Space, p.higgs x = 0 := by
  by_contra! h
  have ht := fluxSector_of_exterior hs.regular hs.finite hv (le_refl 0) (fun x _ => h x)
  exact hq ((tendsto_nhds_unique hs.flux ht.flux).trans (sphereDegree_zero_radius p))

end SeedCore.V5.B3Flux
