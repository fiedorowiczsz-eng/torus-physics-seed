import SeedCore.V5.Monopole.B3FluxExterior

/-!
# Gładki reprezentant stopnia dla pola klasy C¹

Wystarczy znać całkowitość dla gładkich odwzorowań sfery. Na wybranej
sferze aproksymujemy kierunek z błędem mniejszym od 1/2. Łączymy obie
wartości na powłoce, na której nie ma zer, po czym stosujemy wzór Gaussa.
Otrzymujemy dokładnie tę samą całkę stopnia.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped ContDiff

namespace Trace

private theorem scale_smooth : ContDiff ℝ ∞ Smooth.scale := by
  have hp (s : ℝ) : 0 < s ^ 2 + Smooth.bump (8 * s) := by
    by_cases h : s = 0
    · simpa [h] using (show 0 < Smooth.bump 0 by rw [Smooth.bump_one (by norm_num)]; norm_num)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) Smooth.bump.nonneg
  have hd : ContDiff ℝ ∞ (fun s : ℝ => s ^ 2 + Smooth.bump (8 * s)) :=
    (contDiff_id.pow 2).add (Smooth.bump.contDiff.comp (contDiff_const.mul contDiff_id))
  exact ((hd.sqrt (fun s => (hp s).ne')).sqrt
    (fun s => (sqrt_pos_of_pos (hp s)).ne')).inv
      (fun s => (sqrt_pos_of_pos (sqrt_pos_of_pos (hp s))).ne')

/-- Gładka funkcja radialna, która dla normy co najmniej 1/2 zwraca kierunek. -/
def project (x : Space) : Space := Smooth.scale (‖x‖ ^ 2) • x

theorem project_smooth : ContDiff ℝ ∞ project := by
  have hid : ContDiff ℝ ∞ (id : Space → Space) := contDiff_id
  exact (scale_smooth.comp (hid.norm_sq ℝ)).smul hid

theorem project_eq {x : Space} (hx : 1 / 2 ≤ ‖x‖) : project x = ‖x‖⁻¹ • x := by
  rw [project, Smooth.scale_sq hx]

theorem project_unit {x : Space} (hx : 1 / 2 ≤ ‖x‖) : ‖project x‖ = 1 := by
  rw [project_eq hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (by linarith : ‖x‖ ≠ 0)]

private theorem approx_sphere {f : Space → Space} (hf : Continuous f) :
    ∃ g : Space → Space, ContDiff ℝ ∞ g ∧
      ∀ x : Space, ‖x‖ = 1 → ‖g x - f x‖ < 1 / 2 := by
  have hl : TendstoLocallyUniformly (fun k => Approx.smooth k f) f atTop := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x => ?_
    exact (((hf.tendsto x).comp tendsto_snd).prodMk_nhds
      (Approx.smooth_tendsto hf tendsto_fst tendsto_snd)).mono_right (nhds_le_uniformity _)
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hl) _
    (isCompact_sphere (0 : Space) 1)
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hu (1 / 2) (by norm_num)).exists
  refine ⟨Approx.smooth k f, ?_, fun x hx => ?_⟩
  · exact (Approx.kernel k).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (Approx.kernel k).contDiff_normed hf.locallyIntegrable
  · rw [← dist_eq_norm, dist_comm]
    exact hk x (by rw [Metric.mem_sphere, dist_zero_right, hx])

private def bridge (f g : Space → Space) : SpatialFields :=
  ⟨fun _ _ => 0, fun x => f (project x) +
    ((‖x‖ ^ 2 - 1) / 3) • (g (project x) - f (project x))⟩

private theorem bridge_regular {f g : Space → Space}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ 1 (bridge f g).higgs := by
  have hp : ContDiff ℝ 1 project := project_smooth.of_le (by simp)
  have hg' : ContDiff ℝ 1 g := hg.of_le (by simp)
  have ht : ContDiff ℝ 1 (fun x : Space => (‖x‖ ^ 2 - 1) / 3) :=
    (((show ContDiff ℝ 1 (id : Space → Space) from contDiff_id).norm_sq ℝ).sub
      (show ContDiff ℝ 1 (fun _ : Space => (1 : ℝ)) from contDiff_const)).div_const 3
  exact (hf.comp hp).add (ht.smul ((hg'.comp hp).sub (hf.comp hp)))

private theorem bridge_nonzero {f g : Space → Space} (hu : ∀ x : Space, ‖x‖ = 1 → ‖f x‖ = 1)
    (hd : ∀ x : Space, ‖x‖ = 1 → ‖g x - f x‖ < 1 / 2)
    (x : Space) (hx : 1 ≤ ‖x‖) (hx' : ‖x‖ ≤ 2) : (bridge f g).higgs x ≠ 0 := by
  have hn := project_unit (show 1 / 2 ≤ ‖x‖ by linarith)
  have hl : 0 ≤ (‖x‖ ^ 2 - 1) / 3 := by nlinarith
  have hh : (‖x‖ ^ 2 - 1) / 3 ≤ 1 := by nlinarith
  have hb : ‖((‖x‖ ^ 2 - 1) / 3) • (g (project x) - f (project x))‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans_lt (hd _ hn)
  intro he
  have hz : ((‖x‖ ^ 2 - 1) / 3) • (g (project x) - f (project x)) = -f (project x) :=
    eq_neg_of_add_eq_zero_right he
  rw [hz, norm_neg, hu _ hn] at hb
  norm_num at hb

private theorem bridge_values {f g : Space → Space} (hu : ∀ x : Space, ‖x‖ = 1 → ‖f x‖ = 1)
    (hd : ∀ x : Space, ‖x‖ = 1 → ‖g x - f x‖ < 1 / 2) :
    direction (bridge f g) 1 = (fun θ φ => f (sphere θ φ)) ∧
    direction (bridge f g) 2 = (fun θ φ => project (g (sphere θ φ))) := by
  constructor
  · funext θ φ
    have hs := norm_sphere θ φ
    have he : project (sphere θ φ) = sphere θ φ := by
      rw [project_eq (by rw [hs]; norm_num), hs, inv_one, one_smul]
    simp [direction, unitHiggs, bridge, hs, he, hu _ hs]
  · funext θ φ
    have hs := norm_sphere θ φ
    have hn := norm_radial_sphere (by norm_num : (0 : ℝ) ≤ 2) θ φ
    have he : project ((2 : ℝ) • sphere θ φ) = sphere θ φ := by
      rw [project_eq (by rw [hn]; norm_num), hn, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hb : (bridge f g).higgs ((2 : ℝ) • sphere θ φ) = g (sphere θ φ) := by
      simp only [bridge, hn, he, show ((2 : ℝ) ^ 2 - 1) / 3 = 1 by norm_num, one_smul]
      abel
    have hl : 1 / 2 ≤ ‖g (sphere θ φ)‖ := by
      linarith [norm_sub_norm_le (f (sphere θ φ)) (g (sphere θ φ)),
        norm_sub_rev (f (sphere θ φ)) (g (sphere θ φ)), hd _ hs, hu _ hs]
    rw [direction, unitHiggs, hb, project_eq hl]

/-- Gładki reprezentant ma dokładnie taki sam stopień jak pole wyjściowe. -/
theorem smooth_representative {f : Space → Space} (hf : ContDiff ℝ 1 f)
    (hu : ∀ x : Space, ‖x‖ = 1 → ‖f x‖ = 1) :
    ∃ g : Space → Space, ContDiff ℝ ∞ g ∧ (∀ x : Space, ‖x‖ = 1 → ‖g x‖ = 1) ∧
      degree (fun θ φ => g (sphere θ φ)) = degree (fun θ φ => f (sphere θ φ)) := by
  obtain ⟨g, hg, hd⟩ := approx_sphere hf.continuous
  refine ⟨project ∘ g, project_smooth.comp hg, fun x hx => ?_, ?_⟩
  · apply project_unit
    linarith [norm_sub_norm_le (f x) (g x), norm_sub_rev (f x) (g x), hd _ hx, hu _ hx]
  · have he := sphereDegree_eq_of_annulus (bridge_regular hf hg) zero_le_one
      (by norm_num : (1 : ℝ) ≤ 2) (bridge_nonzero hu hd)
    rwa [sphereDegree, sphereDegree, (bridge_values hu hd).1, (bridge_values hu hd).2] at he

end Trace

/-- Punkt podłączenia całkowitości dla gładkiej sfery do klasy regularności SEED. -/
theorem smooth_degree_representative {p : SpatialFields} (hp : ContDiff ℝ 1 p.higgs)
    {R : ℝ} (hR : 0 ≤ R) (hu : ∀ x : Space, ‖x‖ = R → p.higgs x ≠ 0) :
    ∃ g : Space → Space, ContDiff ℝ ∞ g ∧ (∀ x : Space, ‖x‖ = 1 → ‖g x‖ = 1) ∧
      degree (fun θ φ => g (sphere θ φ)) = sphereDegree p R := by
  obtain ⟨f, hf, he⟩ := unitHiggs_extension hp (isCompact_sphere 0 R)
    (fun x hx => hu x (by simpa [Metric.mem_sphere] using hx))
  have hs (x : Space) (hx : ‖x‖ = 1) : f (R • x) = unitHiggs p (R • x) ∧ ‖f (R • x)‖ = 1 :=
    (he (R • x) (by rw [Metric.mem_sphere, dist_zero_right, norm_smul, hx, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hR])).self_of_nhds
  have hd : direction p R = fun θ φ => f (R • sphere θ φ) := by
    funext θ φ
    exact (hs _ (norm_sphere θ φ)).1.symm
  rw [sphereDegree, hd]
  have hscale : ContDiff ℝ 1 (fun x : Space => R • x) := by fun_prop
  exact Trace.smooth_representative (f := fun x => f (R • x))
    (hf.comp hscale) (fun x hx => (hs _ hx).2)

/-- Każdy sektor skończonej energii z podaną granicą modułu jest stopniem
pewnego gładkiego odwzorowania sfery jednostkowej w siebie. -/
theorem fluxSector_smooth_representative {p : SpatialFields} (hp : RegularFields p)
    (hi : Integrable (spatialMass p)) (hv : Vacuum p) :
    ∃ g : Space → Space, ContDiff ℝ ∞ g ∧ (∀ x : Space, ‖x‖ = 1 → ‖g x‖ = 1) ∧
      FluxSector (degree (fun θ φ => g (sphere θ φ))) p := by
  obtain ⟨R, hR, hpos, hs⟩ := (hv.on_spheres.and
    ((eventually_ge_atTop (0 : ℝ)).and (fluxSector_sphereDegree hp hi hv))).exists
  obtain ⟨g, hg, hu, he⟩ := smooth_degree_representative hp.2 hpos
    (fun x hx => norm_pos_iff.mp (by linarith [(hR x hx).1]))
  exact ⟨g, hg, hu, he.symm ▸ hs⟩

end SeedCore.V5.B3Flux
