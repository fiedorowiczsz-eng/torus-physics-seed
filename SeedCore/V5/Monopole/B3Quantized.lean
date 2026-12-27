import SeedCore.V5.Monopole.B3Flux
import SeedCore.V5.Monopole.B3IntRadius
import SeedCore.V5.Monopole.B3IntManifold
import SeedCore.V5.Monopole.B3HomCartesian

/-!
The three calculations use the same coordinates and the same orientation.
Integrality is discharged inside the theory, including the C¹ regularity
of the v4 Higgs field. The energy assumption is separate from the degree
on any given sphere. The existence of an interior zero is a consequence.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Quantized

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped ContDiff
open B3Flux


theorem same_degree (f : ℝ → ℝ → Space) : B3Flux.degree f = B3Hom.degree f := by
  simp only [B3Flux.degree,B3Hom.degree,B3Hom.density,B3Flux.det3_coords,B3Hom.det3]

theorem angular (p : SpatialFields) (R : ℝ) :
    sphereDegree p R = B3Int.degreeAt R (unitHiggs p) := by
  rw [sphereDegree,same_degree]
  rfl

theorem smooth_integrality (g : Space → Space) (hg : ContDiff ℝ ∞ g)
    (hu : ∀ x : Space, ‖x‖ = 1 → ‖g x‖ = 1) :
    ∃ k : ℤ, degree (fun θ φ => g (sphere θ φ)) = (k : ℝ) := by
  rw [same_degree]
  exact B3Int.degree_integer g (hg.of_le (by norm_num)).contDiffOn hu

variable {p : SpatialFields} {R : ℝ}

theorem integral_charge (hp : ContDiff ℝ 1 p.higgs) (hR : 0 ≤ R)
    (hu : ∀ x : Space, ‖x‖ = R → p.higgs x ≠ 0) :
    ∃! k : ℤ, kroneckerCharge (unitHiggs p) R = k ∧ sphereDegree p R = k := by
  obtain ⟨g,hg,hgu,he⟩ := smooth_degree_representative hp hR hu
  obtain ⟨k,hk⟩ := smooth_integrality g hg hgu
  rw [kronecker_eq_sphereDegree hp hR hu,← he,hk]
  exact ⟨k,⟨rfl,rfl⟩,fun _ h => Int.cast_injective h.1.symm⟩

theorem sector_integer (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) :
    ∃! k : ℤ, FluxSector (k : ℝ) p := by
  obtain ⟨k,hk,_⟩ := quantization_of_smooth_degree smooth_integrality hp hi hv
  exact ⟨k,hk,fun _ h => Int.cast_injective (tendsto_nhds_unique h.flux hk.flux)⟩

/-- All three equalities hold at every enclosing radius, not just almost everywhere. -/
theorem exterior {k : ℝ} (hq : FluxSector (k : ℝ) p) (hv : Vacuum p) (hR : 0 ≤ R)
    (hu : ∀ x : Space, R ≤ ‖x‖ → p.higgs x ≠ 0) :
    kroneckerCharge (unitHiggs p) R = k ∧ sphereDegree p R = k ∧
    B3Int.degreeAt R (unitHiggs p) = k ∧
    |spatialFlux p R - k| ≤ spatialEnergy p -
      ∫ x in Metric.ball (0 : Space) R, spatialMass p x := by
  have he := tendsto_nhds_unique
    (fluxSector_of_exterior hq.regular hq.finite hv hR hu).flux hq.flux
  rw [kronecker_eq_sphereDegree hq.regular.2 hR (fun x hx => hu x hx.ge),← angular,he]
  exact ⟨rfl,rfl,rfl,spatialFlux_error_le_tail hq hR⟩

theorem quantized (hp : RegularFields p) (hi : Integrable (spatialMass p)) (hv : Vacuum p) :
    ∃! k : ℤ, FluxSector (k : ℝ) p ∧ |(k : ℝ)| ≤ spatialEnergy p ∧
    (∀ᶠ R : ℝ in atTop, sphereDegree p R = k ∧ kroneckerCharge (unitHiggs p) R = k ∧
      |spatialFlux p R - k| ≤ spatialEnergy p -
        ∫ x in Metric.ball (0 : Space) R, spatialMass p x) := by
  obtain ⟨k,hk,huniq⟩ := sector_integer hp hi hv
  refine ⟨k,⟨hk,spatial_energy_lower hk,?_⟩,fun _ h => huniq _ h.1⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),hv.on_spheres,
    (fluxSector_iff_degree hp hi hv).mp hk] with R hR hu hd
  rw [kronecker_eq_sphereDegree hp.2 hR (fun x hx =>
    norm_pos_iff.mp (by linarith [(hu x hx).1])),hd]
  exact ⟨rfl,rfl,spatialFlux_error_le_tail hk hR⟩

theorem rates_integer (hp : RegularFields p) (hv : Vacuum p) (hb : CoulombBound p)
    (hd : GradientDecay p) :
    ∃! k : ℤ, Tendsto (spatialFlux p) atTop (𝓝 (k:ℝ)) := by
  obtain ⟨R,hR,hu,hs⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hv.on_spheres.and (spatialFlux_limit_of_rates hp hv hb hd))).exists
  obtain ⟨k,⟨_,hk⟩,_⟩ := integral_charge hp.2 hR (fun x hx =>
    norm_pos_iff.mp (by linarith [(hu x hx).1]))
  rw [hk] at hs
  exact ⟨k,hs,fun _ h => Int.cast_injective (tendsto_nhds_unique h hs)⟩

theorem center (p : SpatialFields) : sphereDegree p 0 = 0 := by
  simp [sphereDegree,degree,direction,det3_coords]

theorem forces_zero {q : ℝ} (hs : FluxSector q p) (hv : Vacuum p) (hq : q ≠ 0) :
    ∃ x : Space, p.higgs x = 0 := by
  by_contra! h
  have he := tendsto_nhds_unique hs.flux
    (fluxSector_of_exterior hs.regular hs.finite hv le_rfl (fun x _ => h x) (r := 0)).flux
  exact hq (he.trans (center p))

end SeedCore.V5.B3Quantized
