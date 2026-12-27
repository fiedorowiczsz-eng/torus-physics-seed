import SeedCore.V5.Monopole.B3FluxKronecker
import SeedCore.V5.Monopole.B3FluxRateFamily
import SeedCore.V5.Monopole.B3FluxTrace
import SeedCore.V5.Monopole.B3FluxTail

/-!
# B3.1 — przejście od całkowitości stopnia do kwantowania strumienia

Sam związek całki stopnia ze strumieniem jest bezwarunkowo udowodniony
dla pól regularnych o skończonej energii i granicy modułu jeden.
Jedyną przesłanką topologiczną poniższego interfejsu jest całkowitość
zwykłej całki dla gładkich odwzorowań sfery w sferę. Dla monopola nie jest
potrzebna nawet ta przesłanka.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped ContDiff

/-- Zgodność całki skierowanego prądu Kroneckera z całką kątową. Kierunek
może być osobliwy we wnętrzu sfery, a także w innych punktach poza nią. -/
theorem kronecker_eq_sphereDegree {p : SpatialFields} (hp : ContDiff ℝ 1 p.higgs)
    {R : ℝ} (hR : 0 ≤ R) (hu : ∀ x : Space, ‖x‖ = R → p.higgs x ≠ 0) :
    kroneckerCharge (unitHiggs p) R = sphereDegree p R := by
  obtain ⟨f, hf, he⟩ := unitHiggs_extension hp (isCompact_sphere 0 R)
    (fun x hx => hu x (by simpa [Metric.mem_sphere] using hx))
  have hg (x : Space) (hx : ‖x‖ = R) : f =ᶠ[𝓝 x] unitHiggs p :=
    (he x (by simpa [Metric.mem_sphere] using hx)).mono fun _ hy => hy.1
  have hc : sphereCurrent (degreeCurrent (unitHiggs p)) R =
      sphereCurrent (degreeCurrent f) R := by
    apply sphereCurrent_congr hR
    intro i x hx
    simp only [degreeCurrent, axisDeriv, (hg x hx).fderiv_eq, (hg x hx).self_of_nhds]
  have hd : (fun θ φ => f (R • sphere θ φ)) = direction p R := by
    funext θ φ
    exact (hg _ (norm_radial_sphere hR θ φ)).self_of_nhds
  rw [kroneckerCharge_eq, hc, sphereCurrent_degree hf, hd, sphereDegree]

/-- Postać relacji dla kartezjańskiej całki z gęstości zawierającej symbol ε. -/
theorem fluxSector_kronecker {p : SpatialFields} (hp : RegularFields p)
    (hi : Integrable (spatialMass p)) (hv : Vacuum p) :
    ∀ᶠ R : ℝ in atTop, FluxSector (kroneckerCharge (unitHiggs p) R) p := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), hv.on_spheres,
    fluxSector_sphereDegree hp hi hv] with R hR hu hs
  rw [kronecker_eq_sphereDegree hp.2 hR (fun x hx =>
    norm_pos_iff.mp (by linarith [(hu x hx).1]))]
  exact hs

/-- Niezależne obliczenie sektora z jawnej gęstości kartezjańskiej. -/
theorem monopole_sector_from_kronecker : FluxSector 1 monopole := by
  obtain ⟨R, hR, hs⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (fluxSector_kronecker monopole_regular monopole_finite monopole_vacuum)).exists
  rwa [monopole_kronecker_charge hR] at hs

/-- Na każdej sferze obejmującej wszystkie zera błąd między rzeczywistą całką
strumienia a stopniem nie przekracza energii pozostającej na zewnątrz. -/
theorem spatialFlux_degree_error_le_tail {p : SpatialFields} (hp : RegularFields p)
    (hi : Integrable (spatialMass p)) (hv : Vacuum p) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ x : Space, R ≤ ‖x‖ → p.higgs x ≠ 0) :
    |spatialFlux p R - sphereDegree p R| ≤
      spatialEnergy p - ∫ x in Metric.ball (0 : Space) R, spatialMass p x :=
  spatialFlux_error_le_tail (fluxSector_of_exterior hp hi hv hR hu) hR

/-- Dla jeża BPS współczynnik jeden w ograniczeniu błędu jest osiągany. -/
theorem monopole_degree_tail_eq {R : ℝ} (hR : 0 < R) :
    |spatialFlux monopole R - sphereDegree monopole R| =
      spatialEnergy monopole - ∫ x in Metric.ball (0 : Space) R, spatialMass monopole x := by
  rw [monopole_degree hR]
  exact spatialFlux_error_eq_tail_of_bps monopole_sector_from_degree hR.le bogomolny_vector

/-- Granica bez warunku energetycznego, przy wskazanych potęgach zaniku.
Zerom pola wolno występować wewnątrz ustalonej sfery. -/
theorem spatialFlux_limit_of_rates {p : SpatialFields} (hp : RegularFields p)
    (hv : Vacuum p) (hb : CoulombBound p) (hd : GradientDecay p) :
    ∀ᶠ R : ℝ in atTop, Tendsto (spatialFlux p) atTop (𝓝 (sphereDegree p R)) := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp hv.on_spheres
  filter_upwards [eventually_ge_atTop (max 0 r)] with R hR
  obtain ⟨hpos, hfar⟩ := max_le_iff.mp hR
  apply spatialFlux_tendsto_of_rates hp hv hb hd
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop R] with S hS
  exact (sphereDegree_eq_of_annulus hp.2 hpos hS (fun x hx _ =>
    norm_pos_iff.mp (by linarith [(hr _ (hfar.trans hx) x rfl).1]))).symm

/-- Podłączenie twierdzenia o całkowitości dla klasy C∞ do pełnej klasy SEED,
w której Higgs musi być jedynie klasy C¹. -/
theorem quantization_of_smooth_degree
    (hz : ∀ g : Space → Space, ContDiff ℝ ∞ g → (∀ x : Space, ‖x‖ = 1 → ‖g x‖ = 1) →
      ∃ k : ℤ, degree (fun θ φ => g (sphere θ φ)) = (k : ℝ))
    {p : SpatialFields} (hp : RegularFields p) (hi : Integrable (spatialMass p)) (hv : Vacuum p) :
    ∃ k : ℤ, FluxSector (k : ℝ) p ∧ (∀ᶠ R : ℝ in atTop, sphereDegree p R = (k : ℝ)) ∧
      |(k : ℝ)| ≤ spatialEnergy p := by
  obtain ⟨g, hg, hu, hs⟩ := fluxSector_smooth_representative hp hi hv
  obtain ⟨k, hk⟩ := hz g hg hu
  rw [hk] at hs
  exact ⟨k, hs, (fluxSector_iff_degree hp hi hv).mp hs, spatial_energy_lower hs⟩

/-- Dla jeża BPS wszystkie założenia fizyczne oraz wynik pochodzą z rzeczywistych pól SEED. -/
theorem monopole_topological_sector :
    Vacuum monopole ∧ (∀ i, Tendsto (spatialGradient monopole i) (cocompact Space) (𝓝 0)) ∧
    (∀ R : ℝ, 0 < R → sphereDegree monopole R = 1) ∧ FluxSector 1 monopole ∧
    spatialEnergy monopole = 1 :=
  ⟨monopole_vacuum, monopole_gradient_decay, fun _ hR => monopole_degree hR,
    monopole_sector_from_degree, minimum_from_degree.1⟩

end SeedCore.V5.B3Flux
