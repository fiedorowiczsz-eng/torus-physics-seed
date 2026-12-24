import SeedCore.L5_BPSConnection
import SeedCore.L5_CurvedJRAndLandauG2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import SeedCore.L5_BPSTail
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import SeedCore.L5_BPSProfiles
import SeedCore.L5_HiggsSelectionAndDerrickScale
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Porównanie z dowolnymi profilami radialnymi o skończonej energii

W module 31B `L5_CurvedJRAndLandauG2` globalna granica Bogomolnego
zakłada zbieżność całek na przedziałach `[1/R,R]`. Tu otrzymujemy ją
z całkowalności na półosi. Świadkiem osiągnięcia minimum przy `λ = 0`
jest regularny profil z dokładnie tą samą masą co pole macierzowe w ℝ³.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection

open MeasureTheory Filter Topology
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics
open SeedCore.L5_CurvedJRAndLandauG2

/-- Funkcjonał radialny z potencjałem Higgsa i rzeczywistymi pochodnymi profili. -/
def profileDensity (lam : ℝ) (w h : ℝ → ℝ) (r : ℝ) : ℝ :=
  flatRadialEnergy r (w r) (deriv w r) (h r) (deriv h r) +
    (lam / 4) * r ^ 2 * (h r ^ 2 - 1) ^ 2

/-- Całkowita energia radialna. Twierdzenia porównawcze wymagają całkowalności. -/
def profileEnergy (lam : ℝ) (w h : ℝ → ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), profileDensity lam w h r

/-- Warunki sektora radialnego. Nie wymagamy regularności w zerze od każdego konkurenta. -/
structure Admissible (lam : ℝ) (w h : ℝ → ℝ) : Prop where
  /-- Nieujemność sprzężenia potencjału. -/
  coupling : 0 ≤ lam
  /-- Regularność profilu cechowania poza zerem. -/
  gauge : ContDiffOn ℝ 1 w (Set.Ioi 0)
  /-- Regularność profilu Higgsa poza zerem. -/
  higgs : ContDiffOn ℝ 1 h (Set.Ioi 0)
  /-- Warunek brzegowy w początku. -/
  origin : Tendsto (fun r => h r * (1 - w r ^ 2)) (𝓝[>] 0) (𝓝 0)
  /-- Warunek brzegowy w nieskończoności. -/
  infinity : Tendsto (fun r => h r * (1 - w r ^ 2)) atTop (𝓝 1)
  /-- Całkowalność funkcjonału względem promienia. -/
  finite : IntegrableOn (profileDensity lam w h) (Set.Ioi 0)

/-- Zwykła całkowalność wystarcza do granicy z symetrycznymi odcięciami 31B. -/
theorem cutoff_limit {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun R : ℝ => ∫ r in (1 / R)..R, f r)
      atTop (𝓝 (∫ r in Set.Ioi (0 : ℝ), f r)) := by
  have ht : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hc : AECover (volume.restrict (Set.Ioi (0 : ℝ))) atTop
      (fun R : ℝ => Set.Ioc (1 / R) R) :=
    (aecover_Ioi_of_Ioi ht).inter (aecover_Iic tendsto_id)
  refine (hc.integral_tendsto_of_countably_generated hf).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hp : 0 < R := by linarith
  have hle : 1 / R ≤ R := by rw [div_le_iff₀ hp]; nlinarith
  have hs : Set.Ioc (1 / R) R ⊆ Set.Ioi (0 : ℝ) :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by positivity))
  rw [intervalIntegral.integral_of_le hle, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hs]

/-- Globalna granica 31B dla rzeczywistej całki z profili dopuszczalnych. -/
theorem profileEnergy_ge_one {lam : ℝ} {w h : ℝ → ℝ} (ha : Admissible lam w h) :
    1 ≤ profileEnergy lam w h := by
  have hz : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝[>] 0) := by
    simpa [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  have hs (a R : ℝ) (hp : 0 < a) : Set.Icc a R ⊆ Set.Ioi 0 :=
    fun _ hx => hp.trans_le hx.1
  exact bogomolny_global_ge_one (w := w) (w' := deriv w) (h := h) (h' := deriv h)
    ha.coupling
    (fun _ hr => ((ha.gauge.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
    (fun _ hr => ((ha.higgs.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
    (fun a R hpos _ => (ha.gauge.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
      (hs a R hpos))
    (fun a R hpos _ => (ha.higgs.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
      (hs a R hpos))
    (ha.origin.comp hz) ha.infinity (cutoff_limit ha.finite)

/-- Zgodność gęstości dopuszczalnego świadka z całką 31B. -/
theorem regular_profile_eq {r : ℝ} (hr : 0 ≤ r) :
    profileDensity 0 regularW bpsH r = radialEnergy r := by
  simp [profileDensity, radialEnergy_deriv hr]

/-- Jawny świadek wszystkich warunków porównania w granicy BPS. -/
theorem regular_admissible : Admissible 0 regularW bpsH := by
  have hg : ContDiff ℝ 1 regularW := contDiff_iff_contDiffAt.mpr fun r => (regularW_analytic r).contDiffAt
  have hh : ContDiff ℝ 1 bpsH := contDiff_iff_contDiffAt.mpr fun r => (bpsH_analytic r).contDiffAt
  refine ⟨le_rfl, hg.contDiffOn, hh.contDiffOn, ?_, ?_, ?_⟩
  · rw [← boundary_regular]
    simpa only [boundary_zero] using
      (boundary_analytic 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · rw [← boundary_regular]
    exact bpsBoundary_tendsto_one_atTop
  · exact radialEnergy_integrable.congr_fun
      (fun r hr => (regular_profile_eq (Set.mem_Ioi.mp hr).le).symm) measurableSet_Ioi

/-- Dokładne wysycenie granicy przez świadka. -/
theorem regular_profile_energy : profileEnergy 0 regularW bpsH = 1 := by
  unfold profileEnergy
  exact (setIntegral_congr_fun measurableSet_Ioi
    (fun r hr => regular_profile_eq (Set.mem_Ioi.mp hr).le)).trans total_energy

/-- Ten sam profil jest rzeczywistym minimum w sektorze radialnym przy `λ = 0`. -/
theorem regular_radial_minimum :
    Admissible 0 regularW bpsH ∧
    ∀ w h : ℝ → ℝ, Admissible 0 w h → profileEnergy 0 regularW bpsH ≤ profileEnergy 0 w h := by
  refine ⟨regular_admissible, fun w h ha => ?_⟩
  rw [regular_profile_energy]
  exact profileEnergy_ge_one ha

/-- Porównanie masy pola macierzowego z energią dowolnego dopuszczalnego profilu.
Przy dodatnim `λ` jest to tylko wspólna dolna granica. -/
theorem fieldMass_le_profileEnergy {lam : ℝ} {w h : ℝ → ℝ} (ha : Admissible lam w h) :
    (∫ x : Space, fieldMass x) ≤ profileEnergy lam w h := by
  rw [fieldMass_total.2]
  exact profileEnergy_ge_one ha

end SeedCore.L5_BPSMinimum3D
end

/-!
## Dokładny deficyt i wszystkie radialne przypadki równości

Dla konkurenta z klasy `Admissible` energia ponad jednostkę to całka z sumy
dwóch kwadratów odchyleń od równań BPS i z potencjału. Ciągłość na otwartej
półosi przenosi zerowanie prawie wszędzie na każdy dodatni promień.
Klasyfikacja rozwiązań radialnych usuwa pozostałą swobodę z wyjątkiem znaku
cechowania. Przy dodatnim sprzężeniu nierówność energetyczna jest ścisła.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection

open MeasureTheory Filter Topology
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Jawna pochodna członu brzegowego `Q = h (1 - w²)`. -/
def profileSlope (w h : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv h r * (1 - w r ^ 2) - 2 * h r * w r * deriv w r

/-- Nieujemna różnica między gęstością energii a pochodną członu brzegowego. -/
def defectDensity (lam : ℝ) (w h : ℝ → ℝ) (r : ℝ) : ℝ :=
  (deriv w r + w r * h r) ^ 2 +
    (1 / 2 : ℝ) * (r * deriv h r - (1 - w r ^ 2) / r) ^ 2 +
    lam / 4 * r ^ 2 * (h r ^ 2 - 1) ^ 2

variable {lam : ℝ} {w h : ℝ → ℝ}

/-- Ciągłość obu gęstości poza zerem wynika z regularności konkurenta. -/
private theorem competitor_continuity (ha : Admissible lam w h) :
    ContinuousOn (profileSlope w h) (Set.Ioi 0) ∧
    ContinuousOn (profileDensity lam w h) (Set.Ioi 0) := by
  have hw := ha.gauge.continuousOn
  have hh := ha.higgs.continuousOn
  have dw := ha.gauge.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have dh := ha.higgs.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hn : ∀ r ∈ Set.Ioi (0 : ℝ), 2 * r ^ 2 ≠ 0 :=
    fun r hr => mul_ne_zero (by norm_num) (pow_ne_zero 2 (Set.mem_Ioi.mp hr).ne')
  refine ⟨(dh.mul (continuousOn_const.sub (hw.pow 2))).sub
    (((continuousOn_const.mul hh).mul hw).mul dw), ?_⟩
  unfold profileDensity flatRadialEnergy
  exact ((((dw.pow 2).add ((continuousOn_const.mul (continuousOn_pow 2)).mul (dh.pow 2))).add
    ((((hw.pow 2).sub continuousOn_const).pow 2).div (continuousOn_const.mul (continuousOn_pow 2)) hn)).add
    ((hw.pow 2).mul (hh.pow 2))).add
    ((continuousOn_const.mul (continuousOn_pow 2)).mul (((hh.pow 2).sub continuousOn_const).pow 2))

/-- Nierówność Bogomolnego zastosowana do obu znaków Higgsa kontroluje wartość
bezwzględną pochodnej. -/
theorem profileSlope_abs_le (hl : 0 ≤ lam) (w h : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    |profileSlope w h r| ≤ profileDensity lam w h r := by
  have hp := (bogomolny_radial_ge_deriv hr.ne' (w r) (deriv w r) (h r) (deriv h r)).1
  have hn := (bogomolny_radial_ge_deriv hr.ne' (w r) (deriv w r) (-(h r)) (-(deriv h r))).1
  have hv : 0 ≤ lam / 4 * r ^ 2 * (h r ^ 2 - 1) ^ 2 := by positivity
  unfold profileSlope profileDensity
  simp only [flatRadialEnergy, neg_sq] at hp hn ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pochodna jest całkowalna dzięki całkowalności gęstości energii. -/
theorem profileSlope_integrable (ha : Admissible lam w h) :
    IntegrableOn (profileSlope w h) (Set.Ioi 0) := by
  refine Integrable.mono' ha.finite
    ((competitor_continuity ha).1.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs]
  exact profileSlope_abs_le ha.coupling w h hr

/-- Wzór Newtona–Leibniza na otwartej półosi z granicami wymaganymi w `Admissible`. -/
theorem profileSlope_total (ha : Admissible lam w h) :
    (∫ r in Set.Ioi (0 : ℝ), profileSlope w h r) = 1 := by
  have hz : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝[>] 0) := by
    simpa [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  have hl := ha.infinity.sub (ha.origin.comp hz)
  rw [sub_zero] at hl
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt (profileBoundary w h) (profileSlope w h r) r := by
    have dw := ((ha.gauge.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    have dh := ((ha.higgs.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    refine (dh.mul ((dw.pow 2).const_sub 1)).congr_deriv ?_
    simp only [profileSlope, Pi.pow_apply]
    ring
  refine tendsto_nhds_unique_of_eventuallyEq (cutoff_limit (profileSlope_integrable ha)) hl ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hp : 0 < R := by linarith
  have hx : 0 < 1 / R := by positivity
  have hle : 1 / R ≤ R := by rw [div_le_iff₀ hp]; nlinarith
  have hc : ContinuousOn (profileBoundary w h) (Set.Icc (1 / R) R) :=
    fun r hr => (hd r (hx.trans_le hr.1)).continuousAt.continuousWithinAt
  have hd' := (competitor_continuity ha).1.mono
    (show Set.Icc (1 / R) R ⊆ Set.Ioi 0 from fun _ hr => hx.trans_le hr.1)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hc
    (fun r hr => hd r (hx.trans hr.1)) (hd'.intervalIntegrable_of_Icc hle)

/-- Dokładna luka ponad energią jednostkową jako rzeczywista całka nieujemnego deficytu. -/
theorem profileEnergy_gap (ha : Admissible lam w h) :
    IntegrableOn (defectDensity lam w h) (Set.Ioi 0) ∧
    (∀ r : ℝ, 0 ≤ defectDensity lam w h r) ∧
    profileEnergy lam w h - 1 = ∫ r in Set.Ioi (0 : ℝ), defectDensity lam w h r := by
  have hs := profileSlope_integrable ha
  have he : Set.EqOn (fun r => profileDensity lam w h r - profileSlope w h r)
      (defectDensity lam w h) (Set.Ioi 0) := by
    intro r hr
    dsimp only
    rw [profileDensity, bogomolny_radial_identity (Set.mem_Ioi.mp hr).ne', profileSlope, defectDensity]
    ring
  refine ⟨(ha.finite.sub hs).congr_fun he measurableSet_Ioi, ?_, ?_⟩
  · intro r
    have hl := ha.coupling
    unfold defectDensity
    positivity
  · rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_sub ha.finite hs,
      profileSlope_total ha]
    rfl

/-- Likwidacja wyjątku miary zero przez ciągłość. -/
theorem profileEnergy_eq_iff_pointwise (ha : Admissible lam w h) :
    profileEnergy lam w h = 1 ↔
      Set.EqOn (profileDensity lam w h) (profileSlope w h) (Set.Ioi 0) := by
  have hle : profileSlope w h ≤ᵐ[volume.restrict (Set.Ioi 0)] profileDensity lam w h := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact (le_abs_self _).trans (profileSlope_abs_le ha.coupling w h hr)
  obtain ⟨hs, hd⟩ := competitor_continuity ha
  constructor
  · intro he
    have he' : (∫ r in Set.Ioi (0 : ℝ), profileSlope w h r) = profileEnergy lam w h :=
      (profileSlope_total ha).trans he.symm
    have heq := (integral_eq_iff_of_ae_le (profileSlope_integrable ha) ha.finite hle).mp he'
    exact Measure.eqOn_open_of_ae_eq heq.symm isOpen_Ioi hd hs
  · intro he
    exact (setIntegral_congr_fun measurableSet_Ioi he).trans (profileSlope_total ha)

/-! ### Wszystkie przypadki równości -/

/-- Równość w całce wymusza oba równania pierwszego rzędu i zerowy potencjał. -/
private theorem saturation_equations (ha : Admissible lam w h) (he : profileEnergy lam w h = 1) :
    RadialBPS w h ∧ ∀ r : ℝ, 0 < r → lam / 4 * r ^ 2 * (h r ^ 2 - 1) ^ 2 = 0 := by
  have hp := (profileEnergy_eq_iff_pointwise ha).mp he
  have hl := ha.coupling
  have hz (r : ℝ) (hr : 0 < r) :
      lam / 4 * r ^ 2 * (h r ^ 2 - 1) ^ 2 = 0 ∧
      deriv w r + w r * h r = 0 ∧ r * deriv h r = (1 - w r ^ 2) / r := by
    have hu := hp (Set.mem_Ioi.mpr hr)
    obtain ⟨hb, hb'⟩ := bogomolny_radial_ge_deriv hr.ne' (w r) (deriv w r) (h r) (deriv h r)
    have hv : 0 ≤ lam / 4 * r ^ 2 * (h r ^ 2 - 1) ^ 2 := by positivity
    unfold profileDensity profileSlope at hu
    exact ⟨by linarith, hb'.mp (by linarith)⟩
  refine ⟨?_, fun r hr => (hz r hr).1⟩
  intro r hr
  obtain ⟨_, hw, hh⟩ := hz r hr
  have dw := ((ha.gauge.differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have dh := ((ha.higgs.differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  refine ⟨dw.congr_deriv (by linarith), dh.congr_deriv ?_⟩
  rw [eq_div_iff (pow_ne_zero 2 hr.ne')]
  rw [eq_div_iff hr.ne'] at hh
  linarith

/-- W klasie dopuszczalnej wysycenie granicy jest równoważne równaniom BPS
przy zerowym sprzężeniu. Dodatniego sprzężenia nie można ukryć w zerowym potencjale. -/
theorem profileEnergy_eq_iff_bps (ha : Admissible lam w h) :
    profileEnergy lam w h = 1 ↔ lam = 0 ∧ RadialBPS w h := by
  constructor
  · intro he
    obtain ⟨hb, hv⟩ := saturation_equations ha he
    have hp := hv 1 zero_lt_one
    rw [radial_higgs_unique hb ha.infinity ha.origin zero_lt_one, one_pow, mul_one] at hp
    have hn : bpsH 1 ^ 2 - 1 ≠ 0 := by
      obtain ⟨hp', hu⟩ := (profiles_bounds zero_lt_one).1
      nlinarith
    have hz := (mul_eq_zero.mp hp).resolve_right (pow_ne_zero 2 hn)
    exact ⟨by linarith, hb⟩
  · rintro ⟨rfl, hb⟩
    refine (profileEnergy_eq_iff_pointwise ha).mpr ?_
    intro r hr
    change 0 < r at hr
    obtain ⟨dw, dh⟩ := hb r hr
    simp only [profileDensity, profileSlope, zero_div, zero_mul, add_zero]
    apply (bogomolny_radial_ge_deriv hr.ne' _ _ _ _).2.mpr
    rw [dw.deriv, dh.deriv]
    constructor
    · ring
    · field_simp [hr.ne']

/-- Dokładna klasyfikacja całej równości w granicy Bogomolnego w sektorze radialnym. -/
theorem profileEnergy_rigidity (ha : Admissible lam w h) :
    profileEnergy lam w h = 1 ↔ lam = 0 ∧
      ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ r : ℝ, 0 < r → h r = bpsH r ∧ w r = s * regularW r := by
  rw [profileEnergy_eq_iff_bps ha]
  refine and_congr_right fun _ => ⟨fun hb => radial_bps_classification hb ha.infinity ha.origin, ?_⟩
  rintro ⟨s, hs, he⟩ r hr
  have hw : w =ᶠ[𝓝 r] fun t => s * regularW t := by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact (he t ht).2
  have hh : h =ᶠ[𝓝 r] bpsH := by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact (he t ht).1
  obtain ⟨dw, dh⟩ := regular_first_order hr.le
  rw [(he r hr).1, (he r hr).2, mul_pow, hs, one_mul]
  refine ⟨((dw.const_mul s).congr_of_eventuallyEq hw).congr_deriv (by ring),
    (dh.congr_of_eventuallyEq hh).congr_deriv ?_⟩
  rw [higgsSlope_eq hr.ne', regularW_eq hr.ne']

/-- Przy dodatnim sprzężeniu nierówność energetyczna jest ścisła dla każdego konkurenta.
Twierdzenie nie orzeka o istnieniu jednostajnego odstępu od `1`. -/
theorem profileEnergy_strict_of_positive (ha : Admissible lam w h) (hl : 0 < lam) :
    1 < profileEnergy lam w h := by
  refine (profileEnergy_ge_one ha).lt_of_ne ?_
  intro he
  exact hl.ne' ((profileEnergy_eq_iff_bps ha).mp he.symm).1

/-- Dodatnie cechowanie w początku wyróżnia jednego minimalizatora na półosi. -/
theorem profileEnergy_unique_positive (ha : Admissible lam w h)
    (he : profileEnergy lam w h = 1) (hw : Tendsto w (𝓝[>] 0) (𝓝 1)) :
    lam = 0 ∧ Set.EqOn w regularW (Set.Ioi 0) ∧ Set.EqOn h bpsH (Set.Ioi 0) := by
  obtain ⟨hl, hb⟩ := (profileEnergy_eq_iff_bps ha).mp he
  exact ⟨hl, radial_bps_unique hb ha.infinity ha.origin hw⟩

/-- Zmiana wspólnego znaku profilu cechowania pozostawia cały funkcjonał bez zmiany. -/
theorem profileDensity_neg (lam : ℝ) (w h : ℝ → ℝ) :
    profileDensity lam (-w) h = profileDensity lam w h := by
  funext r
  simp [profileDensity, flatRadialEnergy, deriv.neg]

/-- Drugie cechowanie rzeczywiście daje drugi przypadek równości w tej samej klasie. -/
theorem negative_radial_witness :
    Admissible 0 (-regularW) bpsH ∧ profileEnergy 0 (-regularW) bpsH = 1 := by
  have ha := regular_admissible
  refine ⟨⟨ha.coupling, ha.gauge.neg, ha.higgs, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [Pi.neg_apply, neg_sq] using ha.origin
  · simpa only [Pi.neg_apply, neg_sq] using ha.infinity
  · rw [profileDensity_neg]
    exact ha.finite
  · rw [profileEnergy, profileDensity_neg]
    exact regular_profile_energy

/-- Wszyscy radialni minimizatorzy przy energii jeden mają tę samą gęstość, również w drugiej orientacji
cechowania. Wartości samych konkurentów w punkcie `r = 0` nie są częścią założeń. -/
theorem profileDensity_eq_of_unit (ha : Admissible lam w h) (he : profileEnergy lam w h = 1) :
    Set.EqOn (profileDensity lam w h) radialEnergy (Set.Ioi 0) := by
  obtain ⟨hl, s, hs, hv⟩ := (profileEnergy_rigidity ha).mp he
  have hb := ((profileEnergy_eq_iff_bps ha).mp he).2
  intro r hr
  change 0 < r at hr
  obtain ⟨dw, dh⟩ := hb r hr
  obtain ⟨hh, hw⟩ := hv r hr
  simp only [profileDensity, hl, zero_div, zero_mul, add_zero, radialEnergy,
    flatRadialEnergy, dw.deriv, dh.deriv, hw, hh, regularW_eq hr.ne', neg_sq, mul_pow, hs, one_mul]

/-- Lewe końce przedziałów mogą obejmować początek mimo braku założenia ciągłości
konkurenta w zerze, bo pojedynczy punkt nie zmienia całki. -/
theorem minimizer_core_energy (ha : Admissible lam w h) (he : profileEnergy lam w h = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, profileDensity lam w h r) = bpsBoundary R := by
  rw [← core_energy hR, intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
  exact setIntegral_congr_fun measurableSet_Ioc
    ((profileDensity_eq_of_unit ha he).mono Set.Ioc_subset_Ioi_self)

end SeedCore.L5_BPSMinimum3D
end

/-!
## Współrzędne sferyczne również dla pól bez symetrii radialnej

Miara kątowa jest tą samą miarą `volume.toSphere`, która występuje
w strumieniu jeża. Współczynnik `r²` wynika z twierdzenia Mathlib o obrazie
miary Haara przez rozkład na kierunek oraz promień.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection

open MeasureTheory Filter Topology

/-- Miara kąta bryłowego o masie `4π`. -/
abbrev solidAngle : Measure UnitSphere := (volume : Measure Space).toSphere

/-- Całka skalarna po sferze promienia `r`, z jakobianem. -/
def sphericalLayer (f : Space → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * ∫ n : UnitSphere, f (r • (n : Space)) ∂solidAngle

/-- Zwykła dywergencja rzeczywistego prądu w bazie kartezjańskiej. -/
def cartesianDiv (J : Fin 3 → Space → ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, axisDeriv i (J i) x

/-- Strumień przez sferę, z normalną zewnętrzną i rzeczywistym polem powierzchni. -/
def sphereCurrent (J : Fin 3 → Space → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * ∫ n : UnitSphere,
    (∑ i : Fin 3, (n : Space) i * J i (r • (n : Space))) ∂solidAngle

/-- Ciągłość całki kątowej z funkcji dwóch zmiennych. -/
private theorem angle_continuous {f : ℝ → UnitSphere → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun r => ∫ n : UnitSphere, f r n ∂solidAngle) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := solidAngle) hf isCompact_univ)

/-- Ciągłość całki po warstwach dla ciągłego integrandu. -/
theorem sphericalLayer_continuous {f : Space → ℝ} (hf : Continuous f) :
    Continuous (sphericalLayer f) := by
  unfold sphericalLayer
  refine (continuous_id.pow 2).mul (angle_continuous ?_)
  unfold Function.uncurry
  fun_prop

/-- Ciągłość strumienia rzeczywistego prądu. -/
theorem sphereCurrent_continuous {J : Fin 3 → Space → ℝ} (hJ : ∀ i, Continuous (J i)) :
    Continuous (sphereCurrent J) := by
  unfold sphereCurrent
  refine (continuous_id.pow 2).mul (angle_continuous ?_)
  unfold Function.uncurry
  fun_prop

/-- Dywergencja prądu klasy C¹ jest ciągła. -/
theorem cartesianDiv_continuous {J : Fin 3 → Space → ℝ} (hJ : ∀ i, ContDiff ℝ 1 (J i)) :
    Continuous (cartesianDiv J) := by
  unfold cartesianDiv
  exact continuous_finsetSum _ (fun i _ =>
    ((hJ i).continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- Całkowalność na dowolnej kuli dla funkcji ciągłych. -/
theorem continuous_ball_integrable {f : Space → ℝ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (Metric.ball 0 R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) R)).mono_set
    Metric.ball_subset_closedBall

/-- Rzeczywista całka na całej przestrzeni w zmiennych sferycznych. -/
theorem polar_integral {f : Space → ℝ} (hf : Integrable f) :
    (∫ x : Space, f x) = ∫ r in Set.Ioi (0 : ℝ), sphericalLayer f r := by
  let e := homeomorphUnitSphereProd Space
  let g : UnitSphere × Set.Ioi (0 : ℝ) → ℝ := fun y => f (e.symm y)
  have hd : Module.finrank ℝ Space - 1 = 2 := by simp [Space]
  have hm := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  rw [hd] at hm
  have hc : g ∘ e = f ∘ (Subtype.val : ({0}ᶜ : Set Space) → Space) := by
    funext x
    simp [g]
  have hg : Integrable g (solidAngle.prod (Measure.volumeIoiPow 2)) := by
    rw [← hm.integrable_comp_emb (Homeomorph.measurableEmbedding _), hc,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hf.integrableOn
  calc
    (∫ x : Space, f x) =
        ∫ x : ({0}ᶜ : Set Space), f (x : Space) ∂(volume.comap Subtype.val) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ y, g y ∂solidAngle.prod (Measure.volumeIoiPow 2) := by
          simpa only [g, e, Homeomorph.symm_apply_apply] using
            hm.integral_comp (Homeomorph.measurableEmbedding _) g
    _ = ∫ r : Set.Ioi (0 : ℝ), (∫ n : UnitSphere, f ((r : ℝ) • (n : Space)) ∂solidAngle)
          ∂Measure.volumeIoiPow 2 := by
          rw [integral_prod_symm g hg]
          rfl
    _ = _ := by
          simp only [Measure.volumeIoiPow, ENNReal.ofReal]
          rw [integral_withDensity_eq_integral_smul,
            integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
              Real.toNNReal (r ^ 2) • ∫ n : UnitSphere, f (r • (n : Space)) ∂solidAngle)]
          · refine setIntegral_congr_fun measurableSet_Ioi ?_
            intro r _
            dsimp only
            rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul, sphericalLayer]
          · exact (measurable_subtypeVal.pow_const _).real_toNNReal

/-- Całka po kuli dla dowolnej funkcji całkowalnej na tej kuli. -/
theorem polar_ball {f : Space → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf : IntegrableOn f (Metric.ball 0 R)) :
    (∫ x in Metric.ball (0 : Space) R, f x) = ∫ r in (0 : ℝ)..R, sphericalLayer f r := by
  have hi := (integrable_indicator_iff measurableSet_ball).mpr hf
  rw [← integral_indicator measurableSet_ball, polar_integral hi, intervalIntegral.integral_of_le hR,
    integral_Ioc_eq_integral_Ioo, ← Set.Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro r hr
  have hn (n : UnitSphere) : ‖r • (n : Space)‖ = r := by
    have hu : ‖(n : Space)‖ = 1 := by simp
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (Set.mem_Ioi.mp hr)]
  by_cases h : r < R
  · have hb (n : UnitSphere) : r • (n : Space) ∈ Metric.ball (0 : Space) R := by
      simpa [Metric.mem_ball, hn] using h
    simp [sphericalLayer, hb, h]
  · have hb (n : UnitSphere) : r • (n : Space) ∉ Metric.ball (0 : Space) R := by
      simpa [Metric.mem_ball, hn] using h
    simp [sphericalLayer, hb, h]

end SeedCore.L5_BPSMinimum3D
end

/-!
## Twierdzenie Gaussa dla kul w ℝ³

Całkowanie przez części z funkcją `max(R² - ‖x‖², 0)²` daje tożsamość
z wagą na kuli. Po przejściu do współrzędnych sferycznych różniczkujemy
dwukrotnie względem promienia. W efekcie otrzymujemy dokładny strumień
dowolnego prądu klasy C¹ przez każdą sferę. Nie wymagamy zaniku w nieskończoności.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-! ### Usuwanie wag przez różniczkowanie po promieniu -/

/-- Jedna potęga odległości kwadratów promieni w całce. -/
private def weightOne (f : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, (R ^ 2 - r ^ 2) * f r

/-- Dwie potęgi, pozwalające gładko uciąć całkę na kuli. -/
private def weightTwo (f : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, (R ^ 2 - r ^ 2) ^ 2 * f r

/-- Fundamentalne twierdzenie rachunku całkowego dla funkcji ciągłej. -/
private theorem radial_primitive {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, f r) (f R) R :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Wyprowadzenie parametru z całki o pojedynczej wadze. -/
private theorem weightOne_eq {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    weightOne f R =
      R ^ 2 * (∫ r in (0 : ℝ)..R, f r) - ∫ r in (0 : ℝ)..R, r ^ 2 * f r := by
  have hc : Continuous (fun r : ℝ => r ^ 2 * f r) := by fun_prop
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hf.intervalIntegrable _ _).const_mul _) (hc.intervalIntegrable _ _)]
  unfold weightOne
  refine intervalIntegral.integral_congr ?_
  intro r _
  exact sub_mul _ _ _

/-- Pochodna całki z pojedynczą wagą. -/
private theorem weightOne_deriv {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    HasDerivAt (weightOne f) (2 * R * ∫ r in (0 : ℝ)..R, f r) R := by
  have hc : Continuous (fun r : ℝ => r ^ 2 * f r) := by fun_prop
  rw [funext (weightOne_eq hf)]
  refine ((((hasDerivAt_id' R).pow 2).mul (radial_primitive hf R)).sub
    (radial_primitive hc R)).congr_deriv ?_
  norm_num

/-- Druga potęga redukuje się do różnicy dwóch całek pierwszego typu. -/
private theorem weightTwo_eq {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    weightTwo f R = R ^ 2 * weightOne f R - weightOne (fun r => r ^ 2 * f r) R := by
  have hc : Continuous (fun r : ℝ => (R ^ 2 - r ^ 2) * f r) := by fun_prop
  have hd : Continuous (fun r : ℝ => (R ^ 2 - r ^ 2) * (r ^ 2 * f r)) := by fun_prop
  unfold weightOne weightTwo
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hc.intervalIntegrable _ _).const_mul _) (hd.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr ?_
  intro r _
  dsimp only
  ring

/-- Pochodna całki z podwójną wagą. -/
private theorem weightTwo_deriv {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    HasDerivAt (weightTwo f) (4 * R * weightOne f R) R := by
  have hc : Continuous (fun r : ℝ => r ^ 2 * f r) := by fun_prop
  rw [funext (weightTwo_eq hf)]
  refine ((((hasDerivAt_id' R).pow 2).mul (weightOne_deriv hf R)).sub
    (weightOne_deriv hc R)).congr_deriv ?_
  rw [weightOne_eq hf]
  norm_num
  ring

/-- Dwie pochodne wystarczają do odzyskania dokładnej granicy z tożsamości ważonej. -/
private theorem remove_radial_weights {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ R : ℝ, 0 < R → weightTwo f R = weightOne (fun r => 4 * r * g r) R)
    {R : ℝ} (hR : 0 < R) : (∫ r in (0 : ℝ)..R, f r) = g R := by
  have hc : Continuous (fun r : ℝ => 4 * r * g r) := by fun_prop
  have hd (t : ℝ) (ht : 0 < t) :
      2 * weightOne f t = ∫ r in (0 : ℝ)..t, 4 * r * g r := by
    have hu := (weightTwo_deriv hf t).unique
      ((weightOne_deriv hc t).congr_of_eventuallyEq
        (show weightTwo f =ᶠ[𝓝 t] weightOne (fun r => 4 * r * g r) from
          (lt_mem_nhds ht).mono fun u hu => he u hu))
    apply (mul_left_cancel₀ (show 2 * t ≠ 0 by positivity))
    linarith
  have hv := ((weightOne_deriv hf R).const_mul 2).unique
    ((radial_primitive hc R).congr_of_eventuallyEq
      (show (fun t => 2 * weightOne f t) =ᶠ[𝓝 R] (fun t => ∫ r in (0 : ℝ)..t, 4 * r * g r) from
        (lt_mem_nhds hR).mono fun t ht => hd t ht))
  apply (mul_left_cancel₀ (show 4 * R ≠ 0 by positivity))
  linarith

/-! ### Obcięcie klasy C¹ i całkowanie przez części w ℝ³ -/

/-- Kwadrat części dodatniej jest różniczkowalny także w punkcie sklejenia. -/
private theorem positive_square_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => max u 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | h | ht
  · rw [max_eq_right ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with r hr
    simp [max_eq_right hr.le]
  · subst t
    rw [hasDerivAt_iff_tendsto_slope, max_self, mul_zero]
    have hc : Continuous (fun u : ℝ => max u 0) := by fun_prop
    have hl : Tendsto (fun u : ℝ => max u 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [max_self] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine hl.congr fun r => ?_
    rw [slope_def_field]
    by_cases hr : 0 < r
    · simp [max_eq_left hr.le, sq, hr.ne']
    · simp [max_eq_right (not_lt.mp hr)]
  · rw [max_eq_left ht.le]
    have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      refine ((hasDerivAt_id' t).pow 2).congr_deriv ?_
      norm_num
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with r hr
    rw [max_eq_left hr.le]

/-- Gładkie na brzegu obcięcie całki przestrzennej. -/
private def ballWeight (R : ℝ) (x : Space) : ℝ := max (R ^ 2 - ‖x‖ ^ 2) 0 ^ 2

/-- Pochodna obcięcia po osi kartezjańskiej. -/
private theorem ballWeight_deriv (R : ℝ) (i : Fin 3) (x : Space) :
    axisDeriv i (ballWeight R) x = -4 * max (R ^ 2 - ‖x‖ ^ 2) 0 * x i := by
  have hd := (positive_square_deriv (R ^ 2 - ‖x‖ ^ 2)).comp_hasFDerivAt x
    (f := fun y : Space => R ^ 2 - ‖y‖ ^ 2)
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (R ^ 2))
  unfold axisDeriv
  change fderiv ℝ ((fun u : ℝ => max u 0 ^ 2) ∘ fun y : Space => R ^ 2 - ‖y‖ ^ 2) x (axis i) = _
  rw [hd.fderiv]
  simp [axis, EuclideanSpace.inner_single_right, two_smul]
  ring

/-- Waga jest różniczkowalna w całej przestrzeni. -/
private theorem ballWeight_diff (R : ℝ) : Differentiable ℝ (ballWeight R) := by
  intro x
  exact ((positive_square_deriv (R ^ 2 - ‖x‖ ^ 2)).comp_hasFDerivAt x
    (f := fun y : Space => R ^ 2 - ‖y‖ ^ 2)
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (R ^ 2))).differentiableAt

/-- Waga znika na sferze i poza kulą. -/
private theorem ballWeight_zero {R : ℝ} (hR : 0 ≤ R) {x : Space}
    (hx : x ∉ Metric.ball (0 : Space) R) : max (R ^ 2 - ‖x‖ ^ 2) 0 = 0 := by
  simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx
  exact max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hR hx 2))

/-- Nośnik obcięcia jest zwarty. -/
private theorem ballWeight_compact {R : ℝ} (hR : 0 ≤ R) : HasCompactSupport (ballWeight R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) R) ?_
  intro x hx
  by_contra hn
  have hu : x ∉ Metric.ball (0 : Space) R := fun hh => hn (Metric.ball_subset_closedBall hh)
  exact hx (by simp [ballWeight, ballWeight_zero hR hu])

/-- Składnik po przeniesieniu pochodnej na wagę radialną. -/
private def weightedNormal (J : Fin 3 → Space → ℝ) (R : ℝ) (x : Space) : ℝ :=
  4 * max (R ^ 2 - ‖x‖ ^ 2) 0 * ∑ i : Fin 3, x i * J i x

/-- Tożsamość z wagą na kuli wynikająca z całkowania przez części po każdej osi. -/
private theorem ball_weight_identity {J : Fin 3 → Space → ℝ} (hJ : ∀ i, ContDiff ℝ 1 (J i))
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, ballWeight R x * cartesianDiv J x) =
    ∫ x in Metric.ball (0 : Space) R, weightedNormal J R x := by
  have hc := ballWeight_compact hR
  have hw := (ballWeight_diff R).continuous
  have hd (i : Fin 3) : Continuous (axisDeriv i (ballWeight R)) := by
    rw [funext (ballWeight_deriv R i)]
    fun_prop
  have hj (i : Fin 3) : Continuous (axisDeriv i (J i)) :=
    ((hJ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ (i : Fin 3) : Integrable (fun x => ballWeight R x * axisDeriv i (J i) x) :=
    (hw.mul (hj i)).integrable_of_hasCompactSupport hc.mul_right
  have h₂ (i : Fin 3) : Integrable (fun x => axisDeriv i (ballWeight R) x * J i x) :=
    ((hd i).mul (hJ i).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (axis i)).mul_right
  have h₃ (i : Fin 3) : Integrable (fun x => ballWeight R x * J i x) :=
    (hw.mul (hJ i).continuous).integrable_of_hasCompactSupport hc.mul_right
  have he (i : Fin 3) :
      (∫ x : Space, ballWeight R x * axisDeriv i (J i) x) =
      -(∫ x : Space, axisDeriv i (ballWeight R) x * J i x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := ballWeight R) (g := J i) (v := axis i) (h₂ i) (h₁ i) (h₃ i)
      (fun x _ => ballWeight_diff R x) (fun x _ => (hJ i).differentiable one_ne_zero x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [ballWeight, ballWeight_zero hR hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [weightedNormal, ballWeight_zero hR hx])]
  have hsum : (fun x => ballWeight R x * cartesianDiv J x) =
      fun x => ∑ i : Fin 3, ballWeight R x * axisDeriv i (J i) x := by
    funext x
    rw [cartesianDiv, Finset.mul_sum]
  rw [hsum, integral_finsetSum _ (fun i _ => h₁ i)]
  simp only [he]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => h₂ i), ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [weightedNormal, ballWeight_deriv, Fin.sum_univ_three]
  ring

/-! ### Zdjęcie wagi na kolejnych sferach -/

/-- Dodatnia część jest zwykłą różnicą wewnątrz kuli. -/
private theorem sphere_weight {R r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ R) (n : UnitSphere) :
    max (R ^ 2 - ‖r • (n : Space)‖ ^ 2) 0 = R ^ 2 - r ^ 2 := by
  have hn : ‖(n : Space)‖ = 1 := by simp
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  exact max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hr hr' _))

/-- Przeniesienie dwuwymiarowej całki kąta bryłowego przez mnożnik radialny. -/
private theorem layer_weighted_div (J : Fin 3 → Space → ℝ) {R r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ R) :
    sphericalLayer (fun x => ballWeight R x * cartesianDiv J x) r =
      (R ^ 2 - r ^ 2) ^ 2 * sphericalLayer (cartesianDiv J) r := by
  simp only [sphericalLayer, ballWeight, sphere_weight hr hr', integral_const_mul]
  ring

/-- W kierunku jednostkowym czynnik radialny pozostawia dokładną normalną do sfery. -/
private theorem layer_weighted_normal (J : Fin 3 → Space → ℝ) {R r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ R) :
    sphericalLayer (weightedNormal J R) r = (R ^ 2 - r ^ 2) * (4 * r * sphereCurrent J r) := by
  have he (n : UnitSphere) :
      weightedNormal J R (r • (n : Space)) =
        (4 * (R ^ 2 - r ^ 2) * r) * (∑ i : Fin 3, (n : Space) i * J i (r • (n : Space))) := by
    rw [weightedNormal, sphere_weight hr hr', mul_assoc (4 * _), Finset.mul_sum]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  simp only [sphericalLayer, he, integral_const_mul, sphereCurrent]
  ring

/-- Równość ważona w zmiennych sferycznych. -/
private theorem sphere_weight_identity {J : Fin 3 → Space → ℝ}
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) {R : ℝ} (hR : 0 < R) :
    weightTwo (sphericalLayer (cartesianDiv J)) R =
    weightOne (fun r => 4 * r * sphereCurrent J r) R := by
  have h₁ : Continuous (fun x => ballWeight R x * cartesianDiv J x) :=
    (ballWeight_diff R).continuous.mul (cartesianDiv_continuous hJ)
  have h₂ : Continuous (weightedNormal J R) := by
    have hc (i : Fin 3) := (hJ i).continuous
    unfold weightedNormal
    fun_prop
  have he := ball_weight_identity hJ hR.le
  rw [polar_ball hR.le (continuous_ball_integrable h₁ R),
    polar_ball hR.le (continuous_ball_integrable h₂ R)] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le hR.le]
    exact fun _ hr => (layer_weighted_div J hr.1 hr.2).symm
  · refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le hR.le]
    exact fun _ hr => layer_weighted_normal J hr.1 hr.2

/-- Twierdzenie Gaussa na każdej kuli euklidesowej w trzech wymiarach.
Dowód dotyczy dowolnego prądu klasy C¹ i nie wymaga symetrii sferycznej. -/
theorem gauss_ball {J : Fin 3 → Space → ℝ} (hJ : ∀ i, ContDiff ℝ 1 (J i))
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, cartesianDiv J x) = sphereCurrent J R := by
  rcases hR.eq_or_lt with h | hp
  · subst R
    simp [sphereCurrent]
  · have hc := cartesianDiv_continuous hJ
    rw [polar_ball hp.le (continuous_ball_integrable hc R)]
    exact remove_radial_weights (sphericalLayer_continuous hc)
      (sphereCurrent_continuous (fun i => (hJ i).continuous))
      (fun _ ht => sphere_weight_identity hJ ht) hp

end SeedCore.L5_BPSMinimum3D
end

/-!
## Pełne porównanie energetyczne w ℝ³ przy zadanym strumieniu

Przy zerowym sprzężeniu potencjału rozpatrujemy dowolne pola w bazie
Pauliego, z koneksją klasy C², Higgsem klasy C¹ i skończoną energią.
Granica strumienia istnieje w tej klasie. Każda konfiguracja o strumieniu
jednostkowym ma energię co najmniej jeden, z równością dokładnie dla równań
Bogomolnego w każdym punkcie. Monopol jeża jest jawnym minimizatorem.
Warunek strumienia nie jest twierdzeniem o kwantowaniu stopnia topologicznego.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection

open MeasureTheory Filter Topology Real

/-- Znormalizowany strumień `Re Tr(Φ Bᵣ)/2` przez sferę o promieniu `R`. -/
def spatialFlux (p : SpatialFields) (R : ℝ) : ℝ :=
  sphereCurrent (spatialCurrent p) R / (4 * π)

/-- Rzeczywista energia w trzech wymiarach. Wszystkie porównania wymagają całkowalności. -/
def spatialEnergy (p : SpatialFields) : ℝ := ∫ x : Space, spatialMass p x

/-- Klasa pól o zadanej granicy strumienia. Nie narzucamy symetrii sferycznej ani
równania pierwszego rzędu. -/
structure FluxSector (q : ℝ) (p : SpatialFields) : Prop where
  /-- Klasyczna regularność potrzebna do różniczkowania krzywizny. -/
  regular : RegularFields p
  /-- Całkowalność gęstości energii względem miary Lebesgue’a w ℝ³. -/
  finite : Integrable (spatialMass p)
  /-- Granica rzeczywistej całki po sferze. -/
  flux : Tendsto (spatialFlux p) atTop (𝓝 q)

variable {p : SpatialFields} {q : ℝ}

/-- Oszacowanie potrzebne do całkowania deficytu na całej przestrzeni. -/
theorem spatialDefect_le (p : SpatialFields) (x : Space) :
    spatialDefect p x ≤ 2 * spatialMass p x := by
  have he (a b : Space) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [← parallelogram_law_with_norm ℝ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [spatialDefect, spatialMass, ← mul_div_assoc, mul_left_comm (2 : ℝ) (1 / 2)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => he _ _

/-- Skończoność energii wystarcza do całkowalności obu składników rozkładu. -/
theorem spatialDefect_integrable (hp : RegularFields p) (hi : Integrable (spatialMass p)) :
    Integrable (spatialDefect p) := by
  refine (hi.const_mul 2).mono' (spatialDefect_continuous hp).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (spatialDefect_nonneg p x)]
  exact spatialDefect_le p x

/-- Dokładne dopełnienie do kwadratu na dowolnej kuli. Człon brzegowy jest
całką przez sferę wyznaczoną przez rzeczywisty prąd pól. -/
theorem spatial_ball_identity (hp : RegularFields p) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, spatialMass p x) = spatialFlux p R +
      ∫ x in Metric.ball (0 : Space) R, spatialDefect p x := by
  have hc := spatialCurrent_contDiff hp
  have hi := continuous_ball_integrable (cartesianDiv_continuous hc) R
  have hd := continuous_ball_integrable (spatialDefect_continuous hp) R
  have he : spatialMass p =
      fun x => cartesianDiv (spatialCurrent p) x / (4 * π) + spatialDefect p x :=
    funext (spatial_bogomolny_identity hp)
  rw [he, integral_add (Integrable.div_const hi _) hd, integral_div, gauss_ball hc hR, spatialFlux]

/-- Brak konieczności niezależnego postulowania istnienia granicy strumienia. -/
theorem spatialFlux_tendsto (hp : RegularFields p) (hi : Integrable (spatialMass p)) :
    Tendsto (spatialFlux p) atTop (𝓝 (spatialEnergy p - ∫ x : Space, spatialDefect p x)) := by
  have hcov : AECover volume atTop (fun R : ℝ => Metric.ball (0 : Space) R) :=
    aecover_ball tendsto_id
  have hs := (hcov.integral_tendsto_of_countably_generated hi).sub
    (hcov.integral_tendsto_of_countably_generated (spatialDefect_integrable hp hi))
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [spatial_ball_identity hp hR, add_sub_cancel_right]

/-- Globalna tożsamość dla dowolnej wartości granicznej strumienia. -/
theorem spatial_energy_gap (hs : FluxSector q p) :
    spatialEnergy p - q = ∫ x : Space, spatialDefect p x := by
  have he := tendsto_nhds_unique hs.flux (spatialFlux_tendsto hs.regular hs.finite)
  linarith

/-- Bezwzględna wartość strumienia ogranicza energię od dołu. -/
theorem spatial_energy_lower (hs : FluxSector q p) :
    |q| ≤ spatialEnergy p := by
  have hi := spatialDefect_integrable hs.regular hs.finite
  have hu := integral_mono hi (hs.finite.const_mul 2) (fun x => spatialDefect_le p x)
  rw [integral_const_mul, ← spatial_energy_gap hs] at hu
  have hl : 0 ≤ ∫ x : Space, spatialDefect p x := integral_nonneg (spatialDefect_nonneg p)
  rw [← spatial_energy_gap hs] at hl
  change spatialEnergy p - q ≤ 2 * spatialEnergy p at hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Warunek równości bez wyjątku miary zero, z dodatnią orientacją równań BPS. -/
theorem spatial_energy_eq_iff (hs : FluxSector q p) :
    spatialEnergy p = q ↔ ∀ i : Fin 3, ∀ x : Space, spatialMagnetic p i x = spatialGradient p i x := by
  have hi := spatialDefect_integrable hs.regular hs.finite
  rw [← sub_eq_zero, spatial_energy_gap hs, integral_eq_zero_iff_of_nonneg
    (spatialDefect_nonneg p) hi]
  constructor
  · intro he i x
    have hz : spatialDefect p = 0 := Measure.eq_of_ae_eq he
      (spatialDefect_continuous hs.regular) continuous_zero
    exact (spatialDefect_eq_zero_iff p x).mp (congrFun hz x) i
  · intro hb
    exact Filter.Eventually.of_forall fun x =>
      (spatialDefect_eq_zero_iff p x).mpr (fun i => hb i x)

/-! ### Monopol jako jawny świadek sektora jednostkowego -/

/-- Zgodność całki sferycznej dla konkurentów z macierzowym strumieniem jeża. -/
theorem monopole_spatialFlux {R : ℝ} (hR : 0 ≤ R) :
    spatialFlux monopole R = surfaceFlux R := by
  have he := spatial_ball_identity monopole_regular hR
  rw [monopole_spatialDefect, monopole_spatialMass, mass_equals_flux hR] at he
  simpa using he.symm

/-- Niepustość klasy skończonej energii i jednostkowego strumienia. -/
theorem monopole_flux_sector : FluxSector 1 monopole := by
  refine ⟨monopole_regular, ?_, ?_⟩
  · rw [monopole_spatialMass]
    exact fieldMass_total.1
  · refine surfaceFlux_limit.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (monopole_spatialFlux hR).symm

/-- Jednostkowa energia tego samego pola, którego równania sprawdzono w bazie macierzowej. -/
theorem monopole_spatialEnergy : spatialEnergy monopole = 1 := by
  rw [spatialEnergy, monopole_spatialMass, fieldMass_total.2]

/-- Minimum globalne w sektorze strumienia jeden bez założenia symetrii radialnej. -/
theorem monopole_minimum_3D :
    FluxSector 1 monopole ∧ spatialEnergy monopole = 1 ∧
      ∀ p : SpatialFields, FluxSector 1 p → spatialEnergy monopole ≤ spatialEnergy p := by
  refine ⟨monopole_flux_sector, monopole_spatialEnergy, fun p hp => ?_⟩
  rw [monopole_spatialEnergy, ← abs_one (α := ℝ)]
  exact spatial_energy_lower hp

/-- Każdy konkurent, który w choć jednym punkcie narusza równanie BPS,
ma ściśle większą energię. Nie orzekamy jednoznaczności w całym sektorze. -/
theorem spatial_energy_strict (hs : FluxSector 1 p) {i : Fin 3} {x : Space}
    (hne : spatialMagnetic p i x ≠ spatialGradient p i x) :
    spatialEnergy monopole < spatialEnergy p := by
  refine (monopole_minimum_3D.2.2 p hs).lt_of_ne ?_
  intro he
  rw [monopole_spatialEnergy] at he
  exact hne ((spatial_energy_eq_iff hs).mp he.symm i x)

end SeedCore.L5_BPSMinimum3D
end

/-!
## Rzeczywista rodzina dylatacji i minimum Derricka

Dylatujemy jednocześnie oba profile przez `r ↦ r/a`, z `a > 0`, przy
zerowym potencjale Higgsa. Współczynniki `E₂` i `E₄` wyznaczamy z całek
dwóch rzeczywistych części energii. Wniosek o minimum dotyczy tej rodziny.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection

open Filter Topology MeasureTheory
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics
open SeedCore.L5_HiggsSelectionAndDerrickScale

/-! ### Ekwipartycja energii BPS -/

/-- Część energii pochodząca od kowariantnego gradientu Higgsa. -/
def scalarPart (r : ℝ) : ℝ :=
  (1 / 2) * r ^ 2 * deriv bpsH r ^ 2 + regularW r ^ 2 * bpsH r ^ 2

/-- Część magnetyczna energii. -/
def magneticPart (r : ℝ) : ℝ :=
  deriv regularW r ^ 2 + (regularW r ^ 2 - 1) ^ 2 / (2 * r ^ 2)

/-- Rozkład gęstości z 31B z użyciem rzeczywistych pochodnych. -/
theorem radialEnergy_split {r : ℝ} (hr : 0 ≤ r) :
    radialEnergy r = scalarPart r + magneticPart r := by
  rw [radialEnergy_deriv hr]
  unfold flatRadialEnergy scalarPart magneticPart
  ring

/-- Równania BPS dają ekwipartycję w każdym punkcie, łącznie z zerem. -/
theorem energy_equipartition {r : ℝ} (hr : 0 ≤ r) :
    scalarPart r = radialEnergy r / 2 ∧ magneticPart r = radialEnergy r / 2 := by
  have he : scalarPart r = magneticPart r := by
    unfold scalarPart magneticPart
    rcases hr.eq_or_lt with he | hp
    · subst r
      simp [regularW_zero, bpsH_zero, regularW_deriv_zero.deriv]
    · rw [(regular_first_order hp.le).1.deriv, (regular_first_order hp.le).2.deriv,
        higgsSlope_eq hp.ne', regularW_eq hp.ne']
      field_simp [hp.ne']
      ring
  rw [radialEnergy_split hr, he]
  constructor <;> ring

/-- Dokładny udział obu sektorów w całkowitej energii. -/
theorem integrated_equipartition :
    (∫ r in Set.Ioi (0 : ℝ), scalarPart r) = 1 / 2 ∧
    (∫ r in Set.Ioi (0 : ℝ), magneticPart r) = 1 / 2 := by
  have ht : (∫ r in Set.Ioi (0 : ℝ), radialEnergy r / 2) = 1 / 2 := by
    rw [integral_div, total_energy]
  constructor
  · exact (setIntegral_congr_fun measurableSet_Ioi
      (fun r hr => (energy_equipartition (Set.mem_Ioi.mp hr).le).1)).trans ht
  · exact (setIntegral_congr_fun measurableSet_Ioi
      (fun r hr => (energy_equipartition (Set.mem_Ioi.mp hr).le).2)).trans ht

/-! ### Dylatacja fizycznych profili -/

/-- Wspólna dylatacja profilu `f`. -/
def dilate (a : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ := f (r / a)

/-- Gęstość po zmianie skali z faktycznymi pochodnymi po `r`. -/
def dilatedEnergy (a r : ℝ) : ℝ :=
  flatRadialEnergy r (dilate a regularW r) (deriv (dilate a regularW) r)
    (dilate a bpsH r) (deriv (dilate a bpsH) r)

/-- Reguła łańcuchowa dla dylatacji. -/
theorem dilate_deriv (a r : ℝ) {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (r / a)) :
    deriv (dilate a f) r = deriv f (r / a) * (1 / a) := by
  have hd : HasDerivAt (fun x : ℝ => x / a) (1 / a) r := (hasDerivAt_id' r).div_const a
  exact (hf.hasDerivAt.comp r (h := fun x => x / a) hd).deriv

/-- Względne czynniki skali obu części wynikają bezpośrednio z funkcjonału 31B. -/
theorem dilation_split {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    dilatedEnergy a r = scalarPart (r / a) + (1 / a ^ 2) * magneticPart (r / a) := by
  rw [dilatedEnergy, dilate_deriv a r (regularW_analytic _).differentiableAt,
      dilate_deriv a r (bpsH_analytic _).differentiableAt]
  unfold flatRadialEnergy dilate scalarPart magneticPart
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [regularW_zero, bpsH_zero, regularW_deriv_zero.deriv]
  · field_simp [ha.ne', hp.ne']
    ring

/-- Dokładna zależność integrandu po zmianie skali. -/
theorem dilatedEnergy_factor {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    dilatedEnergy a r = ((1 + 1 / a ^ 2) / 2) * radialEnergy (r / a) := by
  obtain ⟨hs, hm⟩ := energy_equipartition (div_nonneg hr ha.le)
  rw [dilation_split ha hr, hs, hm]
  ring

/-- Każda dodatnia dylatacja ma całkowalną energię. -/
theorem dilatedEnergy_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (dilatedEnergy a) (Set.Ioi 0) := by
  have h : IntegrableOn (fun r => radialEnergy (r / a)) (Set.Ioi (0 : ℝ)) := by
    simp only [div_eq_mul_inv]
    rw [integrableOn_Ioi_comp_mul_right_iff radialEnergy 0 (inv_pos.mpr ha), zero_mul]
    exact radialEnergy_integrable
  have hi : IntegrableOn (fun r => ((1 + 1 / a ^ 2) / 2) * radialEnergy (r / a)) (Set.Ioi 0) :=
    Integrable.const_mul h _
  exact hi.congr_fun (fun _ hr => (dilatedEnergy_factor ha (Set.mem_Ioi.mp hr).le).symm)
    measurableSet_Ioi

/-- Energia całkowita konkretnej rodziny rozwiązań próbnych. -/
def scaleEnergy (a : ℝ) : ℝ := ∫ r in Set.Ioi (0 : ℝ), dilatedEnergy a r

/-- Ścisłe utożsamienie rzeczywistej całki z funkcją skali Derricka. -/
theorem scaleEnergy_eq {a : ℝ} (ha : 0 < a) :
    scaleEnergy a = Derrick.E (1 / 2) (1 / 2) 0 a := by
  have h : (∫ r in Set.Ioi (0 : ℝ), radialEnergy (r / a)) = a := by
    simp only [div_eq_mul_inv]
    rw [integral_comp_mul_right_Ioi radialEnergy 0 (inv_pos.mpr ha), zero_mul,
      total_energy, inv_inv, smul_eq_mul, mul_one]
  calc
    scaleEnergy a = ∫ r in Set.Ioi (0 : ℝ), ((1 + 1 / a ^ 2) / 2) * radialEnergy (r / a) :=
      setIntegral_congr_fun measurableSet_Ioi
        (fun _ hr => dilatedEnergy_factor ha (Set.mem_Ioi.mp hr).le)
    _ = _ := by
      rw [integral_const_mul, h, Derrick.E]
      field_simp [ha.ne']
      ring

/-- Współczynniki prawa skali są rzeczywistymi całkami części energii. -/
theorem scaleEnergy_eq_integrals {a : ℝ} (ha : 0 < a) :
    scaleEnergy a = Derrick.E (∫ r in Set.Ioi (0 : ℝ), scalarPart r)
      (∫ r in Set.Ioi (0 : ℝ), magneticPart r) 0 a := by
  rw [integrated_equipartition.1, integrated_equipartition.2, scaleEnergy_eq ha]

/-- Optymalny mnożnik dylatacji wynosi dokładnie `1`. Promień zawartości zależy od tolerancji. -/
theorem derrick_radius : Derrick.radius (1 / 2) (1 / 2) 0 = 1 := by
  rw [Derrick.e54 _ _ (by norm_num)]
  norm_num

/-- Dokładny koszt odejścia od skali rozwiązania BPS. -/
theorem scaleEnergy_gap {a : ℝ} (ha : 0 < a) :
    scaleEnergy a - 1 = (a - 1) ^ 2 / (2 * a) := by
  have hg := Derrick.gap (1 / 2) (1 / 2) 0 1 a ha zero_lt_one (by norm_num)
  rw [scaleEnergy_eq ha]
  have h₁ : Derrick.E (1 / 2) (1 / 2) 0 1 = 1 := by norm_num [Derrick.E]
  rw [h₁] at hg
  rw [hg]
  ring

/-- Dla dodatnich dylatacji całka osiąga jedyne minimum `1` przy skali `1`.
Pochodna dotyczy tej samej funkcji zdefiniowanej przez całkę. -/
theorem scaleEnergy_strict_min :
    scaleEnergy 1 = 1 ∧ HasDerivAt scaleEnergy 0 1 ∧
      ∀ a : ℝ, 0 < a → a ≠ 1 → scaleEnergy 1 < scaleEnergy a := by
  obtain ⟨_, hd, hmin⟩ := Derrick.sharp_radius (1 / 2) (1 / 2) 0
    (by norm_num) (by norm_num) le_rfl
  rw [derrick_radius] at hd hmin
  refine ⟨by rw [scaleEnergy_eq zero_lt_one]; norm_num [Derrick.E], ?_, ?_⟩
  · refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a ha
    exact scaleEnergy_eq ha
  · intro a ha hne
    rw [scaleEnergy_eq zero_lt_one, scaleEnergy_eq ha]
    exact hmin a ha hne

/-- Udział masy w kuli o promieniu `R` zmienia się przez dokładne podstawienie `R/a`. -/
theorem dilated_core_energy {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, dilatedEnergy a r) = scaleEnergy a * bpsBoundary (R / a) := by
  calc
    (∫ r in (0 : ℝ)..R, dilatedEnergy a r) =
        ∫ r in (0 : ℝ)..R, ((1 + 1 / a ^ 2) / 2) * radialEnergy (r / a) :=
      intervalIntegral.integral_congr_Ioo_of_le hR (fun _ hr => dilatedEnergy_factor ha hr.1.le)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div radialEnergy ha.ne',
        zero_div, core_energy (div_nonneg hR ha.le), smul_eq_mul, scaleEnergy_eq ha, Derrick.E]
      field_simp [ha.ne']
      ring

end SeedCore.L5_BPSMinimum3D
end

/-!
## Dylatacje pól w trzech wymiarach

Wspólnej zmianie skali radialnych profili odpowiada transformacja
`Aᵢ(x) ↦ a⁻¹ Aᵢ(x/a)`, `Φ(x) ↦ Φ(x/a)`. Pochodne rzeczywistych pól
dają czynniki `a⁻²` w krzywiźnie i `a⁻¹` w gradiencie Higgsa. Zmiana
zmiennych w całce 3D odtwarza funkcjonał Derricka i dokładny promień zawartości.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
open SeedCore.L5_BPSIntegralAndRNAsymptotics
open SeedCore.L5_HiggsSelectionAndDerrickScale

/-- Dylatacja zgodna ze stopniem formy koneksji. -/
def scaleFields (a : ℝ) (p : SpatialFields) : SpatialFields :=
  ⟨fun i x => a⁻¹ • p.gauge i (a⁻¹ • x), fun x => p.higgs (a⁻¹ • x)⟩

variable {p : SpatialFields} {a : ℝ}

/-- Dylatacja zachowuje klasy regularności pól. -/
theorem scaleFields_regular (a : ℝ) (hp : RegularFields p) :
    RegularFields (scaleFields a p) := by
  constructor
  · intro i
    change ContDiff ℝ 2 (fun x : Space => a⁻¹ • p.gauge i (a⁻¹ • x))
    have hg := hp.1 i
    fun_prop
  · change ContDiff ℝ 1 (fun x : Space => p.higgs (a⁻¹ • x))
    have hh := hp.2
    fun_prop

/-- Reguła łańcuchowa dla wspólnej zmiany argumentu i amplitudy. -/
private theorem scale_axis_deriv (i : Fin 3) (a b : ℝ) (x : Space)
    {f : Space → Space} (hf : Differentiable ℝ f) :
    axisDeriv i (fun y => b • f (a • y)) x = (b * a) • axisDeriv i f (a • x) := by
  have hd : HasFDerivAt (fun y : Space => a • y) (a • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).const_smul a
  have hc := ((hf (a • x)).hasFDerivAt.comp x hd).const_smul b
  change fderiv ℝ (b • (f ∘ fun z => a • z)) x (axis i) = _
  rw [hc.fderiv]
  simp [axisDeriv, smul_smul]

/-- Dwuliniowość iloczynu wektorowego przy skalowaniu obu argumentów. -/
private theorem cross_scale (a b : ℝ) (x y : Space) :
    adjCross (a • x) (b • y) = (a * b) • adjCross x y := by
  ext i
  fin_cases i <;> simp [adjCross] <;> ring

/-- Czynnik skali w gradiencie Higgsa. -/
theorem scaleFields_gradient (a : ℝ) (hp : RegularFields p) (i : Fin 3) (x : Space) :
    spatialGradient (scaleFields a p) i x = a⁻¹ • spatialGradient p i (a⁻¹ • x) := by
  have hd := scale_axis_deriv i a⁻¹ 1 x (hp.2.differentiable one_ne_zero)
  have hc := cross_scale a⁻¹ 1 (p.gauge i (a⁻¹ • x)) (p.higgs (a⁻¹ • x))
  simp only [one_smul, one_mul, mul_one] at hd hc
  simp only [spatialGradient, scaleFields, hd, hc, smul_sub]

/-- Czynnik skali w polu magnetycznym pochodzi zarówno z pochodnych,
jak i z nieliniowego komutatora. -/
theorem scaleFields_magnetic (a : ℝ) (hp : RegularFields p) (i : Fin 3) (x : Space) :
    spatialMagnetic (scaleFields a p) i x = (a⁻¹ ^ 2) • spatialMagnetic p i (a⁻¹ • x) := by
  have hd (j : Fin 3) := (hp.1 j).differentiable (by norm_num)
  simp only [spatialMagnetic, spatialCurvature, scaleFields, scale_axis_deriv _ _ _ _ (hd _),
    cross_scale, smul_sub, sq]

/-- Strumień po zmianie skali odczytuje się na odpowiednio mniejszej sferze. -/
theorem scaleFields_flux (ha : 0 < a) (hp : RegularFields p) (R : ℝ) :
    spatialFlux (scaleFields a p) R = spatialFlux p (R / a) := by
  have he (n : UnitSphere) :
      (∑ i : Fin 3, (n : Space) i * spatialCurrent (scaleFields a p) i (R • (n : Space))) =
      a⁻¹ ^ 2 * ∑ i : Fin 3, (n : Space) i * spatialCurrent p i ((R / a) • (n : Space)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [spatialCurrent, scaleFields_magnetic a hp, real_inner_smul_left, spatialCurrent]
    simp only [scaleFields, smul_smul, div_eq_mul_inv, mul_comm R a⁻¹]
    ring
  simp only [spatialFlux, sphereCurrent, he, integral_const_mul]
  field_simp [ha.ne', Real.pi_ne_zero]

/-- Gęstość każdego rozwiązania pierwszego rzędu po dylatacji dzieli się przez
jakobian `a³` i mnoży przez względny czynnik energetyczny Derricka. -/
theorem scaleFields_mass (ha : 0 < a) (hp : RegularFields p)
    (hb : ∀ i : Fin 3, ∀ x : Space, spatialMagnetic p i x = spatialGradient p i x) :
    spatialMass (scaleFields a p) = fun x =>
      (scaleEnergy a / a ^ 3) * spatialMass p (a⁻¹ • x) := by
  funext x
  simp only [spatialMass, scaleFields_magnetic a hp, scaleFields_gradient a hp, hb, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a⁻¹), abs_of_pos (inv_pos.mpr ha), mul_pow,
    Finset.sum_add_distrib, ← Finset.mul_sum, scaleEnergy_eq ha, Derrick.E]
  field_simp [ha.ne', Real.pi_ne_zero]
  ring

/-- Zmienna skala zachowuje warunek jednostkowego strumienia, choć na ogół
narusza równanie Bogomolnego. -/
theorem scaled_monopole_sector (ha : 0 < a) : FluxSector 1 (scaleFields a monopole) := by
  have hb : ∀ i : Fin 3, ∀ x : Space, spatialMagnetic monopole i x = spatialGradient monopole i x :=
    bogomolny_vector
  refine ⟨scaleFields_regular a monopole_regular, ?_, ?_⟩
  · rw [scaleFields_mass ha monopole_regular hb]
    exact (monopole_flux_sector.finite.comp_smul (inv_ne_zero ha.ne')).const_mul _
  · have ht : Tendsto (fun R : ℝ => R / a) atTop atTop :=
      tendsto_id.atTop_div_const ha
    exact (monopole_flux_sector.flux.comp ht).congr fun R =>
      (scaleFields_flux ha monopole_regular R).symm

/-- Całka trójwymiarowa odtwarza dokładnie całkę radialną Derricka. -/
theorem scaled_monopole_energy (ha : 0 < a) :
    spatialEnergy (scaleFields a monopole) = scaleEnergy a := by
  have hb : ∀ i : Fin 3, ∀ x : Space, spatialMagnetic monopole i x = spatialGradient monopole i x :=
    bogomolny_vector
  have hd : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [spatialEnergy, scaleFields_mass ha monopole_regular hb, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg _ _ ha.le, hd, smul_eq_mul, monopole_spatialMass,
    fieldMass_total.2, mul_one, div_mul_cancel₀ _ (pow_ne_zero 3 ha.ne')]

/-- Ścisłe minimum rzeczywistej rodziny przestrzennej wraz z kosztem zmiany skali. -/
theorem scaled_monopole_gap (ha : 0 < a) :
    spatialEnergy (scaleFields a monopole) - spatialEnergy monopole = (a - 1) ^ 2 / (2 * a) := by
  rw [scaled_monopole_energy ha, monopole_spatialEnergy, scaleEnergy_gap ha]

/-- Równania pierwszego rzędu wybierają jedną skalę z całej rodziny próbnej. -/
theorem scaled_monopole_bps_iff (ha : 0 < a) :
    (∀ i : Fin 3, ∀ x : Space, spatialMagnetic (scaleFields a monopole) i x =
      spatialGradient (scaleFields a monopole) i x) ↔ a = 1 := by
  rw [← spatial_energy_eq_iff (scaled_monopole_sector ha), scaled_monopole_energy ha,
    ← sub_eq_zero, scaleEnergy_gap ha, div_eq_zero_iff, or_iff_left (by positivity : 2 * a ≠ 0)]
  simp [sub_eq_zero]

/-! ### Dokładny udział masy w kuli po zmianie skali -/

/-- Zmiana zmiennych w całce 3D z obcięciem do kuli. -/
private theorem scaled_ball_integral (ha : 0 < a) (R : ℝ) (f : Space → ℝ) :
    (∫ x in Metric.ball (0 : Space) R, f (a⁻¹ • x)) =
      a ^ 3 * ∫ x in Metric.ball (0 : Space) (R / a), f x := by
  have hd : Module.finrank ℝ Space = 3 := by simp [Space]
  have hm (x : Space) :
      a⁻¹ • x ∈ Metric.ball (0 : Space) (R / a) ↔ x ∈ Metric.ball (0 : Space) R := by
    rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div]
    exact div_lt_div_iff_of_pos_right ha
  have he : (Metric.ball (0 : Space) R).indicator (fun x => f (a⁻¹ • x)) =
      fun x => (Metric.ball (0 : Space) (R / a)).indicator f (a⁻¹ • x) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Space) R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hm x).mpr hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hm x).mp hx)]
  rw [← integral_indicator measurableSet_ball, he, Measure.integral_comp_inv_smul_of_nonneg _ _ ha.le,
    hd, smul_eq_mul, integral_indicator measurableSet_ball]

/-- Skończone kule potwierdzają zgodność dylatacji rzeczywistych pól
z gęstością radialną obliczoną z dylatowanych profili. -/
theorem scaled_monopole_ball (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, spatialMass (scaleFields a monopole) x) =
      ∫ r in (0 : ℝ)..R, dilatedEnergy a r := by
  have hb : ∀ i : Fin 3, ∀ x : Space, spatialMagnetic monopole i x = spatialGradient monopole i x :=
    bogomolny_vector
  rw [scaleFields_mass ha monopole_regular hb, integral_const_mul, scaled_ball_integral ha,
    monopole_spatialMass, fieldMass_ball (div_nonneg hR ha.le), dilated_core_energy ha hR,
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 ha.ne')]

/-- Dokładny promień zawartości ustalonej frakcji masy przesuwa się przez czynnik `a`. -/
theorem scaled_monopole_threshold (ha : 0 < a) {ε R : ℝ}
    (hε : 0 < ε) (hs : ε ≤ 1) (hR : 0 ≤ R) :
    a * massRadius ε ≤ R ↔
      (1 - ε) * spatialEnergy (scaleFields a monopole) ≤
        ∫ x in Metric.ball (0 : Space) R, spatialMass (scaleFields a monopole) x := by
  have hp : 0 < scaleEnergy a := by
    rw [scaleEnergy_eq ha, Derrick.E]
    positivity
  rw [scaled_monopole_ball ha hR, scaled_monopole_energy ha, dilated_core_energy ha hR,
    mul_comm (scaleEnergy a), mul_le_mul_iff_left₀ hp, mul_comm a, ← le_div_iff₀ ha,
    massRadius_le_iff hε hs (div_nonneg hR ha.le), core_energy (div_nonneg hR ha.le)]

end SeedCore.L5_BPSMinimum3D
end

/-!
## Translacje rdzenia

Przesuwamy same pola i wyprowadzamy zachowanie pochodnych, energii i granicy
strumienia. Każdy punkt może być środkiem rdzenia minimizatora. Lokalizacja
względem własnego środka nie daje jednej kuli o ustalonym środku, która
przechwytywałaby dodatnią część energii wszystkich minimizatorów.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection

open MeasureTheory Filter Topology
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Przesunięcie koneksji oraz pola Higgsa o wspólny wektor `c`. -/
def translateFields (c : Space) (p : SpatialFields) : SpatialFields :=
  ⟨fun i x => p.gauge i (x - c), fun x => p.higgs (x - c)⟩

variable {p : SpatialFields} {q : ℝ}

/-- Przesunięcie zachowuje wymagane klasy różniczkowalności. -/
theorem translate_regular (c : Space) (hp : RegularFields p) :
    RegularFields (translateFields c p) :=
  ⟨fun i => (hp.1 i).comp (contDiff_id.sub contDiff_const),
    hp.2.comp (contDiff_id.sub contDiff_const)⟩

/-- Pochodna kierunkowa jest zgodna z translacją argumentu. -/
private theorem translate_deriv (i : Fin 3) (c x : Space) {f : Space → Space}
    (hf : Differentiable ℝ f) :
    axisDeriv i (fun y => f (y - c)) x = axisDeriv i f (x - c) := by
  have hd : HasFDerivAt (fun y : Space => y - c) (ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).sub_const c
  have hc := (hf (x - c)).hasFDerivAt.comp x hd
  change fderiv ℝ (f ∘ fun y => y - c) x (axis i) = _
  rw [hc.fderiv]
  rfl

/-- Gradient kowariantny przesuniętego pola. -/
theorem translate_gradient (c : Space) (hp : RegularFields p) (i : Fin 3) (x : Space) :
    spatialGradient (translateFields c p) i x = spatialGradient p i (x - c) := by
  simp only [spatialGradient, translateFields, translate_deriv i c x (hp.2.differentiable one_ne_zero)]

/-- Pole magnetyczne obliczone z przesuniętej koneksji. -/
theorem translate_magnetic (c : Space) (hp : RegularFields p) (i : Fin 3) (x : Space) :
    spatialMagnetic (translateFields c p) i x = spatialMagnetic p i (x - c) := by
  have hd (j : Fin 3) := (hp.1 j).differentiable (by norm_num)
  simp only [spatialMagnetic, spatialCurvature, translateFields, translate_deriv _ c x (hd _)]

/-- Translacja gęstości energii. -/
theorem translate_mass (c : Space) (hp : RegularFields p) :
    spatialMass (translateFields c p) = fun x => spatialMass p (x - c) := by
  funext x
  simp only [spatialMass, translate_gradient c hp, translate_magnetic c hp]

/-- Translacja nieujemnego deficytu. -/
theorem translate_defect (c : Space) (hp : RegularFields p) :
    spatialDefect (translateFields c p) = fun x => spatialDefect p (x - c) := by
  funext x
  simp only [spatialDefect, translate_gradient c hp, translate_magnetic c hp]

/-- Całkowita energia jest niezmiennikiem translacji. -/
theorem translate_energy (c : Space) (hp : RegularFields p) :
    spatialEnergy (translateFields c p) = spatialEnergy p := by
  rw [spatialEnergy, translate_mass c hp, integral_sub_right_eq_self, spatialEnergy]

/-- Przesunięcie zachowuje graniczny strumień mimo całkowania po sferach o tym
samym środku w początku współrzędnych. -/
theorem translate_sector (c : Space) (hs : FluxSector q p) :
    FluxSector q (translateFields c p) := by
  have hp := translate_regular c hs.regular
  have hi : Integrable (spatialMass (translateFields c p)) := by
    rw [translate_mass c hs.regular]
    exact hs.finite.comp_sub_right c
  refine ⟨hp, hi, ?_⟩
  have ht := spatialFlux_tendsto hp hi
  rw [translate_energy c hs.regular, translate_defect c hs.regular, integral_sub_right_eq_self,
    ← spatial_energy_gap hs, sub_sub_cancel] at ht
  exact ht

/-- Całka na dowolnym mierzalnym zbiorze przesuniętym razem z polami. -/
theorem translate_setIntegral (c : Space) (hp : RegularFields p)
    {s : Set Space} (hs : MeasurableSet s) :
    (∫ x in {x : Space | x - c ∈ s}, spatialMass (translateFields c p) x) =
      ∫ x in s, spatialMass p x := by
  have hm : MeasurableSet {x : Space | x - c ∈ s} :=
    (measurable_id.sub_const c) hs
  rw [translate_mass c hp, ← integral_indicator hm, ← integral_indicator hs]
  have hi : {x : Space | x - c ∈ s}.indicator (fun x => spatialMass p (x - c)) =
      fun x => s.indicator (spatialMass p) (x - c) := by
    funext x
    exact Set.indicator_comp_right (s := s) (g := spatialMass p) (fun y => y - c)
  rw [hi, integral_sub_right_eq_self]

/-- Właściwy środek rdzenia jest jedynym punktem maksymalnej gęstości. -/
theorem translated_center (c : Space) {x : Space} (hx : x ≠ c) :
    0 < spatialMass (translateFields c monopole) x ∧
    spatialMass (translateFields c monopole) x < spatialMass (translateFields c monopole) c := by
  simp only [translate_mass c monopole_regular, monopole_spatialMass, fieldMass_eq, sub_self]
  exact density3D_center_max (sub_ne_zero.mpr hx)

/-- Dokładna masa kuli względem własnego środka rdzenia. -/
theorem translated_ball (c : Space) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball c R, spatialMass (translateFields c monopole) x) = bpsBoundary R := by
  have he : Metric.ball c R = {x : Space | x - c ∈ Metric.ball (0 : Space) R} := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  rw [he, translate_setIntegral c monopole_regular measurableSet_ball,
    monopole_spatialMass, fieldMass_ball hR]

/-- Dokładna masa na zewnątrz przesuniętej kuli. -/
theorem translated_exterior (c : Space) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in {x : Space | R < ‖x - c‖}, spatialMass (translateFields c monopole) x) =
      1 - bpsBoundary R := by
  have hs : MeasurableSet {x : Space | R < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have he := translate_setIntegral c monopole_regular hs
  rw [monopole_spatialMass, fieldMass_eq, density3D_exterior hR] at he
  exact he

/-- Ten sam próg optymalny dla dowolnego położenia rdzenia. -/
theorem translated_threshold (c : Space) {ε R : ℝ} (hε : 0 < ε) (hs : ε ≤ 1) (hR : 0 ≤ R) :
    massRadius ε ≤ R ↔
      1 - ε ≤ ∫ x in Metric.ball c R, spatialMass (translateFields c monopole) x := by
  rw [translated_ball c hR, massRadius_le_iff hε hs hR, core_energy hR]

/-- Translacje dają rzeczywiste minimizatory o dowolnie małej masie w każdej
z góry ustalonej kuli. Nie istnieje jeden wspólny środek lokalizacji całego sektora. -/
theorem no_fixed_ball_for_minimizers (a : Space) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ c : Space, FluxSector 1 (translateFields c monopole) ∧
      spatialEnergy (translateFields c monopole) = 1 ∧
      (∫ x in Metric.ball a R, spatialMass (translateFields c monopole) x) < δ := by
  let L := localizationRadius (δ / 2)
  have hL : 0 < L := localizationRadius_pos (half_pos hδ)
  let c := a + (R + L) • axis 0
  have hc : ‖c - a‖ = R + L := by
    have hu : ‖axis 0‖ = 1 := by simp [axis, EuclideanSpace.single]
    rw [show c - a = (R + L) • axis 0 by dsimp only [c]; abel,
      norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs : Metric.ball a R ⊆ {x : Space | L < ‖x - c‖} := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have ht := norm_sub_le (x - a) (x - c)
    rw [show x - a - (x - c) = c - a by abel, hc] at ht
    change L < ‖x - c‖
    linarith
  have hp := translate_sector c monopole_flux_sector
  refine ⟨c, hp, (translate_energy c monopole_regular).trans monopole_spatialEnergy, ?_⟩
  have hn (x : Space) : 0 ≤ spatialMass (translateFields c monopole) x := by
    unfold spatialMass
    positivity
  have hm := setIntegral_mono_set (hp.finite.integrableOn (s := {x : Space | L < ‖x - c‖}))
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall fun _ hx => hs hx)
  rw [translated_exterior c hL.le, ← exterior_energy hL.le] at hm
  exact (hm.trans (localization_at_radius (half_pos hδ)).2.2).trans_lt (half_lt_self hδ)

end SeedCore.L5_BPSMinimum3D
end

/-!
## Najmniejsza objętość rdzenia wśród zbiorów mierzalnych

Równania BPS pozwalają przedstawić pochodną gęstości objętościowej jako
ujemną sumę kwadratów. Energia w kuli o ustalonej objętości jest zatem
największa wśród wszystkich zbiorów mierzalnych tej objętości. Równość
wymusza zgodność z kulą z dokładnością do zbioru miary zero.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection

open MeasureTheory Filter Topology Real
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-! ### Ścisły spadek gęstości od środka -/

/-- Składowa styczna poza środkiem wynosi `W H/r`. -/
private theorem transverse_factor {r : ℝ} (hr : 0 < r) :
    transverse r = bpsW r * bpsH r / r := by
  rw [transverse, regularW_eq hr.ne', bpsH_factor]
  field_simp [hr.ne']

/-- Pochodna składowej podłużnej tensora pola. -/
private theorem slope_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt higgsSlope (2 / r * (bpsW r * transverse r - higgsSlope r)) r := by
  have hd := (((bps_first_order_eqs hr).1.pow 2).const_sub 1).div
    ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr.ne')
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hr] with t ht
    exact higgsSlope_eq ht.ne'
  · simp only [Pi.pow_apply]
    rw [transverse_factor hr, higgsSlope_eq hr.ne']
    field_simp [hr.ne']
    ring

/-- Pochodna składowej stycznej. -/
private theorem transverse_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt transverse ((bpsW r * higgsSlope r - transverse r) / r -
      bpsH r * transverse r) r := by
  have hd := (((bps_first_order_eqs hr).1.mul (regular_first_order hr.le).2).div
    (hasDerivAt_id' r) hr.ne')
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hr] with t ht
    exact transverse_factor ht
  · simp only [Pi.mul_apply]
    rw [transverse_factor hr]
    field_simp [hr.ne']
    ring

/-- Dokładne ujemne dopełnienie do kwadratów dla pochodnej gęstości objętościowej. -/
theorem volumeDensity_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt volumeDensity
      (-(4 / r) * ((higgsSlope r - bpsW r * transverse r) ^ 2 +
        (1 - bpsW r ^ 2) * transverse r ^ 2) - 4 * bpsH r * transverse r ^ 2) r := by
  refine (((slope_deriv hr).pow 2).add (((transverse_deriv hr).pow 2).const_mul 2)).congr_deriv ?_
  ring

/-- Ścisły spadek gęstości dla wszystkich dodatnich promieni. -/
theorem volumeDensity_strictAnti : StrictAntiOn volumeDensity (Set.Ici 0) := by
  have hc : Continuous volumeDensity :=
    continuous_iff_continuousAt.mpr fun r => (volumeDensity_analytic r).continuousAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hc.continuousOn ?_
  intro r hr
  rw [interior_Ici, Set.mem_Ioi] at hr
  rw [(volumeDensity_deriv hr).deriv]
  obtain ⟨⟨hh, _⟩, hw, hw'⟩ := profiles_bounds hr
  have ht : 0 < transverse r := (slope_bounds r).2.1
  have hd : 0 < 1 - bpsW r ^ 2 := by nlinarith
  rw [sub_neg]
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (by positivity)).trans_lt (by positivity)

/-- Dokładny poziom gęstości wyznaczający brzeg kuli. -/
def shellValue (R : ℝ) : ℝ := volumeDensity R / (4 * π)

/-- Poziom jest dodatni dla każdego skończonego promienia. -/
theorem shellValue_pos (R : ℝ) : 0 < shellValue R :=
  div_pos (volumeDensity_bounds R).1 (by positivity)

/-- Poziomy gęstości są ściśle uporządkowane względem odległości od środka. -/
theorem shellValue_strictAnti : StrictAntiOn shellValue (Set.Ici 0) := by
  intro r hr R hR h
  exact div_lt_div_of_pos_right (volumeDensity_strictAnti hr hR h) (by positivity)

/-- Zbiory nadpoziomowe rzeczywistej gęstości macierzy są dokładnie kulami. -/
theorem mass_superlevel {R : ℝ} (hR : 0 ≤ R) (x : Space) :
    shellValue R < fieldMass x ↔ x ∈ Metric.ball (0 : Space) R := by
  rw [fieldMass_eq, Metric.mem_ball, dist_zero_right]
  exact shellValue_strictAnti.lt_iff_gt (Set.mem_Ici.mpr hR) (Set.mem_Ici.mpr (norm_nonneg x))

/-- Poziom gęstości zostaje osiągnięty dokładnie na sferze. -/
theorem mass_level {R : ℝ} (hR : 0 ≤ R) (x : Space) :
    fieldMass x = shellValue R ↔ x ∈ Metric.sphere (0 : Space) R := by
  rw [fieldMass_eq, Metric.mem_sphere, dist_zero_right]
  exact shellValue_strictAnti.injOn.eq_iff (Set.mem_Ici.mpr (norm_nonneg x)) (Set.mem_Ici.mpr hR)

/-! ### Porównanie zawartości energii dla obszarów danej objętości -/

/-- Gęstość pomniejszona o poziom na brzegu i ograniczona do badanego obszaru. -/
private def excess (R : ℝ) (s : Set Space) : Space → ℝ :=
  s.indicator (fun x => fieldMass x - shellValue R)

/-- W każdym punkcie najlepszą decyzją jest zachowanie dodatniej części różnicy. -/
private theorem excess_le {R : ℝ} (hR : 0 ≤ R) (s : Set Space) :
    excess R s ≤ excess R (Metric.ball 0 R) := by
  intro x
  by_cases hx : x ∈ s <;> by_cases hb : x ∈ Metric.ball (0 : Space) R
  · simp [excess, hx, hb]
  · have hn := not_lt.mp (mt (mass_superlevel hR x).mp hb)
    simp [excess, hx, hb, hn]
  · have hp := ((mass_superlevel hR x).mpr hb).le
    simp [excess, hx, hb, hp]
  · simp [excess, hx, hb]

/-- Całkowalność oraz dokładna korekta zależna od objętości badanego obszaru. -/
private theorem excess_integral (R : ℝ) {s : Set Space} (hs : MeasurableSet s) (hv : volume s ≠ ⊤) :
    Integrable (excess R s) ∧ (∫ x, excess R s x) =
      (∫ x in s, fieldMass x) - volume.real s * shellValue R := by
  have hc : IntegrableOn (fun _ : Space => shellValue R) s := integrableOn_const hv
  have hf : IntegrableOn fieldMass s := fieldMass_total.1.integrableOn
  unfold excess
  refine ⟨(integrable_indicator_iff hs).mpr (hf.sub hc), ?_⟩
  rw [integral_indicator hs, integral_sub hf hc, setIntegral_const, smul_eq_mul]

/-- Oszacowanie ilościowe dla dowolnego zbioru mierzalnego o skończonej objętości.
Dla mniejszej objętości odejmuje się co najmniej brakującą objętość razy poziom brzegowy. -/
theorem mass_comparison {R : ℝ} (hR : 0 ≤ R) {s : Set Space}
    (hs : MeasurableSet s) (hv : volume s ≠ ⊤) :
    (∫ x in s, fieldMass x) + (volume.real (Metric.ball (0 : Space) R) - volume.real s) *
      shellValue R ≤ bpsBoundary R := by
  obtain ⟨hi, he⟩ := excess_integral R hs hv
  obtain ⟨hb, he'⟩ := excess_integral R
    (measurableSet_ball (x := (0 : Space)) (ε := R)) measure_ball_ne_top
  have hm := integral_mono hi hb (excess_le hR s)
  rw [he, he', fieldMass_ball hR] at hm
  linarith

/-- Kula wygrywa z każdym obszarem o tej samej lub mniejszej objętości. -/
theorem mass_le_centered_ball {R : ℝ} (hR : 0 ≤ R) {s : Set Space}
    (hs : MeasurableSet s) (hv : volume s ≤ volume (Metric.ball (0 : Space) R)) :
    (∫ x in s, fieldMass x) ≤ ∫ x in Metric.ball (0 : Space) R, fieldMass x := by
  have hl : volume.real s ≤ volume.real (Metric.ball (0 : Space) R) :=
    ENNReal.toReal_mono measure_ball_ne_top hv
  rw [fieldMass_ball hR]
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl) (shellValue_pos R).le)).trans
    (mass_comparison hR hs (hv.trans_lt measure_ball_lt_top).ne)

/-- Na ustalonym poziomie objętości jedynym obszarem maksymalizującym energię
jest kula z dokładnością do zbiorów miary zero. -/
theorem mass_eq_centered_ball_iff {R : ℝ} (hR : 0 ≤ R) {s : Set Space}
    (hs : MeasurableSet s) (hv : volume s = volume (Metric.ball (0 : Space) R)) :
    (∫ x in s, fieldMass x) = (∫ x in Metric.ball (0 : Space) R, fieldMass x) ↔
      s =ᵐ[volume] Metric.ball (0 : Space) R := by
  refine ⟨fun h => ?_, fun h => setIntegral_congr_set h⟩
  obtain ⟨hi, he⟩ := excess_integral R hs (hv ▸ measure_ball_ne_top)
  obtain ⟨hb, he'⟩ := excess_integral R
    (measurableSet_ball (x := (0 : Space)) (ε := R)) measure_ball_ne_top
  have heq : excess R s =ᵐ[volume] excess R (Metric.ball 0 R) := by
    refine (integral_eq_iff_of_ae_le hi hb (Filter.Eventually.of_forall (excess_le hR s))).mp ?_
    rw [he, he', h, Measure.real, Measure.real, hv]
  have hn : ∀ᵐ x ∂volume, x ∉ Metric.sphere (0 : Space) R := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq, Measure.addHaar_sphere]
  filter_upwards [heq, hn] with x hx hx'
  have hne := sub_ne_zero.mpr (mt (mass_level hR x).mp hx')
  by_cases h₁ : x ∈ s <;> by_cases h₂ : x ∈ Metric.ball (0 : Space) R <;>
    simp [excess, h₁, h₂, hne, Ne.symm hne] at hx ⊢

/-- Dokładna charakterystyka promienia minimalnego przez całkę po kuli. -/
theorem massRadius_3D {ε R : ℝ} (hε : 0 < ε) (hs : ε ≤ 1) (hR : 0 ≤ R) :
    massRadius ε ≤ R ↔ 1 - ε ≤ ∫ x in Metric.ball (0 : Space) R, fieldMass x := by
  rw [fieldMass_ball hR, massRadius_le_iff hε hs hR, core_energy hR]

/-- Zawartość kuli optymalnej jest dokładnie równa zadanemu progowi. -/
theorem massRadius_ball {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1) :
    (∫ x in Metric.ball (0 : Space) (massRadius ε), fieldMass x) = 1 - ε := by
  obtain ⟨hr, he⟩ := massRadius_spec hε hs
  rw [fieldMass_ball hr, ← core_energy hr, he]

/-- Żaden zbiór mierzalny przechwytujący ułamek `1-ε` nie ma objętości mniejszej
od kuli o promieniu `massRadius ε`. -/
theorem minimum_core_volume {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1)
    {s : Set Space} (hm : MeasurableSet s) (he : 1 - ε ≤ ∫ x in s, fieldMass x) :
    volume (Metric.ball (0 : Space) (massRadius ε)) ≤ volume s := by
  by_contra! h
  have hfin := (h.trans measure_ball_lt_top).ne
  have hl : volume.real s < volume.real (Metric.ball (0 : Space) (massRadius ε)) :=
    (ENNReal.toReal_lt_toReal hfin measure_ball_ne_top).mpr h
  obtain ⟨hr, ht⟩ := massRadius_spec hε hs
  rw [core_energy hr] at ht
  have hgap := mass_comparison hr hm hfin
  have hp := mul_pos (sub_pos.mpr hl) (shellValue_pos (massRadius ε))
  linarith

/-- Każdy obszar osiągający tę minimalną objętość zgadza się z kulą prawie wszędzie. -/
theorem minimum_core_unique {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1)
    {s : Set Space} (hm : MeasurableSet s) (he : 1 - ε ≤ ∫ x in s, fieldMass x)
    (hv : volume s = volume (Metric.ball (0 : Space) (massRadius ε))) :
    s =ᵐ[volume] Metric.ball (0 : Space) (massRadius ε) := by
  have hr := (massRadius_spec hε hs).1
  apply (mass_eq_centered_ball_iff hr hm hv).mp
  exact le_antisymm (mass_le_centered_ball hr hm hv.le) (by rwa [massRadius_ball hε hs])

/-! ### Skala minimalnej objętości -/

/-- Dokładna objętość rdzenia w zwykłych jednostkach objętości euklidesowej. -/
theorem core_volume_formula {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1) :
    volume.real (Metric.ball (0 : Space) (massRadius ε)) =
      (4 * π / 3) * massRadius ε ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (massRadius_spec hε hs).1,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

/-- Pierwsza asymptotyka optymalnego promienia w zmiennej tolerancji. -/
theorem massRadius_limit :
    Tendsto (fun ε : ℝ => ε * massRadius ε) (𝓝[>] 0) (𝓝 1) := by
  have ht := massRadius_error_limit.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hx : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := (hx.mul ht).add_const 1
  rw [mul_zero, zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  simp only [Function.comp_apply, one_div, inv_inv, mul_sub, mul_inv_cancel₀ hε.ne', sub_add_cancel]

/-- Minimalna objętość dla zawartości `1-ε` rośnie jak `4π/(3 ε³)`. -/
theorem core_volume_asymptotic :
    Tendsto (fun ε : ℝ => ε ^ 3 * volume.real (Metric.ball (0 : Space) (massRadius ε)))
      (𝓝[>] 0) (𝓝 (4 * π / 3)) := by
  have ht := (massRadius_limit.pow 3).const_mul (4 * π / 3)
  rw [one_pow, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with ε hε hs
  rw [core_volume_formula (Set.mem_Ioi.mp hε) (Set.mem_Iio.mp hs).le]
  ring

end SeedCore.L5_BPSMinimum3D
end

namespace SeedCore.L5_BPSMinimum3D

/-! ## Audyt zależności -/

#print axioms profileDensity
#print axioms profileEnergy
#print axioms Admissible
#print axioms cutoff_limit
#print axioms profileEnergy_ge_one
#print axioms regular_profile_eq
#print axioms regular_admissible
#print axioms regular_profile_energy
#print axioms regular_radial_minimum
#print axioms fieldMass_le_profileEnergy
#print axioms profileSlope
#print axioms defectDensity
#print axioms competitor_continuity
#print axioms profileSlope_abs_le
#print axioms profileSlope_integrable
#print axioms profileSlope_total
#print axioms profileEnergy_gap
#print axioms profileEnergy_eq_iff_pointwise
#print axioms saturation_equations
#print axioms profileEnergy_eq_iff_bps
#print axioms profileEnergy_rigidity
#print axioms profileEnergy_strict_of_positive
#print axioms profileEnergy_unique_positive
#print axioms profileDensity_neg
#print axioms negative_radial_witness
#print axioms profileDensity_eq_of_unit
#print axioms minimizer_core_energy
#print axioms solidAngle
#print axioms sphericalLayer
#print axioms cartesianDiv
#print axioms sphereCurrent
#print axioms angle_continuous
#print axioms sphericalLayer_continuous
#print axioms sphereCurrent_continuous
#print axioms cartesianDiv_continuous
#print axioms continuous_ball_integrable
#print axioms polar_integral
#print axioms polar_ball
#print axioms weightOne
#print axioms weightTwo
#print axioms radial_primitive
#print axioms weightOne_eq
#print axioms weightOne_deriv
#print axioms weightTwo_eq
#print axioms weightTwo_deriv
#print axioms remove_radial_weights
#print axioms positive_square_deriv
#print axioms ballWeight
#print axioms ballWeight_deriv
#print axioms ballWeight_diff
#print axioms ballWeight_zero
#print axioms ballWeight_compact
#print axioms weightedNormal
#print axioms ball_weight_identity
#print axioms sphere_weight
#print axioms layer_weighted_div
#print axioms layer_weighted_normal
#print axioms sphere_weight_identity
#print axioms gauss_ball
#print axioms spatialFlux
#print axioms spatialEnergy
#print axioms FluxSector
#print axioms spatialDefect_le
#print axioms spatialDefect_integrable
#print axioms spatial_ball_identity
#print axioms spatialFlux_tendsto
#print axioms spatial_energy_gap
#print axioms spatial_energy_lower
#print axioms spatial_energy_eq_iff
#print axioms monopole_spatialFlux
#print axioms monopole_flux_sector
#print axioms monopole_spatialEnergy
#print axioms monopole_minimum_3D
#print axioms spatial_energy_strict
#print axioms scalarPart
#print axioms magneticPart
#print axioms radialEnergy_split
#print axioms energy_equipartition
#print axioms integrated_equipartition
#print axioms dilate
#print axioms dilatedEnergy
#print axioms dilate_deriv
#print axioms dilation_split
#print axioms dilatedEnergy_factor
#print axioms dilatedEnergy_integrable
#print axioms scaleEnergy
#print axioms scaleEnergy_eq
#print axioms scaleEnergy_eq_integrals
#print axioms derrick_radius
#print axioms scaleEnergy_gap
#print axioms scaleEnergy_strict_min
#print axioms dilated_core_energy
#print axioms scaleFields
#print axioms scaleFields_regular
#print axioms scale_axis_deriv
#print axioms cross_scale
#print axioms scaleFields_gradient
#print axioms scaleFields_magnetic
#print axioms scaleFields_flux
#print axioms scaleFields_mass
#print axioms scaled_monopole_sector
#print axioms scaled_monopole_energy
#print axioms scaled_monopole_gap
#print axioms scaled_monopole_bps_iff
#print axioms scaled_ball_integral
#print axioms scaled_monopole_ball
#print axioms scaled_monopole_threshold
#print axioms translateFields
#print axioms translate_regular
#print axioms translate_deriv
#print axioms translate_gradient
#print axioms translate_magnetic
#print axioms translate_mass
#print axioms translate_defect
#print axioms translate_energy
#print axioms translate_sector
#print axioms translate_setIntegral
#print axioms translated_center
#print axioms translated_ball
#print axioms translated_exterior
#print axioms translated_threshold
#print axioms no_fixed_ball_for_minimizers
#print axioms transverse_factor
#print axioms slope_deriv
#print axioms transverse_deriv
#print axioms volumeDensity_deriv
#print axioms volumeDensity_strictAnti
#print axioms shellValue
#print axioms shellValue_pos
#print axioms shellValue_strictAnti
#print axioms mass_superlevel
#print axioms mass_level
#print axioms excess
#print axioms excess_le
#print axioms excess_integral
#print axioms mass_comparison
#print axioms mass_le_centered_ball
#print axioms mass_eq_centered_ball_iff
#print axioms massRadius_3D
#print axioms massRadius_ball
#print axioms minimum_core_volume
#print axioms minimum_core_unique
#print axioms core_volume_formula
#print axioms massRadius_limit
#print axioms core_volume_asymptotic

end SeedCore.L5_BPSMinimum3D
