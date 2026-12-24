import SeedCore.L5_BPSTail
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import SeedCore.L5_BargmannPhaseAndBlochFiber
import SeedCore.L5_HiggsSelectionAndDerrickScale
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Analityczne pole jeża na rzeczywistej przestrzeni euklidesowej

`pauli` wykorzystuje bezpośrednio macierze `tau` z 31B. W tym pliku norma
macierzy jest normą operatorową na zespolonej przestrzeni euklidesowej
`ℂ²`. Na obrazie `pauli` zgadza się ona z normą fizyczną z połowy śladu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSHedgehog
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Rzeczywista przestrzeń trójwymiarowa z normą euklidesową. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-! ### Macierze Pauliego w orientacji SEED -/

/-- Liniowa mapa `x ↦ x₁ σx + x₂ σy + x₃ σz`, z macierzami z warstwy L0. -/
def pauli : Space →L[ℝ] Mat2 :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (tau 1) +
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (tau 2) +
  (EuclideanSpace.proj (2 : Fin 3)).smulRight (tau 3)

/-- Kolejność osi jest dokładnie kolejnością przestrzennych macierzy `tau`. -/
theorem pauli_apply (x : Space) :
    pauli x = x 0 • tau 1 + x 1 • tau 2 + x 2 • tau 3 := rfl

/-- Zgodność z hermitowską reprezentacją czterowektora o składowej czasowej zero. -/
theorem pauli_hermOf (x : Space) :
    pauli x = hermOf ![0, x 0, x 1, x 2] := by
  rw [pauli_apply, hermOf, Fin.sum_univ_four]
  simp [Complex.coe_smul]

/-- Wpisy macierzy potwierdzają w szczególności znak osi `σy`. -/
theorem pauli_explicit (x : Space) :
    pauli x = !![(x 2 : ℂ), x 0 - Complex.I * x 1;
      x 0 + Complex.I * x 1, -(x 2 : ℂ)] := by
  rw [pauli_hermOf, hermOf_explicit]
  simp

/-- Hermitowskość rzeczywistej kombinacji macierzy Pauliego. -/
theorem pauli_hermitian (x : Space) : (pauli x)ᴴ = pauli x := by
  rw [pauli_hermOf]
  exact hermOf_isHermitian _

/-- Bezśladowość macierzy Pauliego. -/
theorem pauli_traceless (x : Space) : Matrix.trace (pauli x) = 0 := by
  rw [pauli_explicit, Matrix.trace_fin_two]
  simp

/-- Współrzędne normy euklidesowej na `ℝ³`. -/
theorem space_norm_sq (x : Space) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Algebraiczna tożsamość Pauliego. -/
theorem pauli_sq (x : Space) :
    pauli x * pauli x = (‖x‖ ^ 2 : ℝ) • (1 : Mat2) := by
  rw [pauli_explicit, space_norm_sq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul, -Complex.ofReal_pow] <;> ring

/-- Faktyczna norma operatorowa na `ℂ²` jest normą euklidesową współczynników. -/
theorem pauli_norm (x : Space) : ‖pauli x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, ← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, pauli_hermitian,
    pauli_sq, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- Norma fizyczna w konwencji SEED na macierzach hermitowskich.
Dla dowolnej macierzy stosujemy `Aᴴ A`, by zachować dodatniość. -/
def physicalNorm (A : Mat2) : ℝ := Real.sqrt ((1 / 2 : ℝ) * (Matrix.trace (Aᴴ * A)).re)

/-- Wartość fizycznej normy rzeczywistej kombinacji macierzy Pauliego. -/
theorem pauli_physicalNorm (x : Space) : physicalNorm (pauli x) = ‖x‖ := by
  rw [physicalNorm, pauli_hermitian, pauli_sq, Matrix.trace_smul, Matrix.trace_one]
  have h : (1 / 2 : ℝ) * ((‖x‖ ^ 2 : ℝ) • (↑(Fintype.card (Fin 2)) : ℂ)).re = ‖x‖ ^ 2 := by
    norm_num [Complex.real_smul, -Complex.ofReal_pow]
    ring
  rw [h, Real.sqrt_sq (norm_nonneg _)]

/-! ### Pole jeża -/

/-- Pole Higgsa z nieosobliwym współczynnikiem analitycznym w zmiennej `‖x‖²`. -/
def hedgehog (x : Space) : Mat2 := higgsCoeff (‖x‖ ^ 2) • pauli x

/-- Pole znika w środku monopola. -/
theorem hedgehog_zero : hedgehog 0 = 0 := by simp [hedgehog]

/-- Dokładny wzór radialny. W punkcie zerowym obie strony znikają. -/
theorem hedgehog_radial (x : Space) :
    hedgehog x = (bpsH ‖x‖ / ‖x‖) • pauli x := by
  by_cases hx : x = 0
  · simp [hx, hedgehog_zero]
  · rw [hedgehog, bpsH_factor, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hx)]

/-- Działanie mapy Pauliego na wektorze Higgsa. -/
theorem hedgehog_as_pauli (x : Space) :
    hedgehog x = pauli (higgsCoeff (‖x‖ ^ 2) • x) := by
  rw [hedgehog, map_smul]

/-- Macierz pola jest hermitowska w każdym punkcie. -/
theorem hedgehog_hermitian (x : Space) : (hedgehog x)ᴴ = hedgehog x := by
  rw [hedgehog_as_pauli, pauli_hermitian]

/-- Macierz pola jest bezśladowa. -/
theorem hedgehog_traceless (x : Space) : Matrix.trace (hedgehog x) = 0 := by
  rw [hedgehog_as_pauli, pauli_traceless]

/-- Długość wektora Higgsa. -/
theorem higgs_vector_norm (x : Space) : ‖higgsCoeff (‖x‖ ^ 2) • x‖ = bpsH ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (coeff_bounds (sq_nonneg _)).1.1, bpsH_factor,
    mul_comm]

/-- Kwadrat macierzy pola jest skalarny. -/
theorem hedgehog_sq (x : Space) :
    hedgehog x * hedgehog x = (bpsH ‖x‖ ^ 2 : ℝ) • (1 : Mat2) := by
  rw [hedgehog_as_pauli, pauli_sq, higgs_vector_norm]

/-- Norma operatorowa jest dokładnie równa profilowi Higgsa. -/
theorem hedgehog_norm (x : Space) : ‖hedgehog x‖ = bpsH ‖x‖ := by
  rw [hedgehog_as_pauli, pauli_norm, higgs_vector_norm]

/-- Norma z połowy śladu zgadza się z normą operatorową. -/
theorem hedgehog_physicalNorm (x : Space) : physicalNorm (hedgehog x) = bpsH ‖x‖ := by
  rw [hedgehog_as_pauli, pauli_physicalNorm, higgs_vector_norm]

/-- Jedyny punkt zerowy pola jest środkiem monopola. -/
theorem hedgehog_eq_zero_iff (x : Space) : hedgehog x = 0 ↔ x = 0 := by
  rw [hedgehog_as_pauli, ← norm_eq_zero, pauli_norm, norm_eq_zero, smul_eq_zero]
  exact or_iff_right (coeff_bounds (sq_nonneg _)).1.1.ne'

/-- Granica normy, gdy punkt opuszcza wszystkie zbiory zwarte. -/
theorem hedgehog_norm_at_infty :
    Tendsto (fun x : Space => ‖hedgehog x‖) (cocompact Space) (𝓝 1) := by
  simp only [hedgehog_norm]
  exact bpsH_atTop.comp tendsto_norm_cocompact_atTop

/-- Ta sama granica w normalizacji śladowej SEED. -/
theorem hedgehog_physicalNorm_at_infty :
    Tendsto (fun x : Space => physicalNorm (hedgehog x)) (cocompact Space) (𝓝 1) := by
  simp only [hedgehog_physicalNorm]
  exact bpsH_atTop.comp tendsto_norm_cocompact_atTop

/-! ### Pełna analityczność w zmiennych kartezjańskich -/

/-- Kwadrat normy jest analityczny także w punkcie, w którym sama norma nie jest różniczkowalna. -/
theorem space_norm_sq_analytic (x : Space) :
    AnalyticAt ℝ (fun y : Space => ‖y‖ ^ 2) x := by
  simp only [space_norm_sq]
  have h (i : Fin 3) : AnalyticAt ℝ (fun y : Space => y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt x
  exact (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)

/-- Analityczność współczynnika radialnego w zmiennych przestrzennych. -/
theorem higgsCoeff_space_analytic (x : Space) :
    AnalyticAt ℝ (fun y : Space => higgsCoeff (‖y‖ ^ 2)) x :=
  (higgsCoeff_analytic (sq_nonneg ‖x‖)).fun_comp
    (f := fun y : Space => ‖y‖ ^ 2) (space_norm_sq_analytic x)

/-- Rzeczywista analityczność pola macierzowego na całej przestrzeni. -/
theorem hedgehog_analytic (x : Space) : AnalyticAt ℝ hedgehog x :=
  (higgsCoeff_space_analytic x).fun_smul (pauli.analyticAt x)

/-- Ciągłość globalna bez wyłączania środka. -/
theorem hedgehog_continuous : Continuous hedgehog :=
  continuous_iff_continuousAt.mpr fun x => (hedgehog_analytic x).continuousAt

/-- Ciągłość w zerze wyrażona jako rzeczywista granica macierzy. -/
theorem hedgehog_tendsto_zero : Tendsto hedgehog (𝓝 0) (𝓝 0) := by
  simpa only [hedgehog_zero] using (hedgehog_analytic 0).continuousAt.tendsto

/-- Pochodna Frécheta w centrum monopola wynosi `v ↦ (v · σ)/3`. -/
theorem hedgehog_fderiv_zero : HasFDerivAt hedgehog ((1 / 3 : ℝ) • pauli) 0 := by
  have hd := (higgsCoeff_space_analytic 0).differentiableAt.hasFDerivAt.fun_smul
    (pauli.hasFDerivAt (x := 0))
  simpa [higgsCoeff_zero] using! hd

/-! ### Geometria sfer współśrodkowych -/

/-- Na każdej prostej przez środek kierunek macierzy jest stały,
a znak amplitudy dla promienia ujemnego wynika z nieparzystości `H`. -/
theorem hedgehog_on_ray {n : Space} (hn : ‖n‖ = 1) (r : ℝ) :
    hedgehog (r • n) = bpsH r • pauli n := by
  rw [hedgehog, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, map_smul,
    smul_smul, mul_comm, ← bpsH_factor]

/-- Na sferach o dodatnim promieniu znormalizowane pole to dokładnie kierunek promienia. -/
theorem hedgehog_direction {x : Space} (hx : x ≠ 0) :
    ‖hedgehog x‖⁻¹ • hedgehog x = pauli (‖x‖⁻¹ • x) := by
  have hh := (profiles_bounds (norm_pos_iff.mpr hx)).1.1
  rw [hedgehog_norm, hedgehog_radial, map_smul, smul_smul, div_eq_mul_inv,
    ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

/-- Macierz pola ma kierunkową granicę `n · σ` w nieskończoności. -/
theorem hedgehog_on_ray_limit {n : Space} (hn : ‖n‖ = 1) :
    Tendsto (fun r : ℝ => hedgehog (r • n)) atTop (𝓝 (pauli n)) := by
  simp only [hedgehog_on_ray hn]
  simpa using! bpsH_atTop.smul (tendsto_const_nhds (x := pauli n))

end SeedCore.L5_BPSHedgehog
end

/-!
## Jawne podniesienie do Ziarna i włókno Hopfa

Pole macierzowe jest analityczne. Poniższy wybór reprezentanta spinorowego
jest punktowy. Osobna wartość na ujemnej półosi `z` domyka wzór algebraiczny
i nie daje globalnie ciągłego przekroju włóknienia Hopfa.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSHedgehog
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics
open SeedCore.L5_BargmannPhaseAndBlochFiber
open SeedCore.L5_HiggsSelectionAndDerrickScale

/-! ### Wektor Blocha jako punkt przestrzeni euklidesowej -/

/-- Składowe przestrzenne `seedVec`, z zachowaniem kolejności `X, Im C, Re C`. -/
def blochPoint (u : SeedPair) : Space :=
  !₂[blochX u, (blochC u).im, (blochC u).re]

/-- Zgodność z macierzą Higgsa z 31B dla dowolnej pary Ziarna. -/
theorem pauli_blochPoint (u : SeedPair) : pauli (blochPoint u) = blochHiggs u := by
  rw [pauli_apply, blochHiggs, hermOf, Fin.sum_univ_four, tau_zero,
    seedVec_zero, seedVec_one, seedVec_two, seedVec_three]
  change blochX u • tau 1 + (blochC u).im • tau 2 + (blochC u).re • tau 3 = _
  simp only [Complex.coe_smul]
  abel

/-- Długość wektora Blocha to kwadrat normy spinora. -/
theorem blochPoint_norm (u : SeedPair) : ‖blochPoint u‖ = normSq u := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold normSq; positivity)).mp
  rw [space_norm_sq, ← bloch_radius_identity, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change blochX u ^ 2 + (blochC u).im ^ 2 + (blochC u).re ^ 2 = _
  ring

/-- Ścisłe odtworzenie macierzy na promieniu wychodzącym z kierunku Blocha. -/
theorem hedgehog_bloch_ray {u : SeedPair} (hu : normSq u = 1) (r : ℝ) :
    hedgehog (r • blochPoint u) = bpsH r • blochHiggs u := by
  rw [hedgehog_on_ray (by rw [blochPoint_norm, hu]), pauli_blochPoint]

/-- Na promieniu ustalonym przez jednostkowe Ziarno macierz zbiega do jego pola Blocha. -/
theorem hedgehog_bloch_limit {u : SeedPair} (hu : normSq u = 1) :
    Tendsto (fun r : ℝ => hedgehog (r • blochPoint u)) atTop (𝓝 (blochHiggs u)) := by
  rw [← pauli_blochPoint]
  exact hedgehog_on_ray_limit (by rw [blochPoint_norm, hu])

/-! ### Punktowy reprezentant dla każdego kierunku, łącznie z biegunem -/

/-- Spinor z rzeczywistą pierwszą składową i dwiema współrzędnymi drugiej. -/
private def spin (a b c : ℝ) : SeedPair := (a, (b : ℂ) + Complex.I * c)

/-- Współrzędne Blocha w tym cechowaniu. -/
private theorem spin_bloch (a b c : ℝ) :
    blochPoint (spin a b c) = !₂[2 * a * b, 2 * a * c, a ^ 2 - (b ^ 2 + c ^ 2)] := by
  ext i
  fin_cases i <;> simp [blochPoint, spin, blochX, blochC] <;> ring

/-- Jawny wybór jednego reprezentanta w każdym włóknie. -/
def pointLift (x : Space) : SeedPair :=
  if ‖x‖ + x 2 = 0 then spin 0 (Real.sqrt ‖x‖) 0
  else
    let a := Real.sqrt ((‖x‖ + x 2) / 2)
    spin a (x 0 / (2 * a)) (x 1 / (2 * a))

/-- Podniesienie obejmuje całą przestrzeń, bez wykluczenia ujemnej półosi `z`. -/
theorem pointLift_rightInverse (x : Space) : blochPoint (pointLift x) = x := by
  have hn := space_norm_sq x
  have hx := norm_nonneg x
  have hz : 0 ≤ ‖x‖ + x 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  unfold pointLift
  split
  next h =>
    have hz' : x 2 = -‖x‖ := by linarith
    have hx₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have hx₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    rw [spin_bloch, Real.sq_sqrt hx]
    ext i
    fin_cases i <;> simp [hx₀, hx₁, hz']
  next h =>
    let a := Real.sqrt ((‖x‖ + x 2) / 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (half_pos (hz.lt_of_ne (Ne.symm h)))
    have ha₂ : a ^ 2 = (‖x‖ + x 2) / 2 := Real.sq_sqrt (by linarith)
    have hb : (x 0 / (2 * a)) ^ 2 + (x 1 / (2 * a)) ^ 2 = (‖x‖ - x 2) / 2 := by
      rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity), mul_pow, ha₂]
      linarith
    change blochPoint (spin a (x 0 / (2 * a)) (x 1 / (2 * a))) = x
    rw [spin_bloch, hb, ha₂, mul_div_cancel₀ _ (show 2 * a ≠ 0 by positivity),
      mul_div_cancel₀ _ (show 2 * a ≠ 0 by positivity)]
    ext i
    fin_cases i <;> simp
    ring

/-- Realizacja każdego rzeczywistego wektora przez konkretną parę Ziarna. -/
theorem pointLift_spec (x : Space) :
    normSq (pointLift x) = ‖x‖ ∧ blochHiggs (pointLift x) = pauli x := by
  rw [← blochPoint_norm, ← pauli_blochPoint, pointLift_rightInverse]
  exact ⟨rfl, rfl⟩

/-- Jednostkowa para Ziarna dla dowolnego kierunku niezerowego punktu. -/
theorem hedgehog_unit_seed {x : Space} (hx : x ≠ 0) :
    ∃ u : SeedPair, normSq u = 1 ∧ hedgehog x = bpsH ‖x‖ • blochHiggs u := by
  have ht := pointLift_spec (‖x‖⁻¹ • x)
  refine ⟨pointLift (‖x‖⁻¹ • x), ?_, ?_⟩
  · rw [ht.1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · rw [ht.2, map_smul, smul_smul, hedgehog_radial, div_eq_mul_inv]

/-- Reprezentant pola o pełnej amplitudzie, także dla `x = 0`. -/
def hedgehogSeed (x : Space) : SeedPair := pointLift (higgsCoeff (‖x‖ ^ 2) • x)

/-- Macierz jeża jest dokładnie polem `blochHiggs` konkretnego Ziarna. -/
theorem hedgehogSeed_spec (x : Space) :
    normSq (hedgehogSeed x) = bpsH ‖x‖ ∧ blochHiggs (hedgehogSeed x) = hedgehog x := by
  rw [hedgehogSeed, hedgehog_as_pauli, ← higgs_vector_norm x]
  exact pointLift_spec _

/-- Wszystkie reprezentanty punktu są dokładnie orbitą wspólnej fazy. -/
theorem hedgehog_fiber (x : Space) (v : SeedPair) :
    blochHiggs v = hedgehog x ↔ ∃ χ : ℝ, v = rot χ • hedgehogSeed x := by
  rw [← (hedgehogSeed_spec x).2, eq_comm, blochHiggs_eq_iff_hopf_phase]

/-- Wartość własna na spinorze reprezentującym pole. -/
theorem hedgehog_eigen_seed (x : Space) :
    spinorAct (hedgehog x) (hedgehogSeed x) = (bpsH ‖x‖ : ℂ) • hedgehogSeed x := by
  rw [← (hedgehogSeed_spec x).2, blochHiggs_eigen_seed, (hedgehogSeed_spec x).1]

/-- Tożsamość dla potencjału w reprezentacji dołączonej z modułu selekcji Higgsa.
Sam profil BPS wysyca równania sektora o zerowym sprzężeniu potencjału. -/
theorem hedgehog_adjoint_potential (x : Space) (lam v : ℝ) :
    (lam / 4) * ((1 / 2 : ℝ) * (Matrix.trace (hedgehog x * hedgehog x)).re - v ^ 2) ^ 2 =
      (lam / 4) * (bpsH ‖x‖ ^ 2 - v ^ 2) ^ 2 := by
  rw [← (hedgehogSeed_spec x).2, Higgs.adjoint, (hedgehogSeed_spec x).1]

end SeedCore.L5_BPSHedgehog
end

/-!
## Lokalizacja z rzeczywistą miarą objętości na ℝ³

W normalizacji całkowitej energii równej jeden gęstość względem
`d³x` wynosi `ρ(‖x‖)/(4π)`. Czynnik powierzchni jednostkowej sfery
odtwarzamy z miary kuli euklidesowej w Mathlib.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSHedgehog
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail

open Filter Topology MeasureTheory Real
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Znormalizowana gęstość względem miary Lebesgue’a w trzech wymiarach. -/
def density3D (x : Space) : ℝ := volumeDensity ‖x‖ / (4 * π)

/-- Dokładna wartość maksymalna w jednostkach całkowitej masy równej jeden. -/
theorem density3D_zero : density3D 0 = 1 / (12 * π) := by
  rw [density3D, norm_zero, volumeDensity_zero]
  ring

/-- Znormalizowana gęstość ma jedyne maksimum w środku i jest wszędzie dodatnia. -/
theorem density3D_center_max {x : Space} (hx : x ≠ 0) :
    0 < density3D x ∧ density3D x < density3D 0 := by
  rw [density3D, density3D, norm_zero]
  exact ⟨div_pos (volumeDensity_bounds _).1 (by positivity),
    div_lt_div_of_pos_right (volumeDensity_lt_center (norm_ne_zero_iff.mpr hx)) (by positivity)⟩

/-- Regularność w zmiennych kartezjańskich obejmuje również środek kuli. -/
theorem density3D_analytic (x : Space) : AnalyticAt ℝ density3D x := by
  have hs := space_norm_sq_analytic x
  have hf := higgsCoeff_space_analytic x
  have hg := (gaugeCoeff_analytic (sq_nonneg ‖x‖)).fun_comp
    (f := fun y : Space => ‖y‖ ^ 2) hs
  have hw : AnalyticAt ℝ (fun y : Space => regularW ‖y‖) x :=
    ((series_analytic 1 (‖x‖ ^ 2)).fun_comp (f := fun y : Space => ‖y‖ ^ 2) hs).inv
      (series_pos 1 (sq_nonneg ‖x‖)).ne'
  have hd : AnalyticAt ℝ (fun y : Space => higgsSlope ‖y‖) x :=
    hg.mul (analyticAt_const.add hw)
  have he : AnalyticAt ℝ (fun y : Space => volumeDensity ‖y‖) x :=
    (hd.pow 2).add (analyticAt_const.mul ((hw.mul hf).pow 2))
  exact he.fun_div analyticAt_const (show 4 * π ≠ 0 by positivity)

/-- Całkowalność gęstości w całej przestrzeni, wyprowadzona z całkowalności radialnej. -/
theorem density3D_integrable : Integrable density3D := by
  unfold density3D
  rw [integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun r => volumeDensity r / (4 * π))]
  have hi : IntegrableOn (fun r => radialEnergy r / (4 * π)) (Set.Ioi 0) :=
    Integrable.div_const radialEnergy_integrable _
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro r _
  simp [Space, radialEnergy_factor, smul_eq_mul, mul_div_assoc]

/-- Całkowanie sferyczne z dokładnym czynnikiem `4π` dla normy euklidesowej. -/
theorem integral_radial_3D (f : ℝ → ℝ) :
    (∫ x : Space, f ‖x‖) = 4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  have hb : (volume : Measure Space).real (Metric.ball 0 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  have hd : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [integral_fun_norm_addHaar (volume : Measure Space) f, hd, hb]
  norm_num [smul_eq_mul, nsmul_eq_mul]
  ring

/-- Dla każdego mierzalnego zbioru promieni całka 3D zgadza się z całką 31B. -/
theorem density3D_shell {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in {x : Space | ‖x‖ ∈ s}, density3D x) =
      ∫ r in Set.Ioi (0 : ℝ) ∩ s, radialEnergy r := by
  let f : ℝ → ℝ := fun r => volumeDensity r / (4 * π)
  have hx : {x : Space | ‖x‖ ∈ s}.indicator density3D = fun x => s.indicator f ‖x‖ := by
    funext x
    by_cases h : ‖x‖ ∈ s <;> simp [h, f, density3D, Set.indicator]
  have hr : (fun r : ℝ => r ^ 2 * s.indicator f r) =
      fun r => s.indicator radialEnergy r / (4 * π) := by
    funext r
    by_cases h : r ∈ s <;> simp [h, f, Set.indicator, radialEnergy_factor, mul_div_assoc]
  have hm : MeasurableSet {x : Space | ‖x‖ ∈ s} := measurable_norm hs
  rw [← integral_indicator hm, hx, integral_radial_3D, hr, integral_div, setIntegral_indicator hs,
    mul_div_cancel₀ _ (show 4 * π ≠ 0 by positivity)]

/-- Całka objętościowa całej przestrzeni jest równa jedności. -/
theorem density3D_total : (∫ x : Space, density3D x) = 1 := by
  simpa [total_energy] using (density3D_shell MeasurableSet.univ)

/-- Dokładna energia w otwartej kuli euklidesowej. -/
theorem density3D_ball {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, density3D x) = bpsBoundary R := by
  have hs : Metric.ball (0 : Space) R = {x : Space | ‖x‖ ∈ Set.Iio R} := by
    ext x
    simp [Metric.mem_ball]
  rw [hs, density3D_shell measurableSet_Iio, Set.Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR, core_energy hR]

/-- Dokładna energia w domkniętej kuli euklidesowej. -/
theorem density3D_closedBall {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.closedBall (0 : Space) R, density3D x) = bpsBoundary R := by
  have hs : Metric.closedBall (0 : Space) R = {x : Space | ‖x‖ ∈ Set.Iic R} := by
    ext x
    simp [Metric.mem_closedBall]
  rw [hs, density3D_shell measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hR, core_energy hR]

/-- Całka po zewnętrzu kuli. -/
theorem density3D_exterior {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in {x : Space | R < ‖x‖}, density3D x) = 1 - bpsBoundary R := by
  change (∫ x in {x : Space | ‖x‖ ∈ Set.Ioi R}, density3D x) = _
  rw [density3D_shell measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hR, exterior_energy hR]

/-- Lokalizacja wyrażona bezpośrednio całkami trójwymiarowymi. -/
theorem localization_3D {ε R : ℝ} (hε : 0 < ε) (hR : localizationRadius ε ≤ R) :
    1 - ε ≤ (∫ x in Metric.ball (0 : Space) R, density3D x) ∧
    (∫ x in {x : Space | R < ‖x‖}, density3D x) ≤ ε := by
  have hp := (localizationRadius_pos hε).le.trans hR
  have ht := quantitative_localization hε hR
  rw [core_energy hp, exterior_energy hp] at ht
  rw [density3D_ball hp, density3D_exterior hp]
  exact ht

/-- Asymptotyka ogona energii w przestrzeni euklidesowej. -/
theorem exterior_3D_limit :
    Tendsto (fun R : ℝ => R * (∫ x in {x : Space | R < ‖x‖}, density3D x))
      atTop (𝓝 1) := by
  refine boundary_tail_limit.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [density3D_exterior hR]

end SeedCore.L5_BPSHedgehog
end

namespace SeedCore.L5_BPSHedgehog

/-! ## Audyt zależności -/

#print axioms Space
#print axioms pauli
#print axioms pauli_apply
#print axioms pauli_hermOf
#print axioms pauli_explicit
#print axioms pauli_hermitian
#print axioms pauli_traceless
#print axioms space_norm_sq
#print axioms pauli_sq
#print axioms pauli_norm
#print axioms physicalNorm
#print axioms pauli_physicalNorm
#print axioms hedgehog
#print axioms hedgehog_zero
#print axioms hedgehog_radial
#print axioms hedgehog_as_pauli
#print axioms hedgehog_hermitian
#print axioms hedgehog_traceless
#print axioms higgs_vector_norm
#print axioms hedgehog_sq
#print axioms hedgehog_norm
#print axioms hedgehog_physicalNorm
#print axioms hedgehog_eq_zero_iff
#print axioms hedgehog_norm_at_infty
#print axioms hedgehog_physicalNorm_at_infty
#print axioms space_norm_sq_analytic
#print axioms higgsCoeff_space_analytic
#print axioms hedgehog_analytic
#print axioms hedgehog_continuous
#print axioms hedgehog_tendsto_zero
#print axioms hedgehog_fderiv_zero
#print axioms hedgehog_on_ray
#print axioms hedgehog_direction
#print axioms hedgehog_on_ray_limit
#print axioms blochPoint
#print axioms pauli_blochPoint
#print axioms blochPoint_norm
#print axioms hedgehog_bloch_ray
#print axioms hedgehog_bloch_limit
#print axioms spin
#print axioms spin_bloch
#print axioms pointLift
#print axioms pointLift_rightInverse
#print axioms pointLift_spec
#print axioms hedgehog_unit_seed
#print axioms hedgehogSeed
#print axioms hedgehogSeed_spec
#print axioms hedgehog_fiber
#print axioms hedgehog_eigen_seed
#print axioms hedgehog_adjoint_potential
#print axioms density3D
#print axioms density3D_zero
#print axioms density3D_center_max
#print axioms density3D_analytic
#print axioms density3D_integrable
#print axioms integral_radial_3D
#print axioms density3D_shell
#print axioms density3D_total
#print axioms density3D_ball
#print axioms density3D_closedBall
#print axioms density3D_exterior
#print axioms localization_3D
#print axioms exterior_3D_limit

end SeedCore.L5_BPSHedgehog
