import SeedCore.L5_BPSHedgehog
import SeedCore.L5_BPSProfiles
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NoncommRing

/-!
# Koneksja jeża i równanie Bogomolnego w trzech wymiarach

Współrzędne w bazie Pauliego zapisujemy jako wektory euklidesowe.
Wybieramy antyhermitowskie generatory `i σ/2`. Temu wyborowi odpowiadają
`Aᵢ = G(‖x‖²) (x × eᵢ)`, `DᵢΦ = ∂ᵢΦ - Aᵢ × Φ` oraz
`Fᵢⱼ = ∂ᵢ Aⱼ - ∂ⱼ Aᵢ - Aᵢ × Aⱼ`. Znak jest ustalony przez komutator
macierzy, co sprawdza następny moduł. Pochodne są rzeczywistymi pochodnymi
Frécheta obliczonymi na wektorach bazy.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSConnection
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog

open scoped RealInnerProductSpace
open SeedCore.L5_UnifiedEYMHPlebanski

/-! ### Geometria euklidesowa i pochodne -/

/-- Wektor bazy kartezjańskiej. -/
def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- Następna oś w dodatniej orientacji przestrzennej. -/
def cyclicNext : Fin 3 → Fin 3 := ![1, 2, 0]

/-- Poprzednia oś w tej samej orientacji. -/
def cyclicPrev : Fin 3 → Fin 3 := ![2, 0, 1]

/-- Iloczyn wektorowy we współrzędnych przestrzennych SEED. -/
def adjCross (x y : Space) : Space :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Operator liniowy `x ↦ x × eᵢ`. -/
def crossAxis (i : Fin 3) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => adjCross x (axis i)
      map_add' := by
        intro x y
        ext j
        fin_cases j <;> simp [adjCross] <;> ring
      map_smul' := by
        intro c x
        ext j
        fin_cases j <;> simp [adjCross] <;> ring }

/-- Wartość operatora liniowego w punkcie. -/
theorem crossAxis_apply (i : Fin 3) (x : Space) :
    crossAxis i x = adjCross x (axis i) := rfl

/-- Pochodna wzdłuż `i`-tej osi, zdefiniowana bez dyskretyzacji. -/
def axisDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : Space → E) (x : Space) : E :=
  fderiv ℝ f x (axis i)

/-- Pochodna mapy liniowej mnożonej przez funkcję kwadratu normy. -/
theorem radial_linear_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Space →L[ℝ] E) (x : Space) (i : Fin 3) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (‖x‖ ^ 2)) :
    axisDeriv i (fun y => f (‖y‖ ^ 2) • L y) x =
      f (‖x‖ ^ 2) • L (axis i) + (2 * deriv f (‖x‖ ^ 2) * x i) • L x := by
  have hd := hf.hasDerivAt.comp_hasFDerivAt x (f := fun y : Space => ‖y‖ ^ 2)
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h := hd.fun_smul (L.hasFDerivAt (x := x))
  simp only [Function.comp_apply] at h
  unfold axisDeriv
  rw [h.fderiv]
  simp [axis, EuclideanSpace.inner_single_right, two_smul]
  congr 2
  ring

/-! ### Wektorowa postać koneksji, krzywizny i gradientu -/

/-- Pole Higgsa przed zastosowaniem macierzy Pauliego. -/
def higgsVector (x : Space) : Space := higgsCoeff (‖x‖ ^ 2) • x

/-- Współczynniki antyhermitowskiej koneksji w regularnym cechowaniu jeża. -/
def connectionVector (i : Fin 3) (x : Space) : Space :=
  gaugeCoeff (‖x‖ ^ 2) • crossAxis i x

/-- Wektor Higgsa jest analityczny na całej przestrzeni. -/
theorem higgsVector_analytic (x : Space) : AnalyticAt ℝ higgsVector x :=
  (higgsCoeff_space_analytic x).fun_smul analyticAt_id

/-- Koneksja jest analityczna także w początku. -/
theorem connectionVector_analytic (i : Fin 3) (x : Space) :
    AnalyticAt ℝ (connectionVector i) x :=
  ((gaugeCoeff_analytic (sq_nonneg ‖x‖)).fun_comp
    (f := fun y : Space => ‖y‖ ^ 2) (space_norm_sq_analytic x)).fun_smul
      ((crossAxis i).analyticAt x)

/-- Trójwymiarowy wzór z profilem `W` poza początkiem. -/
theorem connectionVector_radial (i : Fin 3) {x : Space} (hx : x ≠ 0) :
    connectionVector i x = ((1 - bpsW ‖x‖) / ‖x‖ ^ 2) • adjCross x (axis i) := by
  have h := norm_ne_zero_iff.mpr hx
  rw [connectionVector, crossAxis_apply, ← regularW_eq h, regularW_factor,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]

/-- W centrum koneksja znika. -/
theorem connectionVector_zero (i : Fin 3) : connectionVector i 0 = 0 := by
  simp [connectionVector]

/-- Pochodna składowej Higgsa w dowolnym miejscu. -/
theorem higgsVector_deriv (i : Fin 3) (x : Space) :
    axisDeriv i higgsVector x =
      higgsCoeff (‖x‖ ^ 2) • axis i + (2 * deriv higgsCoeff (‖x‖ ^ 2) * x i) • x :=
  radial_linear_derivative (ContinuousLinearMap.id ℝ Space) x i
    (higgsCoeff_analytic (sq_nonneg ‖x‖)).differentiableAt

/-- Pochodna każdej składowej koneksji w dowolnym miejscu. -/
theorem connectionVector_deriv (i j : Fin 3) (x : Space) :
    axisDeriv i (connectionVector j) x =
      gaugeCoeff (‖x‖ ^ 2) • adjCross (axis i) (axis j) +
      (2 * deriv gaugeCoeff (‖x‖ ^ 2) * x i) • adjCross x (axis j) :=
  radial_linear_derivative (crossAxis j) x i
    (gaugeCoeff_analytic (sq_nonneg ‖x‖)).differentiableAt

/-- Gradient kowariantny w reprezentacji dołączonej. -/
def covariantVector (i : Fin 3) (x : Space) : Space :=
  axisDeriv i higgsVector x - adjCross (connectionVector i x) (higgsVector x)

/-- Krzywizna obliczona z koneksji i jej pochodnych. -/
def curvatureVector (i j : Fin 3) (x : Space) : Space :=
  axisDeriv i (connectionVector j) x - axisDeriv j (connectionVector i) x -
    adjCross (connectionVector i x) (connectionVector j x)

/-- Pole magnetyczne, z porządkiem cyklicznym `B₁ = F₂₃`. -/
def magneticVector (i : Fin 3) (x : Space) : Space :=
  curvatureVector (cyclicNext i) (cyclicPrev i) x

/-- Wspólna postać tensorowa obu stron równania Bogomolnego. -/
def radialTensor (a b : ℝ) (i : Fin 3) (x : Space) : Space :=
  a • axis i + (b * x i) • x

/-! ### Obliczenia algebraiczne bez założeń o symetrii pochodnych -/

/-- Redukcja gradientu do składowych stycznych i radialnych. -/
private theorem gradient_algebra (f g d : ℝ) (i : Fin 3) (x : Space) :
    (f • axis i + (2 * d * x i) • x) - adjCross (g • adjCross x (axis i)) (f • x) =
      radialTensor ((1 - ‖x‖ ^ 2 * g) * f) (2 * d + g * f) i x := by
  rw [space_norm_sq]
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [radialTensor, adjCross, axis, EuclideanSpace.single] <;> ring

/-- Redukcja rotacji i komutatora koneksji, ze znakiem ustalonym przez kolejność osi. -/
private theorem curvature_algebra (g d : ℝ) (i : Fin 3) (x : Space) :
    let j := cyclicNext i
    let k := cyclicPrev i
    (g • adjCross (axis j) (axis k) + (2 * d * x j) • adjCross x (axis k)) -
      (g • adjCross (axis k) (axis j) + (2 * d * x k) • adjCross x (axis j)) -
      adjCross (g • adjCross x (axis j)) (g • adjCross x (axis k)) =
        radialTensor (2 * g + 2 * ‖x‖ ^ 2 * d) (-(2 * d + g ^ 2)) i x := by
  intro j k
  rw [space_norm_sq]
  dsimp only [j, k]
  ext l
  fin_cases i <;> fin_cases l <;>
    simp [radialTensor, adjCross, cyclicNext, cyclicPrev, axis,
      EuclideanSpace.single] <;> ring

/-- Jawna pochodna kowariantna. -/
theorem covariantVector_tensor (i : Fin 3) (x : Space) :
    covariantVector i x = radialTensor (transverse ‖x‖) (longitudinal ‖x‖) i x := by
  rw [covariantVector, higgsVector_deriv, connectionVector, crossAxis_apply, higgsVector,
    gradient_algebra, ← regularW_factor, sub_sub_cancel]
  rfl

/-- Jawne pole magnetyczne z krzywizny. -/
theorem magneticVector_tensor (i : Fin 3) (x : Space) :
    magneticVector i x = radialTensor (transverse ‖x‖) (longitudinal ‖x‖) i x := by
  rw [magneticVector, curvatureVector, connectionVector_deriv, connectionVector_deriv,
    connectionVector, connectionVector, crossAxis_apply, crossAxis_apply]
  have h := curvature_algebra (gaugeCoeff (‖x‖ ^ 2)) (deriv gaugeCoeff (‖x‖ ^ 2)) i x
  dsimp only at h
  rw [h, gaugeCoeff_ode (norm_nonneg x), ← longitudinal_eq (norm_nonneg x)]
  rfl

/-- Rzeczywiste trójwymiarowe równanie Bogomolnego we współrzędnych, bez wyłączenia zera. -/
theorem bogomolny_vector (i : Fin 3) (x : Space) :
    magneticVector i x = covariantVector i x := by
  rw [magneticVector_tensor, covariantVector_tensor]

/-- Wartość pola magnetycznego w środku, gdzie sama koneksja znika. -/
theorem magneticVector_zero (i : Fin 3) : magneticVector i 0 = (1 / 3 : ℝ) • axis i := by
  simp [magneticVector_tensor, radialTensor, transverse, regularW_zero, higgsCoeff_zero]

/-- Suma kwadratów trzech kolumn tensora o dwóch równych wartościach własnych. -/
theorem radialTensor_norm_sq (a b : ℝ) (x : Space) :
    ∑ i : Fin 3, ‖radialTensor a b i x‖ ^ 2 = 2 * a ^ 2 + (a + b * ‖x‖ ^ 2) ^ 2 := by
  rw [Fin.sum_univ_three, space_norm_sq, space_norm_sq, space_norm_sq, space_norm_sq]
  simp [radialTensor, axis, EuclideanSpace.single]
  ring

/-- Odzyskanie gęstości objętościowej z normy trójwymiarowego gradientu. -/
theorem covariantVector_norm_sq (x : Space) :
    ∑ i : Fin 3, ‖covariantVector i x‖ ^ 2 = volumeDensity ‖x‖ := by
  simp only [covariantVector_tensor]
  rw [radialTensor_norm_sq, longitudinal_radial (norm_nonneg x), volumeDensity, transverse, add_comm]

end SeedCore.L5_BPSConnection
end

/-!
## Macierzowe równanie Bogomolnego i energia w ℝ³

Przyjmujemy `Aᵢ = (i/2) aᵢ · σ` i hermitowskie `Φ`.
Wtedy `DᵢΦ = ∂ᵢΦ + [Aᵢ,Φ]`, `Fⱼₖ = ∂ⱼAₖ - ∂ₖAⱼ + [Aⱼ,Aₖ]`,
a pole magnetyczne w tej samej bazie hermitowskiej to `Bᵢ = -2i Fⱼₖ`
dla cyklicznej trójki `i,j,k`. Normalizacja energii to `4π v/g`
z modułu całkowego 31B. W tym sektorze `λ = 0`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSConnection
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog

open Matrix MeasureTheory Real Filter Topology
open scoped Matrix.Norms.L2Operator
open SeedCore.L0_SpinorLorentz
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-! ### Generatory i komutatory -/

/-- Antyhermitowski generator w konwencji `i σ/2`. -/
def generator : Space →L[ℝ] Mat2 := (Complex.I / 2) • pauli

/-- Jawna normalizacja generatora. -/
theorem generator_apply (x : Space) : generator x = (Complex.I / 2) • pauli x := rfl

/-- Powrót z bazy antyhermitowskiej do hermitowskiej. -/
theorem generator_to_pauli (x : Space) : (-2 * Complex.I) • generator x = pauli x := by
  have hc : (-2 * Complex.I) * (Complex.I / 2) = 1 := by
    linear_combination -Complex.I_sq
  rw [generator_apply, smul_smul, hc, one_smul]

/-- Orientacja bazy SEED daje dokładnie komutator `2i (x × y) · σ`. -/
theorem pauli_commutator (x y : Space) :
    pauli x * pauli y - pauli y * pauli x = (2 * Complex.I) • pauli (adjCross x y) := by
  rw [pauli_explicit, pauli_explicit, pauli_explicit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [adjCross] <;> ring

/-- Działanie generatora na polu Higgsa ma znak minus w iloczynie wektorowym. -/
theorem generator_pauli_commutator (x y : Space) :
    generator x * pauli y - pauli y * generator x = -pauli (adjCross x y) := by
  have hc : Complex.I / 2 * (2 * Complex.I) = -1 := by linear_combination Complex.I_sq
  rw [generator_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, pauli_commutator,
    smul_smul, hc, neg_one_smul]

/-- Ten sam znak dla komutatora dwóch generatorów. -/
theorem generator_commutator (x y : Space) :
    generator x * generator y - generator y * generator x = -generator (adjCross x y) := by
  rw [generator_apply y, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    generator_pauli_commutator, generator_apply, smul_neg]

/-- Pochodna przestrzenna przechodzi przez liniową reprezentację. -/
theorem axisDeriv_comp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Space →L[ℝ] E) (i : Fin 3) {f : Space → Space} {x : Space}
    (hf : DifferentiableAt ℝ f x) :
    axisDeriv i (fun y => L (f y)) x = L (axisDeriv i f x) := by
  have hh := (L.hasFDerivAt (x := f x)).comp x hf.hasFDerivAt
  change fderiv ℝ (L ∘ f) x (axis i) = _
  rw [hh.fderiv]
  rfl

/-! ### Koneksja SU(2) i równanie pierwszego rzędu -/

/-- Macierz zespolona koneksji w przekroju przestrzennym. -/
def connection (i : Fin 3) (x : Space) : Mat2 := generator (connectionVector i x)

/-- Macierze koneksji są antyhermitowskie i bezśladowe. -/
theorem connection_su2 (i : Fin 3) (x : Space) :
    (connection i x)ᴴ = -connection i x ∧ Matrix.trace (connection i x) = 0 := by
  rw [connection, generator_apply, Matrix.conjTranspose_smul, pauli_hermitian,
    Matrix.trace_smul, pauli_traceless]
  simp [neg_div]

/-- Analityczność wszystkich składowych koneksji także w zerze. -/
theorem connection_analytic (i : Fin 3) (x : Space) : AnalyticAt ℝ (connection i) x :=
  (generator.analyticAt (connectionVector i x)).fun_comp
    (f := connectionVector i) (connectionVector_analytic i x)

/-- Koneksja w środku monopola. -/
theorem connection_zero (i : Fin 3) : connection i 0 = 0 := by
  rw [connection, connectionVector_zero, map_zero]

/-- Gradient kowariantny obliczony na rzeczywistych macierzach. -/
def covariantHiggs (i : Fin 3) (x : Space) : Mat2 :=
  axisDeriv i hedgehog x + (connection i x * hedgehog x - hedgehog x * connection i x)

/-- Krzywizna koneksji z pełnym komutatorem. -/
def curvature (i j : Fin 3) (x : Space) : Mat2 :=
  axisDeriv i (connection j) x - axisDeriv j (connection i) x +
    (connection i x * connection j x - connection j x * connection i x)

/-- Magnetyczna część tensora pola w hermitowskiej bazie Higgsa. -/
def magneticField (i : Fin 3) (x : Space) : Mat2 :=
  (-2 * Complex.I) • curvature (cyclicNext i) (cyclicPrev i) x

/-- Zgodność macierzy Higgsa z wektorową reprezentacją pola. -/
theorem hedgehog_pauli_vector : hedgehog = fun x => pauli (higgsVector x) :=
  funext hedgehog_as_pauli

/-- Gradient z macierzy i pochodnych Frécheta zgadza się z obliczeniem wektorowym. -/
theorem covariantHiggs_eq (i : Fin 3) (x : Space) :
    covariantHiggs i x = pauli (covariantVector i x) := by
  have hd : axisDeriv i hedgehog x = pauli (axisDeriv i higgsVector x) := by
    rw [hedgehog_pauli_vector]
    exact axisDeriv_comp_linear pauli i (higgsVector_analytic x).differentiableAt
  rw [covariantHiggs, hd, hedgehog_as_pauli, connection, generator_pauli_commutator,
    covariantVector, map_sub, sub_eq_add_neg]
  rfl

/-- Krzywizna macierzowa jest generatorem krzywizny wektorowej. -/
theorem curvature_eq (i j : Fin 3) (x : Space) :
    curvature i j x = generator (curvatureVector i j x) := by
  have hd (p q : Fin 3) :
      axisDeriv p (connection q) x = generator (axisDeriv p (connectionVector q) x) :=
    axisDeriv_comp_linear generator p (connectionVector_analytic q x).differentiableAt
  rw [curvature, hd, hd, connection, connection, generator_commutator,
    curvatureVector, map_sub, map_sub, sub_eq_add_neg, sub_eq_add_neg]

/-- Pole magnetyczne w bazie Pauliego. -/
theorem magneticField_eq (i : Fin 3) (x : Space) :
    magneticField i x = pauli (magneticVector i x) := by
  rw [magneticField, curvature_eq, generator_to_pauli]
  rfl

/-- Pełne macierzowe równanie Bogomolnego na całej przestrzeni euklidesowej. -/
theorem bogomolny_3D (i : Fin 3) (x : Space) :
    magneticField i x = covariantHiggs i x := by
  rw [magneticField_eq, covariantHiggs_eq, bogomolny_vector]

/-- Nieosobliwa wartość pola magnetycznego na osi bazy w środku monopola. -/
theorem magneticField_zero (i : Fin 3) :
    magneticField i 0 = (1 / 3 : ℝ) • pauli (axis i) := by
  rw [magneticField_eq, magneticVector_zero, map_smul]

/-! ### Energia i lokalizacja rzeczywistych pól macierzowych -/

/-- Energia bez czynnika normalizacyjnego, obliczona wprost z pola magnetycznego
i gradientu kowariantnego. Potencjał w granicy BPS jest zerowy. -/
def fieldDensity (x : Space) : ℝ :=
  (1 / 2) * ∑ i : Fin 3,
    (physicalNorm (magneticField i x) ^ 2 + physicalNorm (covariantHiggs i x) ^ 2)

/-- Identyczność z radialną gęstością po zdjęciu jakobianu. -/
theorem fieldDensity_eq (x : Space) : fieldDensity x = volumeDensity ‖x‖ := by
  simp only [fieldDensity, bogomolny_3D, covariantHiggs_eq, pauli_physicalNorm,
    Finset.sum_add_distrib, covariantVector_norm_sq]
  ring

/-- Dokładne przejście od gęstości pola do integrandu 31B. -/
theorem fieldDensity_to_radial (x : Space) :
    ‖x‖ ^ 2 * fieldDensity x = radialEnergy ‖x‖ := by
  rw [fieldDensity_eq, radialEnergy_factor]

/-- Gęstość objętościowa w jednostkach, w których masa BPS wynosi jeden. -/
def fieldMass (x : Space) : ℝ := fieldDensity x / (4 * π)

/-- Identyfikacja użyta do całkowania po kulach. -/
theorem fieldMass_eq : fieldMass = density3D := by
  ext x
  rw [fieldMass, fieldDensity_eq, density3D]

/-- Całkowalność i dokładna masa konfiguracji w trzech wymiarach. -/
theorem fieldMass_total : Integrable fieldMass ∧ (∫ x : Space, fieldMass x) = 1 := by
  rw [fieldMass_eq]
  exact ⟨density3D_integrable, density3D_total⟩

/-- Energia konfiguracji wewnątrz kuli jest dokładnie członem brzegowym Bogomolnego. -/
theorem fieldMass_ball {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, fieldMass x) = bpsBoundary R := by
  rw [fieldMass_eq, density3D_ball hR]

/-- Jawna lokalizacja energii rzeczywistych pól macierzowych. -/
theorem fieldMass_localization {ε R : ℝ} (hε : 0 < ε) (hR : localizationRadius ε ≤ R) :
    1 - ε ≤ (∫ x in Metric.ball (0 : Space) R, fieldMass x) ∧
    (∫ x in {x : Space | R < ‖x‖}, fieldMass x) ≤ ε := by
  rw [fieldMass_eq]
  exact localization_3D hε hR

/-- Bezpośrednie sprawdzenie normalizacji na macierzach pola w centrum. -/
theorem fieldMass_zero : fieldMass 0 = 1 / (12 * Real.pi) := by
  rw [fieldMass, fieldDensity_eq, norm_zero, normalized_density_zero]

end SeedCore.L5_BPSConnection
end

/-!
## Statyczne równania Yanga–Millsa–Higgsa drugiego rzędu

W antyhermitowskiej bazie piszemy `Y = (i/2) Φ`. Równanie Bogomolnego
ma wówczas postać `Fⱼₖ = DᵢY` dla cyklicznej trójki. Z symetrii drugiej
pochodnej rzeczywistej i algebry macierzy wynikają tożsamość Bianchiego
oraz oba statyczne równania pola w granicy płaskiej bez potencjału.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSConnection
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog

open scoped Matrix.Norms.L2Operator
open SeedCore.L0_SpinorLorentz

/-! ### Reguły różniczkowania w rzeczywistej bazie przestrzennej -/

/-- Różniczkowalność pochodnej pola analitycznego. -/
private theorem axisDeriv_diff (i : Fin 3) {f : Space → Mat2} {x : Space}
    (hf : AnalyticAt ℝ f x) : DifferentiableAt ℝ (axisDeriv i f) x :=
  hf.fderiv.differentiableAt.clm_apply (differentiableAt_const (axis i))

/-- Obliczenie pochodnej mieszanej przez drugą pochodną Frécheta. -/
private theorem axisDeriv_second (i j : Fin 3) {f : Space → Mat2} {x : Space}
    (hf : AnalyticAt ℝ f x) :
    axisDeriv i (axisDeriv j f) x = fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
  unfold axisDeriv
  rw [fderiv_clm_apply hf.fderiv.differentiableAt (differentiableAt_const (axis j))]
  simp

/-- Symetria pochodnych w zmiennych kartezjańskich. -/
theorem axisDeriv_comm (i j : Fin 3) {f : Space → Mat2} {x : Space}
    (hf : AnalyticAt ℝ f x) :
    axisDeriv i (axisDeriv j f) x = axisDeriv j (axisDeriv i f) x := by
  rw [axisDeriv_second i j hf, axisDeriv_second j i hf]
  exact hf.contDiffAt.isSymmSndFDerivAt_of_omega (axis i) (axis j)

/-- Reguła sumy dla pochodnej kierunkowej macierzy. -/
private theorem axisDeriv_add (i : Fin 3) {f g : Space → Mat2} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    axisDeriv i (fun y => f y + g y) x = axisDeriv i f x + axisDeriv i g x := by
  unfold axisDeriv
  rw [fderiv_fun_add hf hg]
  rfl

/-- Reguła różnicy. -/
private theorem axisDeriv_sub (i : Fin 3) {f g : Space → Mat2} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    axisDeriv i (fun y => f y - g y) x = axisDeriv i f x - axisDeriv i g x := by
  unfold axisDeriv
  rw [fderiv_fun_sub hf hg]
  rfl

/-- Reguła Leibniza zachowująca kolejność mnożenia macierzy. -/
private theorem axisDeriv_mul (i : Fin 3) {f g : Space → Mat2} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    axisDeriv i (fun y => f y * g y) x = f x * axisDeriv i g x + axisDeriv i f x * g x := by
  unfold axisDeriv
  rw [fderiv_fun_mul' hf hg]
  rfl

/-- Pochodna komutatora macierzy. -/
private theorem axisDeriv_bracket (i : Fin 3) {f g : Space → Mat2} {x : Space}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    axisDeriv i (fun y => f y * g y - g y * f y) x =
      (f x * axisDeriv i g x + axisDeriv i f x * g x) -
      (g x * axisDeriv i f x + axisDeriv i g x * f x) := by
  rw [axisDeriv_sub i (hf.fun_mul hg).differentiableAt (hg.fun_mul hf).differentiableAt,
    axisDeriv_mul i hf.differentiableAt hg.differentiableAt,
    axisDeriv_mul i hg.differentiableAt hf.differentiableAt]

/-! ### Koneksja na polach macierzowych -/

/-- Kowariantna pochodna dowolnego pola macierzowego w reprezentacji dołączonej. -/
def gaugeDeriv (i : Fin 3) (f : Space → Mat2) (x : Space) : Mat2 :=
  axisDeriv i f x + (connection i x * f x - f x * connection i x)

/-- Zwykła pochodna krzywizny wyrażona przez pierwsze i drugie pochodne koneksji. -/
private theorem curvature_deriv (i j k : Fin 3) (x : Space) :
    axisDeriv i (curvature j k) x =
      (axisDeriv i (axisDeriv j (connection k)) x - axisDeriv i (axisDeriv k (connection j)) x) +
      ((connection j x * axisDeriv i (connection k) x + axisDeriv i (connection j) x * connection k x) -
       (connection k x * axisDeriv i (connection j) x + axisDeriv i (connection k) x * connection j x)) := by
  have hj := connection_analytic j x
  have hk := connection_analytic k x
  have h₁ := axisDeriv_diff j hk
  have h₂ := axisDeriv_diff k hj
  unfold curvature
  rw [axisDeriv_add i (h₁.fun_sub h₂) ((hj.fun_mul hk).fun_sub (hk.fun_mul hj)).differentiableAt,
    axisDeriv_sub i h₁ h₂, axisDeriv_bracket i hj hk]

/-- Tożsamość Bianchiego z rzeczywistymi pochodnymi, włącznie z początkiem. -/
theorem bianchi_3D (i j k : Fin 3) (x : Space) :
    gaugeDeriv i (curvature j k) x + gaugeDeriv j (curvature k i) x +
      gaugeDeriv k (curvature i j) x = 0 := by
  unfold gaugeDeriv
  rw [curvature_deriv, curvature_deriv, curvature_deriv,
    axisDeriv_comm i j (connection_analytic k x),
    axisDeriv_comm i k (connection_analytic j x),
    axisDeriv_comm j k (connection_analytic i x)]
  unfold curvature
  noncomm_ring

/-- Pochodna macierzowego gradientu kowariantnego. -/
private theorem gaugeDeriv_partial (i j : Fin 3) {f : Space → Mat2} {x : Space}
    (hf : AnalyticAt ℝ f x) :
    axisDeriv i (gaugeDeriv j f) x = axisDeriv i (axisDeriv j f) x +
      ((connection j x * axisDeriv i f x + axisDeriv i (connection j) x * f x) -
       (f x * axisDeriv i (connection j) x + axisDeriv i f x * connection j x)) := by
  have hj := connection_analytic j x
  unfold gaugeDeriv
  rw [axisDeriv_add i (axisDeriv_diff j hf)
    ((hj.fun_mul hf).fun_sub (hf.fun_mul hj)).differentiableAt, axisDeriv_bracket i hj hf]

/-- Komutator pochodnych kowariantnych jest działaniem krzywizny. -/
theorem gaugeDeriv_comm (i j : Fin 3) {f : Space → Mat2} {x : Space}
    (hf : AnalyticAt ℝ f x) :
    gaugeDeriv i (gaugeDeriv j f) x - gaugeDeriv j (gaugeDeriv i f) x =
      curvature i j x * f x - f x * curvature i j x := by
  conv_lhs => lhs; rw [gaugeDeriv]
  conv_lhs => rhs; rw [gaugeDeriv]
  rw [gaugeDeriv_partial i j hf, gaugeDeriv_partial j i hf, axisDeriv_comm i j hf]
  unfold curvature gaugeDeriv
  noncomm_ring

/-- Antyhermitowskie pole sprzężone z koneksją, w tej samej normalizacji co generatory. -/
def adjointHiggs (x : Space) : Mat2 := (Complex.I / 2) • hedgehog x

/-- Analityczność w reprezentacji antyhermitowskiej. -/
theorem adjointHiggs_analytic (x : Space) : AnalyticAt ℝ adjointHiggs x :=
  (hedgehog_analytic x).const_smul (c := Complex.I / 2)

/-- Równanie Bogomolnego w tej samej bazie co koneksja. -/
theorem bogomolny_antihermitian (i : Fin 3) :
    gaugeDeriv i adjointHiggs = curvature (cyclicNext i) (cyclicPrev i) := by
  funext x
  have hd : axisDeriv i adjointHiggs x = (Complex.I / 2) • axisDeriv i hedgehog x := by
    unfold adjointHiggs axisDeriv
    rw [fderiv_fun_const_smul (hedgehog_analytic x).differentiableAt]
    rfl
  have he : gaugeDeriv i adjointHiggs x = (Complex.I / 2) • covariantHiggs i x := by
    rw [gaugeDeriv, hd, adjointHiggs, covariantHiggs, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub]
  have hc : Complex.I / 2 * (-2 * Complex.I) = 1 := by linear_combination -Complex.I_sq
  rw [he, ← bogomolny_3D, magneticField, smul_smul, hc, one_smul]

/-- Antysymetria tensora pola. -/
theorem curvature_swap (i j : Fin 3) : curvature i j = -curvature j i := by
  funext x
  simp only [curvature, Pi.neg_apply]
  abel

/-- Składowa diagonalna krzywizny znika. -/
theorem curvature_diag (i : Fin 3) : curvature i i = 0 := by
  funext x
  simp [curvature]

/-- Kowariantna pochodna przeciwnego pola. -/
private theorem gaugeDeriv_neg (i : Fin 3) (f : Space → Mat2) (x : Space) :
    gaugeDeriv i (-f) x = -gaugeDeriv i f x := by
  unfold gaugeDeriv axisDeriv
  rw [fderiv_neg]
  simp only [neg_apply, Pi.neg_apply, Matrix.neg_mul, Matrix.mul_neg]
  abel

/-- Kowariantna pochodna pola zerowego. -/
private theorem gaugeDeriv_zero (i : Fin 3) (x : Space) : gaugeDeriv i 0 x = 0 := by
  simp [gaugeDeriv, axisDeriv]

/-! ### Równania statyczne w granicy płaskiej przy zerowym potencjale -/

/-- Równanie Higgsa `∑ᵢ Dᵢ Dᵢ Y = 0` wynika z tożsamości Bianchiego. -/
theorem higgs_equation_3D (x : Space) :
    ∑ i : Fin 3, gaugeDeriv i (gaugeDeriv i adjointHiggs) x = 0 := by
  rw [Fin.sum_univ_three, bogomolny_antihermitian, bogomolny_antihermitian,
    bogomolny_antihermitian]
  exact bianchi_3D 0 1 2 x

/-- Równanie Yanga–Millsa ze źródłem Higgsa dla cyklicznej trójki osi. -/
private theorem yangMills_cyclic (i j k : Fin 3) (x : Space)
    (hi : gaugeDeriv i adjointHiggs = curvature j k)
    (hj : gaugeDeriv j adjointHiggs = curvature k i)
    (hk : gaugeDeriv k adjointHiggs = curvature i j) :
    gaugeDeriv j (curvature j i) x + gaugeDeriv k (curvature k i) x =
      adjointHiggs x * gaugeDeriv i adjointHiggs x - gaugeDeriv i adjointHiggs x * adjointHiggs x := by
  have hc := gaugeDeriv_comm j k (adjointHiggs_analytic x)
  rw [curvature_swap j i, gaugeDeriv_neg, ← hk, ← hj, hi]
  rw [← neg_sub, ← hc]
  abel

/-- Pełne statyczne równanie Yanga–Millsa `∑ⱼ Dⱼ Fⱼᵢ = [Y,DᵢY]`. -/
theorem yangMills_equation_3D (i : Fin 3) (x : Space) :
    (∑ j : Fin 3, gaugeDeriv j (curvature j i) x) =
      adjointHiggs x * gaugeDeriv i adjointHiggs x - gaugeDeriv i adjointHiggs x * adjointHiggs x := by
  have h₀ : gaugeDeriv 0 adjointHiggs = curvature 1 2 := bogomolny_antihermitian 0
  have h₁ : gaugeDeriv 1 adjointHiggs = curvature 2 0 := bogomolny_antihermitian 1
  have h₂ : gaugeDeriv 2 adjointHiggs = curvature 0 1 := bogomolny_antihermitian 2
  rw [Fin.sum_univ_three]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · rw [curvature_diag 0, gaugeDeriv_zero, zero_add]
    exact yangMills_cyclic 0 1 2 x h₀ h₁ h₂
  · rw [curvature_diag 1, gaugeDeriv_zero, add_zero, add_comm]
    exact yangMills_cyclic 1 2 0 x h₁ h₂ h₀
  · rw [curvature_diag 2, gaugeDeriv_zero, add_zero]
    exact yangMills_cyclic 2 0 1 x h₂ h₀ h₁

end SeedCore.L5_BPSConnection
end

/-!
## Strumień sferyczny członu Bogomolnego

Mierzymy strumień `Re Tr(Φ Bᵣ)/2` przez sferę o promieniu `R`, ze
znormalizowaną miarą kąta bryłowego. Wzór ten odtwarza dokładnie masę
w kuli, również przed przejściem do granicy. Nie zakładamy twierdzenia
o stopniu topologicznym ani utożsamienia z dyskretnym ładunkiem sieciowym.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSConnection
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog

open Matrix MeasureTheory Real Filter Topology
open scoped Matrix.Norms.L2Operator
open SeedCore.L0_SpinorLorentz
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Sfera jednostkowa euklidesowej przestrzeni trójwymiarowej. -/
abbrev UnitSphere := Metric.sphere (0 : Space) 1

/-- Składowa pola magnetycznego w kierunku normalnej `n` w punkcie `Rn`. -/
def normalMagnetic (R : ℝ) (n : Space) : Mat2 :=
  ∑ i : Fin 3, n i • magneticField i (R • n)

/-- Kontrakcja tensora radialnego z normalną jednostkową. -/
theorem radialTensor_normal (a b R : ℝ) {n : Space} (hn : ‖n‖ = 1) :
    ∑ i : Fin 3, n i • radialTensor a b i (R • n) = (a + b * R ^ 2) • n := by
  have he : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by rw [← space_norm_sq, hn, one_pow]
  ext i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [radialTensor, axis, EuclideanSpace.single]
  · linear_combination b * R ^ 2 * n 0 * he
  · linear_combination b * R ^ 2 * n 1 * he
  · linear_combination b * R ^ 2 * n 2 * he

/-- Składowa normalna jest pochodną radialną Higgsa razy `n · σ`. -/
theorem normalMagnetic_eq {R : ℝ} (hR : 0 ≤ R) {n : Space} (hn : ‖n‖ = 1) :
    normalMagnetic R n = higgsSlope R • pauli n := by
  have hx : ‖R • n‖ = R := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg hR]
  simp only [normalMagnetic, magneticField_eq, magneticVector_tensor, hx, ← map_smul, ← map_sum]
  rw [radialTensor_normal _ _ _ hn, longitudinal_radial hR]

/-- Iloczyn w reprezentacji dołączonej na tej samej osi jednostkowej. -/
theorem pauli_pairing (a b : ℝ) {n : Space} (hn : ‖n‖ = 1) :
    (1 / 2 : ℝ) * (Matrix.trace ((a • pauli n) * (b • pauli n))).re = a * b := by
  rw [Matrix.smul_mul, Matrix.mul_smul, pauli_sq, hn, one_pow, one_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  norm_num [Complex.real_smul]
  ring

/-- Gęstość strumienia na jednostkę kąta bryłowego, po uwzględnieniu jakobianu `R²`. -/
def fluxDensity (R : ℝ) (n : Space) : ℝ :=
  R ^ 2 * ((1 / 2 : ℝ) * (Matrix.trace (hedgehog (R • n) * normalMagnetic R n)).re)

/-- W każdym kierunku otrzymujemy tę samą funkcję brzegową z 31B. -/
theorem fluxDensity_eq {R : ℝ} (hR : 0 ≤ R) {n : Space} (hn : ‖n‖ = 1) :
    fluxDensity R n = bpsBoundary R := by
  rw [fluxDensity, normalMagnetic_eq hR hn, hedgehog_on_ray hn, pauli_pairing _ _ hn,
    bpsH_factor, boundary_factor]
  ring

/-- Miara całego kąta bryłowego wynosi `4π` w rzeczywistej przestrzeni euklidesowej. -/
theorem sphere_measure : (volume : Measure Space).toSphere.real Set.univ = 4 * π := by
  have hb : (volume : Measure Space).real (Metric.ball 0 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  have hd : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [Measure.toSphere_real_apply_univ, hd, hb]
  push_cast
  ring

/-- Znormalizowana całka strumienia przez sferę o promieniu `R`. -/
def surfaceFlux (R : ℝ) : ℝ :=
  (∫ n : UnitSphere, fluxDensity R n ∂(volume : Measure Space).toSphere) / (4 * π)

/-- Identyczność całki sferycznej z członem brzegowym Bogomolnego. -/
theorem surfaceFlux_eq {R : ℝ} (hR : 0 ≤ R) : surfaceFlux R = bpsBoundary R := by
  have he : (fun n : UnitSphere => fluxDensity R n) = fun _ => bpsBoundary R := by
    funext n
    exact fluxDensity_eq hR (by simp)
  rw [surfaceFlux, he, integral_const, sphere_measure, smul_eq_mul,
    mul_div_cancel_left₀ _ (show 4 * π ≠ 0 by positivity)]

/-- Energia w kuli jest strumieniem przez jej brzeg, bez granicznego odcięcia w zerze. -/
theorem mass_equals_flux {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, fieldMass x) = surfaceFlux R := by
  rw [fieldMass_ball hR, surfaceFlux_eq hR]

/-- Granica znormalizowanego strumienia w nieskończoności. -/
theorem surfaceFlux_limit : Tendsto surfaceFlux atTop (𝓝 1) := by
  refine bpsBoundary_tendsto_one_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (surfaceFlux_eq hR).symm

end SeedCore.L5_BPSConnection
end

/-!
## Tożsamość Bogomolnego poza symetrią radialną

Rozważamy dowolne przestrzenne współczynniki koneksji w bazie `i σ/2`
i pola Higgsa w bazie `σ`. Wystarcza koneksja klasy C² i pole klasy C¹.
Równość lokalna rozkłada gęstość energii na dywergencję prądu
`Jᵢ = ⟨Bᵢ, Φ⟩` i sumę kwadratów odchyleń od równań pierwszego rzędu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSConnection
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog

open MeasureTheory Real
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
open SeedCore.L0_SpinorLorentz

/-! ### Dowolne pole w tej samej reprezentacji SU(2) -/

/-- Składowe przestrzenne koneksji oraz Higgsa w trójwymiarowej bazie Pauliego. -/
structure SpatialFields where
  /-- Współczynniki koneksji względem generatorów antyhermitowskich. -/
  gauge : Fin 3 → Space → Space
  /-- Współczynniki hermitowskiego pola Higgsa. -/
  higgs : Space → Space

/-- Jawna konfiguracja jeża jako szczególny przypadek pól przestrzennych. -/
def monopole : SpatialFields := ⟨connectionVector, higgsVector⟩

/-- Założenia regularności do dowodu klasycznej tożsamości Bianchiego. -/
def RegularFields (p : SpatialFields) : Prop :=
  (∀ i : Fin 3, ContDiff ℝ 2 (p.gauge i)) ∧ ContDiff ℝ 1 p.higgs

/-- Jeż spełnia założenia regularności na całej przestrzeni. -/
theorem monopole_regular : RegularFields monopole :=
  ⟨fun i => contDiff_iff_contDiffAt.mpr fun x => (connectionVector_analytic i x).contDiffAt,
    contDiff_iff_contDiffAt.mpr fun x => (higgsVector_analytic x).contDiffAt⟩

/-- Składowa gradientu kowariantnego dowolnego pola. -/
def spatialGradient (p : SpatialFields) (i : Fin 3) (x : Space) : Space :=
  axisDeriv i p.higgs x - adjCross (p.gauge i x) (p.higgs x)

/-- Wszystkie składowe tensora krzywizny. -/
def spatialCurvature (p : SpatialFields) (j k : Fin 3) (x : Space) : Space :=
  axisDeriv j (p.gauge k) x - axisDeriv k (p.gauge j) x -
    adjCross (p.gauge j x) (p.gauge k x)

/-- Pole magnetyczne w ustalonej orientacji kartezjańskiej. -/
def spatialMagnetic (p : SpatialFields) (i : Fin 3) : Space → Space :=
  spatialCurvature p (cyclicNext i) (cyclicPrev i)

/-- Prąd wyznaczający człon brzegowy. -/
def spatialCurrent (p : SpatialFields) (i : Fin 3) (x : Space) : ℝ :=
  ⟪spatialMagnetic p i x, p.higgs x⟫

/-- Gęstość energii w jednostkach, w których masa monopola BPS wynosi jeden. -/
def spatialMass (p : SpatialFields) (x : Space) : ℝ :=
  ((1 / 2) * ∑ i : Fin 3, (‖spatialMagnetic p i x‖ ^ 2 + ‖spatialGradient p i x‖ ^ 2)) / (4 * π)

/-- Deficyt równań Bogomolnego zmierzony w tych samych jednostkach. -/
def spatialDefect (p : SpatialFields) (x : Space) : ℝ :=
  ((1 / 2) * ∑ i : Fin 3, ‖spatialMagnetic p i x - spatialGradient p i x‖ ^ 2) / (4 * π)

/-- Gęstość przestrzenna szczególnego rozwiązania pochodzi wprost z macierzy. -/
theorem monopole_spatialMass : spatialMass monopole = fieldMass := by
  funext x
  simp only [fieldMass, fieldDensity, magneticField_eq, covariantHiggs_eq, pauli_physicalNorm]
  rfl

/-- Jeż zeruje deficyt we wszystkich punktach. -/
theorem monopole_spatialDefect : spatialDefect monopole = 0 := by
  funext x
  have he (i : Fin 3) : spatialMagnetic monopole i x = spatialGradient monopole i x :=
    bogomolny_vector i x
  simp [spatialDefect, he]

/-! ### Różniczkowanie iloczynu wektorowego i mieszanych pochodnych -/

/-- Iloczyn wektorowy jako ciągła mapa dwuliniowa. -/
private def crossCLM : Space →L[ℝ] Space →L[ℝ] Space :=
  let b := LinearMap.mk₂ ℝ adjCross
    (by intro x y z; ext i; fin_cases i <;> simp [adjCross] <;> ring)
    (by intro c x y; ext i; fin_cases i <;> simp [adjCross] <;> ring)
    (by intro x y z; ext i; fin_cases i <;> simp [adjCross] <;> ring)
    (by intro c x y; ext i; fin_cases i <;> simp [adjCross] <;> ring)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

/-- Ciągła różniczkowalność iloczynu wektorowego dwóch pól. -/
private theorem cross_contDiff {f g : Space → Space}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun x => adjCross (f x) (g x)) :=
  (crossCLM.contDiff.comp hf).clm_apply hg

/-- Reguła Leibniza dla iloczynu wektorowego. -/
private theorem cross_axis_deriv (i : Fin 3) {f g : Space → Space} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    axisDeriv i (fun y => adjCross (f y) (g y)) x =
      adjCross (f x) (axisDeriv i g x) + adjCross (axisDeriv i f x) (g x) := by
  have hc := (crossCLM.hasFDerivAt (x := f x)).comp x hf.hasFDerivAt
  have hd := hc.clm_apply hg.hasFDerivAt
  change fderiv ℝ (fun y => (crossCLM ∘ f) y (g y)) x (axis i) = _
  rw [hd.fderiv]
  rfl

/-- Różniczkowalność składowej pochodnej pola klasy C². -/
private theorem axis_deriv_contDiff (i : Fin 3) {f : Space → Space} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (axisDeriv i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Zamiana kolejności pochodnych kartezjańskich dla pól klasy C². -/
private theorem vector_second_comm (i j : Fin 3) {f : Space → Space}
    (hf : ContDiff ℝ 2 f) (x : Space) :
    axisDeriv i (axisDeriv j f) x = axisDeriv j (axisDeriv i f) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have he (u v : Fin 3) :
      axisDeriv u (axisDeriv v f) x = fderiv ℝ (fderiv ℝ f) x (axis u) (axis v) := by
    unfold axisDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const (axis v))]
    simp
  rw [he, he]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (axis i) (axis j)

variable {p : SpatialFields}

/-- Każda składowa pola magnetycznego ma ciągłą pochodną. -/
theorem spatialMagnetic_contDiff (hp : RegularFields p) (i : Fin 3) :
    ContDiff ℝ 1 (spatialMagnetic p i) :=
  ((axis_deriv_contDiff _ (hp.1 _)).sub (axis_deriv_contDiff _ (hp.1 _))).sub
    (cross_contDiff ((hp.1 _).of_le (by norm_num)) ((hp.1 _).of_le (by norm_num)))

/-- Gradient kowariantny jest ciągły. -/
theorem spatialGradient_continuous (hp : RegularFields p) (i : Fin 3) :
    Continuous (spatialGradient p i) :=
  ((hp.2.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
    (cross_contDiff ((hp.1 i).of_le (by norm_num)) hp.2).continuous

/-- Prąd pola jest klasy C¹. -/
theorem spatialCurrent_contDiff (hp : RegularFields p) (i : Fin 3) :
    ContDiff ℝ 1 (spatialCurrent p i) :=
  (spatialMagnetic_contDiff hp i).inner ℝ hp.2

/-- Składowa pochodnej krzywizny z rozwinięciem wyrazu nieliniowego. -/
private theorem spatialCurvature_deriv (hp : RegularFields p) (i j k : Fin 3) (x : Space) :
    axisDeriv i (spatialCurvature p j k) x =
      axisDeriv i (axisDeriv j (p.gauge k)) x - axisDeriv i (axisDeriv k (p.gauge j)) x -
        (adjCross (p.gauge j x) (axisDeriv i (p.gauge k) x) +
         adjCross (axisDeriv i (p.gauge j) x) (p.gauge k x)) := by
  have h₁ := (axis_deriv_contDiff j (hp.1 k)).differentiable one_ne_zero x
  have h₂ := (axis_deriv_contDiff k (hp.1 j)).differentiable one_ne_zero x
  have hj : ContDiff ℝ 1 (p.gauge j) := (hp.1 j).of_le (by norm_num)
  have hk : ContDiff ℝ 1 (p.gauge k) := (hp.1 k).of_le (by norm_num)
  have hc := (cross_contDiff hj hk).differentiable one_ne_zero x
  have hs {f g : Space → Space} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
      axisDeriv i (fun y => f y - g y) x = axisDeriv i f x - axisDeriv i g x := by
    unfold axisDeriv
    rw [fderiv_fun_sub hf hg]
    rfl
  unfold spatialCurvature
  rw [hs (h₁.fun_sub h₂) hc, hs h₁ h₂, cross_axis_deriv i
    (hj.differentiable one_ne_zero x) (hk.differentiable one_ne_zero x)]

/-! ### Tożsamość Bianchiego i dywergencja prądu -/

/-- Algebraiczna część tożsamości Bianchiego po skasowaniu pochodnych mieszanych. -/
private theorem bianchi_algebra (a b c ab ac ba bc ca cb : Space) :
    -(adjCross b ac + adjCross ab c) - (adjCross c ba + adjCross bc a) -
      (adjCross a cb + adjCross ca b) =
      adjCross a (bc - cb - adjCross b c) + adjCross b (ca - ac - adjCross c a) +
      adjCross c (ab - ba - adjCross a b) := by
  ext i
  fin_cases i <;> simp [adjCross] <;> ring

/-- Zwykła dywergencja pola magnetycznego równa jest brakującej części
kowariantnej. Wniosek dotyczy każdej koneksji klasy C². -/
theorem spatialBianchi (hp : RegularFields p) (x : Space) :
    (∑ i : Fin 3, axisDeriv i (spatialMagnetic p i) x) =
    ∑ i : Fin 3, adjCross (p.gauge i x) (spatialMagnetic p i x) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change axisDeriv 0 (spatialCurvature p 1 2) x + axisDeriv 1 (spatialCurvature p 2 0) x +
    axisDeriv 2 (spatialCurvature p 0 1) x =
    adjCross (p.gauge 0 x) (spatialCurvature p 1 2 x) +
    adjCross (p.gauge 1 x) (spatialCurvature p 2 0 x) +
    adjCross (p.gauge 2 x) (spatialCurvature p 0 1 x)
  rw [spatialCurvature_deriv hp, spatialCurvature_deriv hp, spatialCurvature_deriv hp,
    vector_second_comm 0 1 (hp.1 2), vector_second_comm 0 2 (hp.1 1),
    vector_second_comm 1 2 (hp.1 0)]
  unfold spatialCurvature
  rw [← bianchi_algebra]
  abel

/-- Antysymetria działania koneksji względem iloczynu skalarnego. -/
private theorem cross_inner_skew (a b c : Space) :
    ⟪adjCross a b, c⟫ = -⟪b, adjCross a c⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, adjCross]
  ring

/-- Różniczkowanie prądu wzdłuż osi kartezjańskiej. -/
private theorem spatialCurrent_deriv (hp : RegularFields p) (i : Fin 3) (x : Space) :
    axisDeriv i (spatialCurrent p i) x =
      ⟪spatialMagnetic p i x, axisDeriv i p.higgs x⟫ +
      ⟪axisDeriv i (spatialMagnetic p i) x, p.higgs x⟫ := by
  have hd := ((spatialMagnetic_contDiff hp i).differentiable one_ne_zero x).hasFDerivAt.inner
    ℝ (hp.2.differentiable one_ne_zero x).hasFDerivAt
  unfold spatialCurrent axisDeriv
  rw [hd.fderiv]
  rfl

/-- Dywergencja członu brzegowego jest pełnym wyrazem mieszanym energii. -/
theorem spatialCurrent_divergence (hp : RegularFields p) (x : Space) :
    (∑ i : Fin 3, axisDeriv i (spatialCurrent p i) x) =
      ∑ i : Fin 3, ⟪spatialMagnetic p i x, spatialGradient p i x⟫ := by
  simp only [spatialCurrent_deriv hp, Finset.sum_add_distrib]
  rw [← sum_inner, spatialBianchi hp, sum_inner]
  simp only [cross_inner_skew, spatialGradient, inner_sub_right,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

/-- Rozkład na dywergencję prądu i nieujemną sumę kwadratów dla dowolnych pól. -/
theorem spatial_bogomolny_identity (hp : RegularFields p) (x : Space) :
    spatialMass p x = (∑ i : Fin 3, axisDeriv i (spatialCurrent p i) x) / (4 * π) +
      spatialDefect p x := by
  rw [spatialCurrent_divergence hp]
  simp only [spatialMass, spatialDefect, norm_sub_sq_real, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Deficyt jest nieujemny wszędzie. -/
theorem spatialDefect_nonneg (p : SpatialFields) (x : Space) : 0 ≤ spatialDefect p x := by
  unfold spatialDefect
  positivity

/-- Zerowy deficyt i trzy równania Bogomolnego w punkcie są równoważne. -/
theorem spatialDefect_eq_zero_iff (p : SpatialFields) (x : Space) :
    spatialDefect p x = 0 ↔ ∀ i : Fin 3, spatialMagnetic p i x = spatialGradient p i x := by
  rw [spatialDefect, div_eq_zero_iff, or_iff_left (by positivity : 4 * π ≠ 0),
    mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

/-- Droga do rzeczywistych całek przebiega przez ciągłe funkcje gęstości. -/
theorem spatialMass_continuous (hp : RegularFields p) : Continuous (spatialMass p) := by
  have hb (i : Fin 3) := (spatialMagnetic_contDiff hp i).continuous
  have hg (i : Fin 3) := spatialGradient_continuous hp i
  unfold spatialMass
  fun_prop

/-- Ciągłość deficytu pozwala przejść od zera całki do równości w każdym punkcie. -/
theorem spatialDefect_continuous (hp : RegularFields p) : Continuous (spatialDefect p) := by
  have hb (i : Fin 3) := (spatialMagnetic_contDiff hp i).continuous
  have hg (i : Fin 3) := spatialGradient_continuous hp i
  unfold spatialDefect
  fun_prop

/-! ### Zgodność całego porównania z macierzami SEED -/

/-- Krzywizna dowolnego konkurenta w bazie antyhermitowskiej. -/
theorem spatialCurvature_matrix (hp : RegularFields p) (i j : Fin 3) (x : Space) :
    generator (spatialCurvature p i j x) =
      axisDeriv i (fun y => generator (p.gauge j y)) x -
      axisDeriv j (fun y => generator (p.gauge i y)) x +
      (generator (p.gauge i x) * generator (p.gauge j x) -
       generator (p.gauge j x) * generator (p.gauge i x)) := by
  rw [axisDeriv_comp_linear generator i ((hp.1 j).differentiable (by norm_num) x),
    axisDeriv_comp_linear generator j ((hp.1 i).differentiable (by norm_num) x),
    generator_commutator, spatialCurvature, map_sub, map_sub, sub_eq_add_neg, sub_eq_add_neg]

/-- Pochodna kowariantna dowolnego konkurenta w bazie hermitowskiej. -/
theorem spatialGradient_matrix (hp : RegularFields p) (i : Fin 3) (x : Space) :
    pauli (spatialGradient p i x) = axisDeriv i (fun y => pauli (p.higgs y)) x +
      (generator (p.gauge i x) * pauli (p.higgs x) - pauli (p.higgs x) * generator (p.gauge i x)) := by
  rw [axisDeriv_comp_linear pauli i (hp.2.differentiable one_ne_zero x),
    generator_pauli_commutator, spatialGradient, map_sub, sub_eq_add_neg]

/-- Iloczyn skalarny składowych jest dokładnie połową rzeczywistej części śladu. -/
theorem pauli_pairing_general (a b : Space) :
    (1 / 2 : ℝ) * (Matrix.trace (pauli a * pauli b)).re = ⟪a, b⟫ := by
  simp [pauli_explicit, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Iloczyn pól w prądzie dowolnego konkurenta jako połowa rzeczywistej części śladu. -/
theorem spatialCurrent_matrix (p : SpatialFields) (i : Fin 3) (x : Space) :
    spatialCurrent p i x =
      (1 / 2 : ℝ) * (Matrix.trace (pauli (p.higgs x) * pauli (spatialMagnetic p i x))).re := by
  rw [spatialCurrent, pauli_pairing_general, real_inner_comm]

/-- Gęstość wyrażona wprost w normie fizycznej macierzy. -/
theorem spatialMass_matrix (p : SpatialFields) (x : Space) :
    spatialMass p x =
      ((1 / 2) * ∑ i : Fin 3, (physicalNorm (pauli (spatialMagnetic p i x)) ^ 2 +
        physicalNorm (pauli (spatialGradient p i x)) ^ 2)) / (4 * π) := by
  simp only [spatialMass, pauli_physicalNorm]

end SeedCore.L5_BPSConnection
end

namespace SeedCore.L5_BPSConnection

/-! ## Audyt zależności -/

#print axioms axis
#print axioms cyclicNext
#print axioms cyclicPrev
#print axioms adjCross
#print axioms crossAxis
#print axioms crossAxis_apply
#print axioms axisDeriv
#print axioms radial_linear_derivative
#print axioms higgsVector
#print axioms connectionVector
#print axioms higgsVector_analytic
#print axioms connectionVector_analytic
#print axioms connectionVector_radial
#print axioms connectionVector_zero
#print axioms higgsVector_deriv
#print axioms connectionVector_deriv
#print axioms covariantVector
#print axioms curvatureVector
#print axioms magneticVector
#print axioms radialTensor
#print axioms gradient_algebra
#print axioms curvature_algebra
#print axioms covariantVector_tensor
#print axioms magneticVector_tensor
#print axioms bogomolny_vector
#print axioms magneticVector_zero
#print axioms radialTensor_norm_sq
#print axioms covariantVector_norm_sq
#print axioms generator
#print axioms generator_apply
#print axioms generator_to_pauli
#print axioms pauli_commutator
#print axioms generator_pauli_commutator
#print axioms generator_commutator
#print axioms axisDeriv_comp_linear
#print axioms connection
#print axioms connection_su2
#print axioms connection_analytic
#print axioms connection_zero
#print axioms covariantHiggs
#print axioms curvature
#print axioms magneticField
#print axioms hedgehog_pauli_vector
#print axioms covariantHiggs_eq
#print axioms curvature_eq
#print axioms magneticField_eq
#print axioms bogomolny_3D
#print axioms magneticField_zero
#print axioms fieldDensity
#print axioms fieldDensity_eq
#print axioms fieldDensity_to_radial
#print axioms fieldMass
#print axioms fieldMass_eq
#print axioms fieldMass_total
#print axioms fieldMass_ball
#print axioms fieldMass_localization
#print axioms fieldMass_zero
#print axioms axisDeriv_diff
#print axioms axisDeriv_second
#print axioms axisDeriv_comm
#print axioms axisDeriv_add
#print axioms axisDeriv_sub
#print axioms axisDeriv_mul
#print axioms axisDeriv_bracket
#print axioms gaugeDeriv
#print axioms curvature_deriv
#print axioms bianchi_3D
#print axioms gaugeDeriv_partial
#print axioms gaugeDeriv_comm
#print axioms adjointHiggs
#print axioms adjointHiggs_analytic
#print axioms bogomolny_antihermitian
#print axioms curvature_swap
#print axioms curvature_diag
#print axioms gaugeDeriv_neg
#print axioms gaugeDeriv_zero
#print axioms higgs_equation_3D
#print axioms yangMills_cyclic
#print axioms yangMills_equation_3D
#print axioms UnitSphere
#print axioms normalMagnetic
#print axioms radialTensor_normal
#print axioms normalMagnetic_eq
#print axioms pauli_pairing
#print axioms fluxDensity
#print axioms fluxDensity_eq
#print axioms sphere_measure
#print axioms surfaceFlux
#print axioms surfaceFlux_eq
#print axioms mass_equals_flux
#print axioms surfaceFlux_limit
#print axioms SpatialFields
#print axioms monopole
#print axioms RegularFields
#print axioms monopole_regular
#print axioms spatialGradient
#print axioms spatialCurvature
#print axioms spatialMagnetic
#print axioms spatialCurrent
#print axioms spatialMass
#print axioms spatialDefect
#print axioms monopole_spatialMass
#print axioms monopole_spatialDefect
#print axioms crossCLM
#print axioms cross_contDiff
#print axioms cross_axis_deriv
#print axioms axis_deriv_contDiff
#print axioms vector_second_comm
#print axioms spatialMagnetic_contDiff
#print axioms spatialGradient_continuous
#print axioms spatialCurrent_contDiff
#print axioms spatialCurvature_deriv
#print axioms bianchi_algebra
#print axioms spatialBianchi
#print axioms cross_inner_skew
#print axioms spatialCurrent_deriv
#print axioms spatialCurrent_divergence
#print axioms spatial_bogomolny_identity
#print axioms spatialDefect_nonneg
#print axioms spatialDefect_eq_zero_iff
#print axioms spatialMass_continuous
#print axioms spatialDefect_continuous
#print axioms spatialCurvature_matrix
#print axioms spatialGradient_matrix
#print axioms pauli_pairing_general
#print axioms spatialCurrent_matrix
#print axioms spatialMass_matrix

end SeedCore.L5_BPSConnection
