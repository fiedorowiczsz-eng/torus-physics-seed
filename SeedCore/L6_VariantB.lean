import SeedCore.L6_LinearGauss
import SeedCore.L6_LinearContinuum

/-!
# Wariant B jako skończony wielomian trygonometryczny na torusie (L6)

Spinor używa par modów o przeciwnych znakach. W polach rzeczywistych wystarcza
po jednym modzie, ponieważ `atLink` bierze część rzeczywistą. Wspólny mod
pól poprzecznych niesie pierwszą harmoniczną osi 0. Korekta podłużna ma drugą harmoniczną
każdej osi i na siatce wymaga dodatkowego czynnika odwrotnego do `sinc (δ N)`.
W chwili początkowej rozróżniamy pomiar w węźle i w środku łącza.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_VariantB.Fourier.VariantB
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

/-- Wektor falowy o numerze `n` na osi `a` i zerowych pozostałych składowych. -/
def axis (a : Fin 3) (n : ℤ) : K := fun b => if b = a then n else 0

/-- Faza modu o nośniku na jednej osi. -/
theorem phase_axis (a : Fin 3) (n : ℤ) (y : Y) :
    phase (axis a n) y = rot (2 * Real.pi * n * y a) := by
  unfold phase
  congr 1
  rw [Finset.sum_eq_single a]
  · simp [freq, axis]
  · intro b _ hba
    simp [freq, axis, hba]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Sześć wektorów falowych spinora w kolejności e₀, −e₀, e₁, −e₁, e₂, −e₂. -/
def kd : Fin 6 → K :=
  ![axis 0 1, axis 0 (-1), axis 1 1, axis 1 (-1), axis 2 1, axis 2 (-1)]

/-- Współczynniki cosinusa w dwóch skrajnych składowych i sinusów w środkowych. -/
def spin : Fin 6 → DiracSpinor :=
  ![((1 / 2, 0), (0, 1 / 2)), ((1 / 2, 0), (0, 1 / 2)),
    ((0, -Complex.I / 2), (0, 0)), ((0, Complex.I / 2), (0, 0)),
    ((0, 0), (-Complex.I / 2, 0)), ((0, 0), (Complex.I / 2, 0))]


/-- Suma przeciwnych modów o równych amplitudach odtwarza cosinus. -/
theorem cos_pair (a : Fin 3) (y : Y) :
    phase (axis a 1) y * (1 / 2) + phase (axis a (-1)) y * (1 / 2) =
      (Real.cos (2 * Real.pi * y a) : ℂ) := by
  simp [phase_axis, rot]
  ring

/-- Suma przeciwnych modów z amplitudami urojonymi odtwarza sinus. -/
theorem sin_pair (a : Fin 3) (y : Y) :
    phase (axis a 1) y * (-Complex.I / 2) + phase (axis a (-1)) y * (Complex.I / 2) =
      (Real.sin (2 * Real.pi * y a) : ℂ) := by
  simp [phase_axis, rot]
  ring_nf
  simp [Complex.I_sq]

/-- Rekonstrukcja obu dwuskładnikowych części spinora w konwencji L6. -/
theorem spin_init (y : Y) :
    (∑ i, atSpin (kd i) (spin i) y) = contInitPsi y := by
  rw [Fin.sum_univ_six]
  apply Prod.ext <;> apply Prod.ext
  · simpa [atSpin, kd, spin, contInitPsi] using cos_pair 0 y
  · simpa [atSpin, kd, spin, contInitPsi] using sin_pair 1 y
  · simpa [atSpin, kd, spin, contInitPsi] using sin_pair 2 y
  · simpa [atSpin, kd, spin, contInitPsi] using cos_pair 0 y

/-- Próbka spinora z wagą objętościową, bez zmiany konwencji fazy. -/
theorem spin_grid (N : ℕ) (x : X N) :
    ((meshH N * Real.sqrt (meshH N) : ℝ) : ℂ) •
      (∑ i, atSpin (kd i) (spin i) (physCoord N x)) = sampledInitPsi N x := by
  rw [spin_init]
  rfl

/-- Wspólny mod poprzeczny i po jednym modzie podłużnym na każdej osi. -/
def km : Fin 4 → K :=
  Fin.cases (motive := fun _ => K) (axis 0 1) (fun b => axis b 2)

/-- Amplitudy przy argumencie `t` funkcji sinc. Czynnik z L6 ma postać
`factor t = 1 / (4 * π * sinc t)` i dotyczy tylko podłużnej części E. -/
def amps (t : ℝ) : Fin 4 → EM :=
  Fin.cases (motive := fun _ => EM)
    ((fun a => if a = 1 then 1 else 0), (fun a => if a = 2 then -Complex.I else 0))
    (fun b => (0, fun a => if b = a then -Complex.I * (↑(weights a * factor t) : ℂ) else 0))

/-- Współczynniki pola ciągłego, dla których sinc wynosi jeden. -/
def em : Fin 4 → EM := amps 0

/-- Współczynniki pola dyskretnego przed przesunięciem fazy do środka łącza. -/
def emN (N : ℕ) : Fin 4 → EM := amps (δ N)

/-- Potencjał wektorowy leży w całości w modzie poprzecznym. -/
theorem a_transverse (t : ℝ) (a : Fin 3) (y : Y) :
    atLink (km 0) (amps t 0).1 a y = contInitA a y := by
  by_cases ha : a = 1 <;>
    simp [km, amps, atLink, phase_axis, rot, -Complex.ofReal_cos, -Complex.ofReal_sin, contInitA, ha]

/-- Pole elektryczne sprzed korekty Gaussa to druga polaryzacja tego samego modu. -/
theorem e_transverse (t : ℝ) (a : Fin 3) (y : Y) :
    atLink (km 0) (amps t 0).2 a y = contInitE a y := by
  by_cases ha : a = 2 <;>
    simp [km, amps, atLink, phase_axis, rot, -Complex.ofReal_cos, -Complex.ofReal_sin, contInitE, ha]

/-- Amplituda potencjału nie zależy od czynnika w E. -/
theorem a_sum (t : ℝ) (a : Fin 3) (y : Y) :
    (∑ i, atLink (km i) (amps t i).1 a y) = contInitA a y := by
  rw [Fin.sum_univ_succ, a_transverse]
  simp [amps, atLink]

/-- Suma pola poprzecznego i poprawki podłużnej dla dowolnego parametru sinc. -/
theorem e_sum (t : ℝ) (a : Fin 3) (y : Y) :
    (∑ i, atLink (km i) (amps t i).2 a y) =
      contInitE a y + weights a * factor t * Real.sin (4 * Real.pi * y a) := by
  rw [Fin.sum_univ_succ, e_transverse, Finset.sum_eq_single a]
  · have h : 2 * Real.pi * 2 = 4 * Real.pi := by ring
    simp [amps, km, atLink, phase_axis, rot, -Complex.ofReal_cos, -Complex.ofReal_sin, h]
  · intro b _ hba
    simp [atLink, amps, hba]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Dokładna rekonstrukcja potencjału w kontinuum. -/
theorem a_init (a : Fin 3) (y : Y) :
    (∑ i, atLink (km i) (em i).1 a y) = contInitA a y :=
  a_sum 0 a y

/-- Dokładna rekonstrukcja pola elektrycznego Wariantu B w kontinuum. -/
theorem e_init (a : Fin 3) (y : Y) :
    (∑ i, atLink (km i) (em i).2 a y) = contInitEB a y := by
  rw [em, e_sum, contInitEB, factor, Real.sinc_zero, mul_one]
  ring

/-- Obie dane poprzeczne są stałe w kierunku swojego łącza. -/
theorem transverse_mid (N : ℕ) (a : Fin 3) (y : Y) :
    contInitA a (mid N a y) = contInitA a y ∧
    contInitE a (mid N a y) = contInitE a y := by
  fin_cases a <;> simp [contInitA, contInitE, mid]

/-- Próbka potencjału w środku łącza z czynnikiem h. -/
theorem a_grid_all (N : ℕ) (a : Fin 3) (x : X N) :
    meshH N * (∑ i, atLink (km i) (emN N i).1 a (mid N a (physCoord N x))) =
      sampledInitA N a x := by
  rw [emN, a_sum, (transverse_mid N a _).1]
  rfl

/-- Jednoczesna identyfikacja obu próbek ze startem Wariantu B dla boku co najmniej trzy. -/
theorem grid_fields (N : ℕ) (hN : 2 ≤ N) (a : Fin 3) (x : X N) :
    meshH N * (∑ i, atLink (km i) (emN N i).1 a (mid N a (physCoord N x))) =
      sampledInitA N a x ∧
    meshH N ^ 2 * (∑ i, atLink (km i) (emN N i).2 a (mid N a (physCoord N x))) =
      sampledInitEB N a x := by
  refine ⟨a_grid_all N a x, ?_⟩
  rw [emN, e_sum, (transverse_mid N a _).2, link_formula (by omega : N + 1 ≥ 3)]
  simp only [mid, Function.update_self, sampledInitE, factor]
  rw [show 4 * Real.pi * (physCoord N x a + meshH N / 2) =
      4 * Real.pi * physCoord N x a + δ N by unfold δ; ring]
  ring

/-- Składowa A wspólnego startu Wariantu B. -/
theorem a_grid (N : ℕ) (hN : 2 ≤ N) (a : Fin 3) (x : X N) :
    meshH N * (∑ i, atLink (km i) (emN N i).1 a (mid N a (physCoord N x))) =
      sampledInitA N a x :=
  (grid_fields N hN a x).1

/-- Próbka E w środku łącza po zastosowaniu poprawki do amplitudy i skali h². -/
theorem e_grid (N : ℕ) (hN : 2 ≤ N) (a : Fin 3) (x : X N) :
    meshH N ^ 2 * (∑ i, atLink (km i) (emN N i).2 a (mid N a (physCoord N x))) =
      sampledInitEB N a x :=
  (grid_fields N hN a x).2

/-! ## Jednostajna kontrola amplitud na siatce -/

/-- Wspólna stała błędu amplitudy i odczytu w środku łącza. -/
def C : ℝ := Real.pi / 5

/-- Stała błędu jest nieujemna. -/
theorem C_nonneg : 0 ≤ C := by unfold C; positivity

/-- Przy ośmiu węzłach na osi lub więcej argument sinc nie przekracza jedności. -/
theorem delta_le_one {N : ℕ} (hN : 7 ≤ N) : δ N ≤ 1 := by
  have hn : (7 : ℝ) ≤ N := by exact_mod_cast hN
  unfold δ meshH
  field_simp
  linarith [Real.pi_le_four]

/-- Poprawka w amplitudzie pola E ma rząd h². Mianownik sinc jest oddzielony od zera. -/
theorem factor_bound (N : ℕ) (hN : 7 ≤ N) :
    |factor (δ N) - factor 0| ≤ C * meshH N ^ 2 := by
  obtain ⟨hlo, hdef⟩ := sinc_control _ (δpos N) (delta_le_one hN)
  have hs : 0 < Real.sinc (δ N) := by linarith only [hlo]
  have hp := Real.pi_pos
  have hc := C_nonneg
  have heq : factor (δ N) - factor 0 = (1 - Real.sinc (δ N)) / (4 * Real.pi * Real.sinc (δ N)) := by
    rw [factor, factor, Real.sinc_zero, mul_one]
    field_simp
  rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.sinc_le_one _)) (by positivity)),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ δ N ^ 2 / 6 := hdef
    _ = C * meshH N ^ 2 * (4 * Real.pi * (5 / 6)) := by unfold C δ; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo (by positivity)) (by positivity)

/-- Wszystkie trzy wagi Gaussa mają moduł co najwyżej jeden. -/
theorem weight_bound (a : Fin 3) : |weights a| ≤ 1 := by
  fin_cases a <;> norm_num [weights]

/-- Błąd w normie maksimum na iloczynie obu polaryzacji zespolonych. -/
theorem em_bound (N : ℕ) (hN : 7 ≤ N) (i : Fin 4) :
    ‖emN N i - em i‖ ≤ C * meshH N ^ 2 := by
  have hnonneg : 0 ≤ C * meshH N ^ 2 := mul_nonneg C_nonneg (sq_nonneg _)
  refine Fin.cases ?_ (fun b => ?_) i
  · simpa [emN, em, amps] using hnonneg
  · rw [Prod.norm_def, max_le_iff]
    constructor
    · simpa [emN, em, amps] using hnonneg
    · apply (pi_norm_le_iff_of_nonneg hnonneg).mpr
      intro a
      by_cases hba : b = a
      · simp only [Prod.snd_sub, Pi.sub_apply, emN, em, amps, Fin.cases_succ, ite_eq_left hba]
        rw [← mul_sub, ← Complex.ofReal_sub, ← mul_sub, norm_mul, norm_neg, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bound a)).trans (factor_bound N hN)
      · simpa [emN, em, amps, hba] using hnonneg

/-! ## Więzy Gaussa w chwili początkowej -/

/-- Dla q = 1 dokładnie odzyskujemy prawo z L6. -/
theorem gaussQ_one (ψ : Y → DiracSpinor) (e : Fin 3 → Y → ℝ) (b : Y → ℝ) :
    GaussQ 1 ψ e b ↔ Gauss ψ e b := by
  simp [GaussQ, Gauss]

/-- Przy q = 0 prawą stronę więzu L6 zerujemy, podstawiając za tło gęstość spinora. -/
theorem gaussQ_zero (ψ : Y → DiracSpinor) (e : Fin 3 → Y → ℝ) (b : Y → ℝ) :
    GaussQ 0 ψ e b ↔ Gauss ψ e (fun y => diracDensity (ψ y)) := by
  simp [GaussQ, Gauss]

/-- Punkt, w którym cały spinor początkowy znika. -/
def quarter : Y := ![(1 / 4 : ℝ), 0, 0]

/-- W tym punkcie gęstość spinora jest zerowa. -/
theorem rho_quarter : rho0 quarter = 0 := by
  have ht : 2 * Real.pi * (4 : ℝ)⁻¹ = Real.pi / 2 := by ring
  simp [rho0_formula, quarter, ht]

/-- W punkcie (1/4, 0, 0) każda rodzina pochodnych daje dywergencję −2. -/
theorem div_quarter (d : Fin 3 → ℝ)
    (hd : ∀ a, HasDerivAt (fun s => contInitEB a (Function.update quarter a s))
      (d a) (quarter a)) : ∑ a, d a = -2 := by
  obtain ⟨d', hd', hs⟩ := corrected_gauss quarter
  rw [show d = d' from funext fun a => (hd a).unique (hd' a), hs]
  change rho0 quarter - 2 = -2
  rw [rho_quarter, zero_sub]

/-- Zmienianie tła lub spinora nie usuwa sprzeczności z zerową dywergencją przy q = 0. -/
theorem free_gauss_cont_false (ψ : Y → DiracSpinor) (b : Y → ℝ) :
    ¬ GaussQ 0 ψ contInitEB b := by
  intro h
  obtain ⟨d, hd, hs⟩ := h quarter
  rw [div_quarter d hd, zero_mul] at hs
  norm_num at hs

/-- Ten sam kontrprzykład zapisany wyłącznie w języku istniejącej bramki L6. -/
theorem free_gauss_cont_L6 : ¬ Gauss contInitPsi contInitEB rho0 :=
  fun h => free_gauss_cont_false contInitPsi bgB ((gaussQ_zero _ _ _).mpr h)

/-- Dla dokładnego startu B i stałego tła 2 dopuszczalne jest wyłącznie q = 1. -/
theorem gauss_cont_iff (q : ℝ) :
    GaussQ q contInitPsi contInitEB bgB ↔ q = 1 := by
  constructor
  · intro h
    obtain ⟨d, hd, hs⟩ := h quarter
    change ∑ a, d a = q * (rho0 quarter - 2) at hs
    rw [div_quarter d hd, rho_quarter] at hs
    linarith
  · rintro rfl
    exact (gaussQ_one _ _ _).mpr corrected_gauss

/-- Po usunięciu korekty podłużnej pole poprzeczne spełnia swobodne prawo Gaussa. -/
theorem free_gauss_cont_transverse (ψ : Y → DiracSpinor) (b : Y → ℝ) :
    GaussQ 0 ψ contInitE b := by
  intro y
  exact ⟨0, transverse y, by simp⟩

/-- Pierwszy następnik zera wzdłuż osi 0, na torusie dyskretnym. -/
def firstSite (N : ℕ) : X N := fun a => if a = 0 then 1 else 0

/-- Gęstość w wybranym węźle dla boku co najmniej trzy. -/
theorem rho_first {N : ℕ} (hN : 2 ≤ N) :
    rho0 (physCoord N (firstSite N)) = 2 * Real.cos (δ N) ^ 2 := by
  cases N with
  | zero => omega
  | succ n => simp [rho0_formula, δ, physCoord, firstSite, uniformDims]

/-- Dokładny defekt Gaussa przy q = 0, niezależny od spinora i tła. -/
theorem free_gauss_first (N : ℕ) (hN : 2 ≤ N)
    (ψ : DiracField (uniformDims N)) (b : X N → ℝ) :
    gaussDW 0 b ψ (sampledInitEB N) (firstSite N) =
      -(2 * meshH N ^ 3 * Real.sin (δ N) ^ 2) := by
  have hs := congrFun (exact_start (by omega : N + 1 ≥ 3)) (firstSite N)
  change divergence (sampledInitEB N) (firstSite N) -
    1 * (bgN N (firstSite N) - 2 * meshH N ^ 3) = 0 at hs
  rw [bgN_scale, rho_first hN] at hs
  rw [gaussDW, zero_mul, sub_zero]
  linear_combination hs + (2 * meshH N ^ 3) * Real.sin_sq_add_cos_sq (δ N)

/-- Na wszystkich siatkach o boku co najmniej trzy start B łamie swobodny więz. -/
theorem free_gauss_grid_false (N : ℕ) (hN : 2 ≤ N)
    (ψ : DiracField (uniformDims N)) (b : X N → ℝ) :
    gaussDW 0 b ψ (sampledInitEB N) ≠ 0 := by
  intro h
  have hz := congrFun h (firstSite N)
  rw [free_gauss_first N hN, Pi.zero_apply] at hz
  have hs := Real.sin_pos_of_pos_of_lt_pi (δpos N) (δsmall hN)
  have hh := hpos N
  exact (ne_of_lt (neg_neg_of_pos (by positivity))) hz

/-- Wariant B przy tle z L6 wymusza jednostkowe sprzężenie również na siatce. -/
theorem gauss_grid_iff (N : ℕ) (hN : 2 ≤ N) (q : ℝ) :
    gaussDW q (fun _ => 2 * meshH N ^ 3) (sampledInitPsi N) (sampledInitEB N) = 0 ↔
      q = 1 := by
  have hu := exact_start (by omega : N + 1 ≥ 3)
  constructor
  · intro h
    by_contra hn
    apply free_gauss_grid_false N hN (sampledInitPsi N) (fun _ => 2 * meshH N ^ 3)
    funext x
    have hq := congrFun h x
    have h1 := congrFun hu x
    simp only [gaussDW, Pi.zero_apply, zero_mul, sub_zero, one_mul] at hq h1 ⊢
    apply (mul_eq_zero.mp (show (q - 1) * divergence (sampledInitEB N) x = 0 by
      linear_combination q * h1 - hq)).resolve_left (sub_ne_zero.mpr hn)
  · rintro rfl
    exact hu

/-- Bez poprawki podłużnej swobodne prawo Gaussa zachodzi dla każdego rozmiaru siatki. -/
theorem free_gauss_grid_transverse (N : ℕ)
    (ψ : DiracField (uniformDims N)) (b : X N → ℝ) :
    gaussDW 0 b ψ (sampledInitE N) = 0 := by
  funext x
  simp only [gaussDW, zero_mul, sub_zero]
  exact congrFun (transverse_preserved N).2.1 x

/-- Dla jednego lub dwóch węzłów na osi druga harmoniczna próbkowana w węzłach
jest stała. Wszystkie próbki ciągłej gęstości wynoszą wówczas 2. -/
theorem rho_small (N : ℕ) (hN : N < 2) (x : X N) :
    rho0 (physCoord N x) = 2 := by
  have hc (a : Fin 3) : Real.cos (4 * Real.pi * physCoord N x a) = 1 := by
    have hv : (x a).val < N + 1 := (x a).isLt
    by_cases hz : (x a).val = 0
    · simp [physCoord, hz]
    · have h1 : (x a).val = 1 := by omega
      have hn : (N : ℝ) = 1 := by exact_mod_cast (show N = 1 by omega)
      have ht : 4 * Real.pi * physCoord N x a = 2 * Real.pi := by
        rw [physCoord, h1, meshH, hn, Nat.cast_one]
        ring
      rw [ht, Real.cos_two_pi]
  have hs := rho0_trig (physCoord N x)
  simp only [hc, mul_one] at hs
  norm_num [Fin.sum_univ_three, weights] at hs
  linarith

/-- Na dwóch najmniejszych siatkach zanika sama poprawka Greena.
Dowód korzysta z jednoznaczności rozwiązania Poissona i nie dzieli przez sin δ. -/
theorem sampled_small (N : ℕ) (hN : N < 2) : sampledInitEB N = sampledInitE N := by
  have hb (x : X N) : bgN N x = meshH N ^ 3 * 2 := by
    rw [bgN_scale, rho_small N hN]
  have hr : rhsN N = 0 := by
    funext x
    have hc : (Fintype.card (X N) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [rhsN, meanN, hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply]
    field_simp
    simp
  have hp : potentialB N = 0 := by
    symm
    apply poissonB_unique N 0 (by simp)
    rw [hr]
    funext x
    simp [lap, divergence, diff, electro]
  funext a x
  simp [sampledInitEB, hp, electro]

/-- Pełna klasyfikacja rozmiarów siatki dla q = 0, obejmująca przypadki zdegenerowane. -/
theorem free_gauss_grid_iff (N : ℕ) (ψ : DiracField (uniformDims N)) (b : X N → ℝ) :
    gaussDW 0 b ψ (sampledInitEB N) = 0 ↔ N < 2 := by
  constructor
  · intro h
    exact lt_of_not_ge fun hN => free_gauss_grid_false N hN ψ b h
  · intro hN
    rw [sampled_small N hN]
    exact free_gauss_grid_transverse N ψ b

/-- Po usunięciu trzech modów podłużnych ten sam mod poprzeczny daje oba
niekorygowane pola na siatce, również dla zdegenerowanych rozmiarów. -/
theorem transverse_grid (N : ℕ) (a : Fin 3) (x : X N) :
    meshH N * atLink (km 0) (em 0).1 a (mid N a (physCoord N x)) = sampledInitA N a x ∧
    meshH N ^ 2 * atLink (km 0) (em 0).2 a (mid N a (physCoord N x)) = sampledInitE N a x := by
  rw [em, a_transverse, e_transverse, (transverse_mid N a _).1, (transverse_mid N a _).2]
  exact ⟨rfl, rfl⟩

/-! ## Odczyt w środku łącza i w węźle -/

/-- Odwrócenie skali potencjału daje dokładną wartość w środku łącza. -/
theorem a_mid_exact (N : ℕ) (a : Fin 3) (x : X N) :
    (meshH N)⁻¹ * sampledInitA N a x = contInitA a (mid N a (physCoord N x)) := by
  rw [← a_grid_all, inv_mul_cancel_left₀ (hpos N).ne', emN, a_sum]

/-- W środku łącza zostaje tylko różnica amplitud. -/
theorem e_mid_error (N : ℕ) (hN : 2 ≤ N) (a : Fin 3) (x : X N) :
    (meshH N ^ 2)⁻¹ * sampledInitEB N a x - contInitEB a (mid N a (physCoord N x)) =
      weights a * (factor (δ N) - factor 0) *
        Real.sin (4 * Real.pi * mid N a (physCoord N x) a) := by
  rw [← e_grid N hN, inv_mul_cancel_left₀ (pow_ne_zero 2 (hpos N).ne'), ← e_init,
    emN, em, e_sum, e_sum]
  ring

/-- Oszacowanie rzędu h² w środku łącza jest wspólne dla wszystkich węzłów i kierunków. -/
theorem e_mid_bound (N : ℕ) (hN : 7 ≤ N) (a : Fin 3) (x : X N) :
    |(meshH N ^ 2)⁻¹ * sampledInitEB N a x - contInitEB a (mid N a (physCoord N x))| ≤
      C * meshH N ^ 2 := by
  rw [e_mid_error N (by omega), abs_mul, abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bound a)).trans (factor_bound N hN)

/-- Przeniesienie punktu pomiaru o pół kroku wnosi najwyżej h/2. -/
theorem e_half_step (N : ℕ) (a : Fin 3) (y : Y) :
    |contInitEB a (mid N a y) - contInitEB a y| ≤ meshH N / 2 := by
  have hp := Real.pi_pos
  rw [contInitEB, contInitEB, (transverse_mid N a y).2, add_sub_add_left_eq_sub,
    ← sub_div, ← mul_sub, abs_div, abs_of_pos (show 0 < 4 * Real.pi by positivity),
    abs_mul, div_le_iff₀ (by positivity)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_bound a)).trans ?_
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  simp only [mid, Function.update_self]
  rw [show 4 * Real.pi * (y a + meshH N / 2) - 4 * Real.pi * y a = δ N by unfold δ; ring,
    abs_of_pos (δpos N)]
  exact le_of_eq (by unfold δ; ring)

/-- Oszacowanie odczytu w węźle, ze współczynnikiem 1/2 przy błędzie pierwszego rzędu. -/
theorem e_node_bound (N : ℕ) (hN : 7 ≤ N) (a : Fin 3) (x : X N) :
    |(meshH N ^ 2)⁻¹ * sampledInitEB N a x - contInitEB a (physCoord N x)| ≤
      meshH N / 2 + C * meshH N ^ 2 := by
  rw [add_comm]
  exact (abs_sub_le _ (contInitEB a (mid N a (physCoord N x))) _).trans
    (add_le_add (e_mid_bound N hN a x) (e_half_step N a (physCoord N x)))

/-- W zerze każdy kierunek ma dokładnie znany błąd niecentrowanego odczytu. -/
theorem e_node_origin (N : ℕ) (hN : 2 ≤ N) (a : Fin 3) :
    (meshH N ^ 2)⁻¹ * sampledInitEB N a 0 - contInitEB a (physCoord N 0) =
      weights a * (meshH N / 2) := by
  have hd := δpos N
  have hs := Real.sin_pos_of_pos_of_lt_pi hd (δsmall hN)
  have he : Real.sin (δ N) / (4 * Real.pi * Real.sinc (δ N)) = meshH N / 2 := by
    rw [Real.sinc_of_ne_zero hd.ne']
    field_simp
    unfold δ
    ring
  rw [link_formula (by omega : N + 1 ≥ 3), sampledInitE, ← mul_add,
    inv_mul_cancel_left₀ (pow_ne_zero 2 (hpos N).ne'), contInitEB, add_sub_add_left_eq_sub]
  have hz : physCoord N 0 a = 0 := by simp [physCoord]
  rw [hz, mul_zero, zero_add, Real.sin_zero, mul_zero, zero_div, sub_zero, mul_div_assoc, he]

/-- Żądana dolna granica h/2 jest osiągana na łączu osi 0 w zerze. -/
theorem e_node_origin_eq (N : ℕ) (hN : 2 ≤ N) :
    |(meshH N ^ 2)⁻¹ * sampledInitEB N 0 0 - contInitEB 0 (physCoord N 0)| =
      meshH N / 2 := by
  rw [e_node_origin N hN]
  change |1 * (meshH N / 2)| = _
  rw [one_mul, abs_of_pos (half_pos (hpos N))]

/-- Dokładny błąd h/2 dotyczy również metryki całej trójki pól użytej w L6. -/
theorem readState_origin (N : ℕ) (hN : 2 ≤ N) :
    dist (readState N (sampledInitPsi N, sampledInitA N, sampledInitEB N) 0)
      (contInitPsi (physCoord N 0), fun a => contInitA a (physCoord N 0),
        fun a => contInitEB a (physCoord N 0)) = meshH N / 2 := by
  rw [readState_initial, Prod.dist_eq, dist_self, Prod.dist_eq, dist_self]
  have hh := (half_pos (hpos N)).le
  apply le_antisymm
  · refine max_le hh (max_le hh ((dist_pi_le_iff hh).mpr fun a => ?_))
    rw [Real.dist_eq, e_node_origin N hN, abs_mul, abs_of_nonneg hh]
    exact mul_le_of_le_one_left hh (weight_bound a)
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    refine le_trans ?_ (dist_le_pi_dist _ _ 0)
    rw [Real.dist_eq]
    exact (e_node_origin_eq N hN).ge

/-- Nie istnieje stała dla błędu rzędu h² w odczycie węzłowym, nawet w chwili zerowej. -/
theorem e_node_no_quadratic :
    ¬ ∃ (M : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ (a : Fin 3) (x : X N),
      |(meshH N ^ 2)⁻¹ * sampledInitEB N a x - contInitEB a (physCoord N x)| ≤
        M * meshH N ^ 2 := by
  rintro ⟨M, N₀, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
  let N := max 2 (max n N₀)
  have hN : 2 ≤ N := le_max_left _ _
  have hnN : n ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm : 2 * M < N := hn.trans_le (by exact_mod_cast hnN)
  have he := h N (le_trans (le_max_right _ _) (le_max_right _ _)) 0 0
  rw [e_node_origin_eq N hN, meshH] at he
  field_simp at he
  linarith

/-! ## Alternatywny odczyt startowy na węźle -/

/-- Średnia pól obu łączy przylegających do węzła wzdłuż tej samej osi.
Definicja dotyczy chwili początkowej i pozostawia `readState` bez zmian. -/
def avgE (N : ℕ) (a : Fin 3) (x : X N) : ℝ :=
  ((meshH N ^ 2)⁻¹ * sampledInitEB N a x +
    (meshH N ^ 2)⁻¹ * sampledInitEB N a (before a x)) / 2

/-- Uśrednienie usuwa część błędu nieparzystą w przesunięciu fazy.
Wzór obowiązuje również na łączach przecinających brzeg komórki okresowej. -/
theorem avgE_error (N : ℕ) (hN : 2 ≤ N) (a : Fin 3) (x : X N) :
    avgE N a x - contInitEB a (physCoord N x) =
      weights a * (factor (δ N) * Real.cos (δ N) - factor 0) *
        Real.sin (4 * Real.pi * physCoord N x a) := by
  have he (z : X N) :
      (meshH N ^ 2)⁻¹ * sampledInitEB N a z =
        contInitE a (physCoord N z) + weights a * factor (δ N) *
          Real.sin (4 * Real.pi * physCoord N z a + δ N) := by
    rw [link_formula (by omega : N + 1 ≥ 3), sampledInitE, ← mul_add,
      inv_mul_cancel_left₀ (pow_ne_zero 2 (hpos N).ne'), factor]
    ring
  have ht : contInitE a (physCoord N (before a x)) = contInitE a (physCoord N x) := by
    by_cases ha : a = 2
    · subst a
      simp [contInitE, physCoord, before]
    · simp [contInitE, ha]
  rw [avgE, he, he, ht, edge_periodic, Real.sin_add, Real.sin_sub, contInitEB,
    show factor 0 = 1 / (4 * Real.pi) by rw [factor, Real.sinc_zero, mul_one]]
  ring

/-- Po uśrednieniu mnożnik cos δ zmienia amplitudę najwyżej o π h² / 2. -/
theorem avg_factor_bound (N : ℕ) (hN : 7 ≤ N) :
    |factor (δ N) * Real.cos (δ N) - factor 0| ≤ Real.pi / 2 * meshH N ^ 2 := by
  have hp := Real.pi_pos
  have hd := δpos N
  have hsmall := delta_le_one hN
  have hs : 0 < Real.sinc (δ N) :=
    lt_of_lt_of_le (by norm_num) (sinc_control _ hd hsmall).1
  have h0 : 0 ≤ factor 0 := by rw [factor, Real.sinc_zero]; positivity
  have hf : factor 0 ≤ factor (δ N) := by
    rw [factor, factor, Real.sinc_zero, mul_one]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_of_le_one_right (by positivity) (Real.sinc_le_one _))
  have hc : 1 - Real.cos (δ N) ≤ δ N ^ 2 / 2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := δ N / 2)) 2
    rw [sq_abs, sq_abs] at hu
    have ht := Real.cos_two_mul_eq_one_sub (δ N / 2)
    rw [show 2 * (δ N / 2) = δ N by ring] at ht
    linarith only [hu, ht]
  apply abs_le.mpr
  constructor
  · have hcos : 0 ≤ Real.cos (δ N) := by nlinarith only [hc, hd, hsmall]
    have hlo := mul_le_mul_of_nonneg_right hf hcos
    have hhi := mul_le_mul_of_nonneg_left hc h0
    have hscale : factor 0 * (δ N ^ 2 / 2) = Real.pi / 2 * meshH N ^ 2 := by
      rw [factor, Real.sinc_zero, mul_one]
      unfold δ
      field_simp
      ring
    rw [hscale] at hhi
    linarith only [hlo, hhi]
  · have hhi := mul_le_of_le_one_right (h0.trans hf) (Real.cos_le_one (δ N))
    have hbound := (abs_le.mp (factor_bound N hN)).2
    have hcomp : C * meshH N ^ 2 ≤ Real.pi / 2 * meshH N ^ 2 :=
      mul_le_mul_of_nonneg_right (by unfold C; linarith only [hp]) (sq_nonneg _)
    linarith only [hhi, hbound, hcomp]

/-- Dwa sąsiednie łącza wystarczają do oszacowania rzędu h² w samym węźle. -/
theorem avgE_bound (N : ℕ) (hN : 7 ≤ N) (a : Fin 3) (x : X N) :
    |avgE N a x - contInitEB a (physCoord N x)| ≤ Real.pi / 2 * meshH N ^ 2 := by
  rw [avgE_error N (by omega), abs_mul, abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bound a)).trans (avg_factor_bound N hN)

end SeedCore.L6_VariantB.Fourier.VariantB
end

/-! ## Dwie różne specjalizacje Wariantu B dla dynamiki q = 0

Pełny start L6 daje swobodne rozwiązanie równań ewolucji z niezerową
stałą dywergencją. Start z korektą proporcjonalną do q przy q = 0
jest poprzeczny i spełnia również prawo Gaussa.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_VariantB.Fourier
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open Filter Topology
namespace VariantB

def full : Data (Fin 6) (Fin 4) := ⟨kd,spin,km,em⟩
def neutral : Data (Fin 6) (Fin 1) := ⟨kd,spin,fun _ => km 0,fun _ => em 0⟩

theorem full_init (m : ℝ) (y : Y) :
    full.limit m 0 y = (contInitPsi y, fun a => contInitA a y, fun a => contInitEB a y) := by
  rw [Data.limit_init]
  exact Prod.ext (spin_init y) (Prod.ext (funext fun a => a_init a y) (funext fun a => e_init a y))

theorem neutral_init (m : ℝ) (y : Y) :
    neutral.limit m 0 y = (contInitPsi y, fun a => contInitA a y, fun a => contInitE a y) := by
  rw [Data.limit_init]
  refine Prod.ext (spin_init y) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
  · simpa only [atNode, sumLink, neutral, Fin.sum_univ_one, em] using a_transverse 0 a y
  · simpa only [atNode, sumLink, neutral, Fin.sum_univ_one, em] using e_transverse 0 a y

theorem start_spin (N : ℕ) : onSpin N kd spin = sampledInitPsi N := by
  funext x
  simp only [onSpin, Pi.smul_apply, Finset.sum_apply, gridSpin_eval]
  exact spin_grid N x

theorem neutral_lattice_init (m r : ℝ) (N : ℕ) :
    neutral.lattice m r N neutral.em 0 = (sampledInitPsi N, sampledInitA N, sampledInitE N) := by
  rw [Data.lattice_init]
  refine Prod.ext (start_spin N) (Prod.ext (funext fun a => funext fun x => ?_)
    (funext fun a => funext fun x => ?_))
  · simp only [onLink, neutral, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one, gridLink_eval]
    exact (transverse_grid N a x).1
  · simp only [onLink, neutral, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one, gridLink_eval]
    exact (transverse_grid N a x).2

def path (m r : ℝ) (N : ℕ) : ℝ → State (uniformDims N) :=
  if 2 ≤ N then full.lattice m r N (emN N) else neutral.lattice m r N neutral.em

theorem path_init (m r : ℝ) (N : ℕ) :
    path m r N 0 = (sampledInitPsi N, sampledInitA N, sampledInitEB N) := by
  unfold path
  split
  next hN =>
    rw [Data.lattice_init]
    refine Prod.ext (start_spin N) (Prod.ext (funext fun a => funext fun x => ?_)
      (funext fun a => funext fun x => ?_))
    · simp only [onLink, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, gridLink_eval]
      exact a_grid N hN a x
    · simp only [onLink, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, gridLink_eval]
      exact e_grid N hN a x
  next hN =>
    rw [neutral_lattice_init, sampled_small N (lt_of_not_ge hN)]

theorem path_solves (m r : ℝ) (N : ℕ) :
    DiracMaxwellDynamics (meshH N*m) r 0 (fun s => (path m r N s).1)
      (fun s => (path m r N s).2.1) (fun s => (path m r N s).2.2) := by
  unfold path
  split
  · exact full.solves m r N (emN N)
  · exact neutral.solves m r N neutral.em

theorem path_unique (m r : ℝ) (N : ℕ) (g : ℝ → State (uniformDims N))
    (h : g 0 = (sampledInitPsi N, sampledInitA N, sampledInitEB N))
    (hg : DiracMaxwellDynamics (meshH N*m) r 0 (fun s => (g s).1)
      (fun s => (g s).2.1) (fun s => (g s).2.2)) : g = path m r N :=
  grid_unique N m r _ _ hg (path_solves m r N) (h.trans (path_init m r N).symm)

theorem path_rates (m r : ℝ) (N : ℕ) (hN : 7 ≤ N) {t T : ℝ} (ht : |t| ≤ T) (x : X N) :
    Rates N (readState N (path m r N (t / meshH N)) x)
      (centeredRead N (path m r N (t / meshH N)) x)
      (full.limit m t (physCoord N x)) (full.midTarget m N t (physCoord N x))
      (full.CD m r T) (full.CM T (fun _ => C)) (full.CR T (fun _ => C))
      (full.CA T (fun _ => C)) := by
  rw [path, ite_eq_left (show 2 ≤ N by omega)]
  exact full.rates m r N (emN N) (fun _ => C) (em_bound N hN) ht x

theorem path_uniform (m r : ℝ) : AllNodes (path m r) (full.limit m) := by
  intro T ε hT hε
  obtain ⟨j,hj⟩ := full.uniform m r emN (fun _ => C)
    ((eventually_ge_atTop 7).mono fun N h => em_bound N h) T ε hT hε
  refine ⟨max 2 j,fun N hN t ht x => ?_⟩
  rw [path, ite_eq_left (max_le_iff.mp hN).1]
  exact hj N (max_le_iff.mp hN).2 t ht x

theorem neutral_uniform (m r : ℝ) :
    AllNodes (fun N => neutral.lattice m r N neutral.em) (neutral.limit m) :=
  neutral.uniform_exact m r

theorem full_grid_constraint (m r : ℝ) (N : ℕ) (s : ℝ) (b : X N → ℝ) :
    gaussDW 0 b (path m r N s).1 (path m r N s).2.2 = 0 ↔ N < 2 := by
  have hh := gaussDW_conserved (meshH N*m) r 0 b _ _ _ (path_solves m r N) s 0
  rw [hh, path_init]
  exact free_gauss_grid_iff _ _ _

theorem neutral_grid_constraint (m r : ℝ) (N : ℕ) (s : ℝ) (b : X N → ℝ) :
    gaussDW 0 b (neutral.lattice m r N neutral.em s).1
      (neutral.lattice m r N neutral.em s).2.2 = 0 := by
  have hh := gaussDW_conserved (meshH N*m) r 0 b _ _ _ (neutral.solves m r N neutral.em) s 0
  rw [hh, neutral_lattice_init]
  exact free_gauss_grid_transverse _ _ _

/-- Ten sam warunek w każdej chwili, także przy tle zależnym od położenia. -/
theorem constraint_iff {ι κ : Type} [Fintype ι] [Fintype κ] (d : Data ι κ)
    (m t : ℝ) (b : Y → ℝ) :
    GaussQ 0 (fun y => (d.limit m t y).1) (fun a y => (d.limit m t y).2.2 a) b ↔
      GaussQ 0 (fun y => (d.limit m 0 y).1) (fun a y => (d.limit m 0 y).2.2 a) b := by
  refine (continuum_gauss_iff d.km (fun i => (d.fieldAmp t i).2)
    (fun y => (d.limit m t y).1) b).trans (Iff.trans ?_
    (continuum_gauss_iff d.km (fun i => (d.fieldAmp 0 i).2)
      (fun y => (d.limit m 0 y).1) b).symm)
  simp only [Data.div_fixed]

theorem full_constraint_fails (m t : ℝ) (b : Y → ℝ) :
    ¬ GaussQ 0 (fun y => (full.limit m t y).1) (fun a y => (full.limit m t y).2.2 a) b := by
  rw [constraint_iff full m t]
  simp only [full_init]
  exact free_gauss_cont_false _ _

theorem neutral_constraint (m t : ℝ) (b : Y → ℝ) :
    GaussQ 0 (fun y => (neutral.limit m t y).1) (fun a y => (neutral.limit m t y).2.2 a) b := by
  rw [constraint_iff neutral m t]
  simp only [neutral_init]
  exact free_gauss_cont_transverse _ _

theorem quadratic_impossible (m r : ℝ) :
    ¬ ∃ (M : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ t : ℝ, |t| ≤ 1 → ∀ x : X N,
      dist (readState N (path m r N (t/meshH N)) x).2 (full.limit m t (physCoord N x)).2 ≤
        M * meshH N^2 := by
  rintro ⟨M,j,h⟩
  refine e_node_no_quadratic ⟨M,j,fun N hN a x => ?_⟩
  have hh := h N hN 0 (by norm_num) x
  rw [zero_div, path_init, readState_initial, full_init] at hh
  rw [Prod.dist_eq, max_le_iff] at hh
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (fun b => (meshH N^2)⁻¹ * sampledInitEB N b x)
    (fun b => contInitEB b (physCoord N x)) a).trans hh.2

end VariantB

end SeedCore.L6_VariantB.Fourier
end

/-! ## Wystarczający warunek na okno czasowe w Wariancie B -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_VariantB.Fourier
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open Filter Topology
open SeedCore.L4_DiracWilsonWellPosed (State)

namespace VariantB
theorem path_growing (m r : ℝ) (T : ℕ → ℝ)
    (ht : Tendsto (fun N => T N * meshH N) atTop (𝓝 0)) :
    Window T readState (path m r) (full.limit m) := by
  intro ε he
  obtain ⟨j,hj⟩ := full.growing m r emN (fun _ => C)
    ((eventually_ge_atTop 7).mono fun N h => em_bound N h) T ht ε he
  refine ⟨max 2 j,fun N hN t hut x => ?_⟩
  rw [path, ite_eq_left (max_le_iff.mp hN).1]
  exact hj N (max_le_iff.mp hN).2 t hut x

theorem path_growing_zero (m : ℝ) (T : ℕ → ℝ)
    (ht : Tendsto (fun N => T N * meshH N^2) atTop (𝓝 0)) :
    Window T centeredRead (path m 0) (full.limit m) := by
  intro ε he
  obtain ⟨j,hj⟩ := full.growing_centered_zero m emN (fun _ => C)
    ((eventually_ge_atTop 7).mono fun N h => em_bound N h) T ht ε he
  refine ⟨max 2 j,fun N hN t hut x => ?_⟩
  rw [path, ite_eq_left (max_le_iff.mp hN).1]
  exact hj N (max_le_iff.mp hN).2 t hut x

end VariantB

end SeedCore.L6_VariantB.Fourier
end

/-! ## Ostry warunek na okna czasowe dla pełnego startu B przy q = 0

Dla pełnych danych B, w ewolucji z zamrożoną niezerową dywergencją,
błąd potencjału z pierwotnego odczytu L6 zawiera dokładnie −t h/2 na
pierwszej osi w początku. To nie jest trajektoria Gaussa dla q = 0.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_VariantB.Fourier
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open Filter Topology
open SeedCore.L4_DiracWilsonWellPosed (State)

open NormedSpace
namespace VariantB

theorem flow_of_kernel {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : E →L[ℂ] E) (u : E) (hu : G u = 0) (t : ℝ) : flow G t u = u := by
  have hd (s : ℝ) : HasDerivAt (fun z => flow G z u) 0 s := by
    refine (flow_deriv G s u).congr_deriv ?_
    have hc : Commute G (s • G) := (Commute.refl G).smul_right _
    have hv := DFunLike.congr_fun hc.exp_right.eq u
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hu, map_zero] at hv
    exact hv
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [flow_zero] using h

theorem supported_on_axis (p : Y) (u : Pol) (b : Fin 3)
    (hp : ∀ a, a ≠ b → p a = 0) (hu : ∀ a, a ≠ b → u a = 0) : rotor p u = 0 := by
  funext a
  rw [rotor_apply, Pi.zero_apply]
  by_cases h : a+1 = b
  · have h' : a+2 ≠ b := by omega
    rw [hp _ h', hu _ h', zero_smul, smul_zero, sub_zero]
  · rw [hp _ h, hu _ h, zero_smul, smul_zero, sub_zero]

theorem fixed_e (p : Y) (c : ℝ) (i : Fin 4)
    (h : ∀ a, km i a = 0 → p a = 0) (t : ℝ) :
    (flow (mGen p) t (amps c i)).2 0 = (amps c i).2 0 := by
  cases i using Fin.cases with
  | zero =>
    have hp (a : Fin 3) (ha : a ≠ 0) : p a = 0 := h a (by simp [km, axis, ha])
    have hd (s : ℝ) : HasDerivAt (fun z => (flow (mGen p) z (amps c 0)).2 0) 0 s := by
      refine (hasDerivAt_pi.mp (deriv_right (flow_deriv (mGen p) s (amps c 0))) 0).congr_deriv ?_
      change curlSq p (flow (mGen p) s (amps c 0)).1 0 = 0
      rw [curlSq]
      exact Finset.sum_eq_zero fun b _ => by
        by_cases hb : b = 0
        · rw [hb, sub_self, mul_zero]
        · rw [hp _ hb, Complex.ofReal_zero, zero_mul]
    have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa only [flow_zero] using he
  | succ b =>
    have hp (a : Fin 3) (ha : a ≠ b) : p a = 0 := h a (by simp [km, axis, ha])
    have h₀ : ebGen p (transport p (amps c b.succ)) = 0 := by
      have ha : (amps c b.succ).1 = 0 := by simp [amps]
      have he := supported_on_axis p (amps c b.succ).2 b hp (fun a h => by
        simp [amps, Ne.symm h])
      rw [transport_apply, ebGen_apply]
      simp only [ha, map_zero, he, neg_zero]
      rfl
    have hh := field_flow p (amps c b.succ) t
    rw [flow_of_kernel _ _ h₀, transport_apply, transport_apply] at hh
    exact congrFun (Prod.mk.inj hh).1 0

theorem affine_a (p : Y) (c : ℝ) (i : Fin 4)
    (h : ∀ a, km i a = 0 → p a = 0) (t : ℝ) :
    (flow (mGen p) t (amps c i)).1 0 = (amps c i).1 0 - t • (amps c i).2 0 := by
  have hd (s : ℝ) : HasDerivAt (fun z => (flow (mGen p) z (amps c i)).1 0 +
      z • (amps c i).2 0) 0 s := by
    refine ((hasDerivAt_pi.mp (deriv_left (flow_deriv (mGen p) s (amps c i))) 0).add
      ((hasDerivAt_id' s).smul_const ((amps c i).2 0))).congr_deriv ?_
    simp only [mGen_apply, mRhs, Pi.neg_apply, fixed_e _ _ _ h, one_smul, neg_add_cancel]
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [eq_sub_iff_add_eq]
  simpa only [flow_zero, zero_smul, add_zero] using hh

theorem first_axis (p : Fin 4 → Y) (c t : ℝ) (y : Y)
    (h : ∀ i a, km i a = 0 → p i a = 0) :
    sumLink km (fun i => (flow (mGen (p i)) t (amps c i)).1) 0 y =
      sumLink km (fun i => (amps c i).1) 0 y - t * sumLink km (fun i => (amps c i).2) 0 y := by
  rw [sumLink, sumLink, sumLink, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [atLink, affine_a _ _ _ (h i), sub_mul, Complex.real_smul, mul_assoc,
    Complex.sub_re, Complex.re_ofReal_mul]


theorem first_axis_cont (m t : ℝ) (y : Y) :
    (full.limit m t y).2.1 0 = contInitA 0 y - t * contInitEB 0 y := by
  have hh := first_axis (fun i => freq (km i)) 0 t y
    (fun i a h => by simp [freq, h])
  exact hh.trans (by rw [sumLink, sumLink, a_sum, show amps 0 = em from rfl, e_init])

theorem first_axis_grid (m r t : ℝ) (N : ℕ) (hN : 2 ≤ N) (x : X N) :
    (readState N (path m r N (t/meshH N)) x).2.1 0 =
      contInitA 0 (physCoord N x) - t * ((meshH N ^ 2)⁻¹ * sampledInitEB N 0 x) := by
  rw [path, ite_eq_left hN, Data.lattice, read_grid]
  have hh := first_axis (fun i => sim N (km i)) (δ N) t (mid N 0 (physCoord N x))
    (fun i a h => by simp [sim, angle, freq, h])
  refine hh.trans ?_
  rw [sumLink, sumLink, a_sum, (transverse_mid _ _ _).1, show amps (δ N) = emN N from rfl,
    ← e_grid N hN, inv_mul_cancel_left₀ (pow_ne_zero _ (hpos N).ne')]

/-- Bez rekonstrukcji w węźle występuje świecki błąd potencjału także przy r=0. -/
theorem secular_error (m r t : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    (readState N (path m r N (t/meshH N)) 0).2.1 0 -
      (full.limit m t (physCoord N 0)).2.1 0 = -t * (meshH N / 2) := by
  have hh : (meshH N ^ 2)⁻¹ * sampledInitEB N 0 0 - contInitEB 0 (physCoord N 0) =
      meshH N / 2 := by simpa only [show weights 0 = 1 from rfl, one_mul] using e_node_origin N hN 0
  rw [first_axis_cont, first_axis_grid _ _ _ _ hN, ← hh]
  ring

theorem path_distance_lower (m r t : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    |t| * (meshH N / 2) ≤ dist (readState N (path m r N (t/meshH N)) 0)
      (full.limit m t (physCoord N 0)) := by
  have ha := dist_le_pi_dist (readState N (path m r N (t/meshH N)) 0).2.1
    (full.limit m t (physCoord N 0)).2.1 0
  rw [Real.dist_eq, secular_error m r t N hN, abs_mul, abs_neg,
    abs_of_pos (half_pos (hpos N))] at ha
  rw [Prod.dist_eq, Prod.dist_eq]
  exact ha.trans (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Klasyfikacja wszystkich nieujemnych okien czasowych dla tego odczytu danych B. -/
theorem path_window_iff (m r : ℝ) (T : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N) :
    Window T readState (path m r) (full.limit m) ↔
      Tendsto (fun N => T N * meshH N) atTop (𝓝 0) := by
  refine ⟨?_,path_growing m r T⟩
  intro h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨j,hj⟩ := h (ε/2) (half_pos he)
  refine eventually_atTop.2 ⟨max 2 j,fun N hN => ?_⟩
  obtain ⟨h₂,hj'⟩ := max_le_iff.mp hN
  have h₀ := (path_distance_lower m r (T N) N h₂).trans_lt
    (hj N hj' (T N) (abs_of_nonneg (hT N)).le 0)
  rw [abs_of_nonneg (hT N)] at h₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hT N) (hpos N).le)]
  linarith

end VariantB

end SeedCore.L6_VariantB.Fourier
end

namespace SeedCore.L6_VariantB

/-! ## Audyt zależności -/

#print axioms Fourier.VariantB.axis
#print axioms Fourier.VariantB.phase_axis
#print axioms Fourier.VariantB.kd
#print axioms Fourier.VariantB.spin
#print axioms Fourier.VariantB.cos_pair
#print axioms Fourier.VariantB.sin_pair
#print axioms Fourier.VariantB.spin_init
#print axioms Fourier.VariantB.spin_grid
#print axioms Fourier.VariantB.km
#print axioms Fourier.VariantB.amps
#print axioms Fourier.VariantB.em
#print axioms Fourier.VariantB.emN
#print axioms Fourier.VariantB.a_transverse
#print axioms Fourier.VariantB.e_transverse
#print axioms Fourier.VariantB.a_sum
#print axioms Fourier.VariantB.e_sum
#print axioms Fourier.VariantB.a_init
#print axioms Fourier.VariantB.e_init
#print axioms Fourier.VariantB.transverse_mid
#print axioms Fourier.VariantB.a_grid_all
#print axioms Fourier.VariantB.grid_fields
#print axioms Fourier.VariantB.a_grid
#print axioms Fourier.VariantB.e_grid
#print axioms Fourier.VariantB.C
#print axioms Fourier.VariantB.C_nonneg
#print axioms Fourier.VariantB.delta_le_one
#print axioms Fourier.VariantB.factor_bound
#print axioms Fourier.VariantB.weight_bound
#print axioms Fourier.VariantB.em_bound
#print axioms Fourier.VariantB.gaussQ_one
#print axioms Fourier.VariantB.gaussQ_zero
#print axioms Fourier.VariantB.quarter
#print axioms Fourier.VariantB.rho_quarter
#print axioms Fourier.VariantB.div_quarter
#print axioms Fourier.VariantB.free_gauss_cont_false
#print axioms Fourier.VariantB.free_gauss_cont_L6
#print axioms Fourier.VariantB.gauss_cont_iff
#print axioms Fourier.VariantB.free_gauss_cont_transverse
#print axioms Fourier.VariantB.firstSite
#print axioms Fourier.VariantB.rho_first
#print axioms Fourier.VariantB.free_gauss_first
#print axioms Fourier.VariantB.free_gauss_grid_false
#print axioms Fourier.VariantB.gauss_grid_iff
#print axioms Fourier.VariantB.free_gauss_grid_transverse
#print axioms Fourier.VariantB.rho_small
#print axioms Fourier.VariantB.sampled_small
#print axioms Fourier.VariantB.free_gauss_grid_iff
#print axioms Fourier.VariantB.transverse_grid
#print axioms Fourier.VariantB.a_mid_exact
#print axioms Fourier.VariantB.e_mid_error
#print axioms Fourier.VariantB.e_mid_bound
#print axioms Fourier.VariantB.e_half_step
#print axioms Fourier.VariantB.e_node_bound
#print axioms Fourier.VariantB.e_node_origin
#print axioms Fourier.VariantB.e_node_origin_eq
#print axioms Fourier.VariantB.readState_origin
#print axioms Fourier.VariantB.e_node_no_quadratic
#print axioms Fourier.VariantB.avgE
#print axioms Fourier.VariantB.avgE_error
#print axioms Fourier.VariantB.avg_factor_bound
#print axioms Fourier.VariantB.avgE_bound
#print axioms Fourier.VariantB.full
#print axioms Fourier.VariantB.neutral
#print axioms Fourier.VariantB.full_init
#print axioms Fourier.VariantB.neutral_init
#print axioms Fourier.VariantB.start_spin
#print axioms Fourier.VariantB.neutral_lattice_init
#print axioms Fourier.VariantB.path
#print axioms Fourier.VariantB.path_init
#print axioms Fourier.VariantB.path_solves
#print axioms Fourier.VariantB.path_unique
#print axioms Fourier.VariantB.path_rates
#print axioms Fourier.VariantB.path_uniform
#print axioms Fourier.VariantB.neutral_uniform
#print axioms Fourier.VariantB.full_grid_constraint
#print axioms Fourier.VariantB.neutral_grid_constraint
#print axioms Fourier.VariantB.constraint_iff
#print axioms Fourier.VariantB.full_constraint_fails
#print axioms Fourier.VariantB.neutral_constraint
#print axioms Fourier.VariantB.quadratic_impossible
#print axioms Fourier.VariantB.path_growing
#print axioms Fourier.VariantB.path_growing_zero
#print axioms Fourier.VariantB.flow_of_kernel
#print axioms Fourier.VariantB.supported_on_axis
#print axioms Fourier.VariantB.fixed_e
#print axioms Fourier.VariantB.affine_a
#print axioms Fourier.VariantB.first_axis
#print axioms Fourier.VariantB.first_axis_cont
#print axioms Fourier.VariantB.first_axis_grid
#print axioms Fourier.VariantB.secular_error
#print axioms Fourier.VariantB.path_distance_lower
#print axioms Fourier.VariantB.path_window_iff

end SeedCore.L6_VariantB
