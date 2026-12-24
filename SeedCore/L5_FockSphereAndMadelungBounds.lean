import SeedCore.L0_RayActionAndPhaseSymmetry

/-!
# Fala 30C · Sfera Focka i ostre granice porządku Madelunga

A. Geometria stereograficzna identyfikuje ℝ³ z jednostkowym Ziarnem bez jednego
punktu. Współrzędne w ℝ⁴ są rzeczywistymi składowymi dwóch amplitud. Odczyt
kierunku w ℝ³ ma osobną konwencję (X, Im C, Re C). Skala p₀ jest zadana.
Tożsamość cięciwy opisuje czynnik geometryczny w przestrzeni pędów. Nie daje
operatora Schrödingera ani Diraca, widma wodoru czy dynamiki orbitali.

B. Porównujemy wartości zadanego funkcjonału na parach liczb naturalnych.
Warunek ℓ < n zawęża wyłącznie dziedzinę indeksów. Nie wyprowadzamy ekranowania,
energii jonizacji ani fizycznej obsady powłok. Kryterium 31.b pozostaje otwarte.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_FockSphereAndMadelungBounds

open SeedCore.L0_Seed
open SeedCore.L0_RayActionAndPhaseSymmetry (direction coordinate_conventions)

/-! ## A. Ziarno, rzeczywiste współrzędne i rzut Focka -/

/-- Kolejność Re u₁, Im u₁, Re u₂, Im u₂. Indeks 3 oznacza czwartą współrzędną. -/
def seedToR4 (u : SeedPair) : Fin 4 → ℝ := ![u.1.re, u.1.im, u.2.re, u.2.im]

def r4ToSeed (u : Fin 4 → ℝ) : SeedPair := (⟨u 0, u 1⟩, ⟨u 2, u 3⟩)

theorem r4ToSeed_seedToR4 (u : SeedPair) : r4ToSeed (seedToR4 u) = u := rfl

theorem seedToR4_r4ToSeed (u : Fin 4 → ℝ) : seedToR4 (r4ToSeed u) = u := by
  funext i
  fin_cases i <;> rfl

/-- Suma kwadratów jest euklidesowa. Norma domyślna typu funkcji skończonych
jest normą maksimum, więc nie korzystamy z niej jako normy euklidesowej. -/
theorem seedToR4_normSq (u : SeedPair) : ∑ i, (seedToR4 u i)^2 = normSq u := by
  rw [Fin.sum_univ_four]
  change u.1.re^2 + u.1.im^2 + u.2.re^2 + u.2.im^2 = _
  simp only [normSq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

def Sphere3 (u : Fin 4 → ℝ) : Prop := ∑ i, (u i)^2 = 1

def OnS3 (u : SeedPair) : Prop := Sphere3 (seedToR4 u)

theorem onS3_iff (u : SeedPair) : OnS3 u ↔ normSq u = 1 := by
  unfold OnS3 Sphere3
  rw [seedToR4_normSq]

/-- Obie strony identyfikacji S³ z jednostkowym Ziarnem. -/
def seedSphereEquiv : {u : SeedPair // normSq u = 1} ≃ {u // Sphere3 u} where
  toFun u := ⟨seedToR4 u, (onS3_iff u).mpr u.property⟩
  invFun u := ⟨r4ToSeed u, (onS3_iff _).mp (by
    unfold OnS3
    rw [seedToR4_r4ToSeed]
    exact u.property)⟩
  left_inv u := Subtype.ext (r4ToSeed_seedToR4 u)
  right_inv u := Subtype.ext (seedToR4_r4ToSeed u)

def southPole : Fin 4 → ℝ := ![0, 0, 0, -1]

theorem southPole_onS3 : Sphere3 southPole := by
  norm_num [Sphere3, Fin.sum_univ_four, southPole]

/-- Na sferze warunek na ostatnią współrzędną usuwa dokładnie jeden punkt. -/
theorem southPole_iff {u : Fin 4 → ℝ} (hu : Sphere3 u) : u = southPole ↔ u 3 = -1 := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  rw [Sphere3, Fin.sum_univ_four, h] at hu
  have a : u 0 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  have b : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
  have c : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact h

theorem seed_off_pole_iff {u : SeedPair} (hu : OnS3 u) :
    seedToR4 u ≠ southPole ↔ u.2.im ≠ -1 :=
  not_congr (southPole_iff hu)

/-- Kwadrat normy euklidesowej w przestrzeni pędów. -/
def momentumSq (p : ℝ × ℝ × ℝ) : ℝ := p.1^2 + p.2.1^2 + p.2.2^2

def fockDenom (p : ℝ × ℝ × ℝ) (p₀ : ℝ) : ℝ := p₀^2 + momentumSq p

theorem fockDenom_pos (p : ℝ × ℝ × ℝ) {p₀ : ℝ} (hp : 0 < p₀) :
    0 < fockDenom p p₀ := by
  unfold fockDenom momentumSq
  positivity

/-- Rzut odwrotny do projekcji stereograficznej z bieguna południowego. -/
def fockForward (p : ℝ × ℝ × ℝ) (p₀ : ℝ) : Fin 4 → ℝ :=
  let d := fockDenom p p₀
  ![2*p₀*p.1/d, 2*p₀*p.2.1/d, 2*p₀*p.2.2/d, (p₀^2 - momentumSq p)/d]

/-- Wzór na sferze poza u₄ = −1. W Lean dzielenie przez zero jest totalne,
dlatego właściwa dziedzina odwrotności jest częścią typu równoważności. -/
def fockInverse (u : Fin 4 → ℝ) (p₀ : ℝ) : ℝ × ℝ × ℝ :=
  (p₀*u 0/(1 + u 3), p₀*u 1/(1 + u 3), p₀*u 2/(1 + u 3))

theorem fockForward_onS3 (p : ℝ × ℝ × ℝ) {p₀ : ℝ} (hp : 0 < p₀) :
    Sphere3 (fockForward p p₀) := by
  have hd := fockDenom_pos p hp
  rw [Sphere3, Fin.sum_univ_four]
  change (2*p₀*p.1/fockDenom p p₀)^2 + (2*p₀*p.2.1/fockDenom p p₀)^2 +
    (2*p₀*p.2.2/fockDenom p p₀)^2 + ((p₀^2 - momentumSq p)/fockDenom p p₀)^2 = 1
  field_simp
  unfold fockDenom momentumSq
  ring

theorem fock_conformal_factor (p : ℝ × ℝ × ℝ) {p₀ : ℝ} (hp : 0 < p₀) :
    1 + fockForward p p₀ 3 = 2*p₀^2 / (p₀^2 + momentumSq p) := by
  have hd := fockDenom_pos p hp
  change 1 + (p₀^2 - momentumSq p)/fockDenom p p₀ = 2*p₀^2/fockDenom p p₀
  field_simp
  unfold fockDenom
  ring

theorem fock_fourth_gt_neg_one (p : ℝ × ℝ × ℝ) {p₀ : ℝ} (hp : 0 < p₀) :
    -1 < fockForward p p₀ 3 := by
  have h : 0 < 1 + fockForward p p₀ 3 := by
    rw [fock_conformal_factor p hp]
    exact div_pos (by positivity) (fockDenom_pos p hp)
  linarith

theorem fock_omits_southPole {p₀ : ℝ} (hp : 0 < p₀) :
    southPole ∉ Set.range (fun p => fockForward p p₀) := by
  rintro ⟨p, e⟩
  exact (fock_fourth_gt_neg_one p hp).ne' ((southPole_iff (fockForward_onS3 p hp)).mp e)

theorem fockInverse_fockForward (p : ℝ × ℝ × ℝ) {p₀ : ℝ} (hp : 0 < p₀) :
    fockInverse (fockForward p p₀) p₀ = p := by
  have hd := fockDenom_pos p hp
  unfold fockInverse
  rw [fock_conformal_factor p hp]
  change (p₀*(2*p₀*p.1/fockDenom p p₀)/(2*p₀^2/fockDenom p p₀),
    p₀*(2*p₀*p.2.1/fockDenom p p₀)/(2*p₀^2/fockDenom p p₀),
    p₀*(2*p₀*p.2.2/fockDenom p p₀)/(2*p₀^2/fockDenom p p₀)) = p
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp

theorem fockInverse_denom {u : Fin 4 → ℝ} (hu : Sphere3 u) (hoff : u 3 ≠ -1)
    (p₀ : ℝ) : fockDenom (fockInverse u p₀) p₀ = 2*p₀^2/(1 + u 3) := by
  have hn : 1 + u 3 ≠ 0 := by intro h; apply hoff; linarith
  rw [Sphere3, Fin.sum_univ_four] at hu
  unfold fockDenom momentumSq fockInverse
  dsimp only
  field_simp
  linear_combination p₀^2 * hu

theorem fockForward_fockInverse {u : Fin 4 → ℝ} (hu : Sphere3 u) (hoff : u 3 ≠ -1)
    {p₀ : ℝ} (hp : 0 < p₀) : fockForward (fockInverse u p₀) p₀ = u := by
  have hn : 1 + u 3 ≠ 0 := by intro h; apply hoff; linarith
  have hd := fockInverse_denom hu hoff p₀
  funext i
  fin_cases i
  · change 2*p₀*(p₀*u 0/(1 + u 3))/fockDenom (fockInverse u p₀) p₀ = u 0
    rw [hd]
    field_simp
  · change 2*p₀*(p₀*u 1/(1 + u 3))/fockDenom (fockInverse u p₀) p₀ = u 1
    rw [hd]
    field_simp
  · change 2*p₀*(p₀*u 2/(1 + u 3))/fockDenom (fockInverse u p₀) p₀ = u 2
    rw [hd]
    field_simp
  · change fockForward (fockInverse u p₀) p₀ 3 = u 3
    apply add_left_cancel (a := (1 : ℝ))
    rw [fock_conformal_factor _ hp]
    change 2*p₀^2/fockDenom (fockInverse u p₀) p₀ = 1 + u 3
    rw [hd]
    field_simp

/-- Dokładny obraz. W szczególności nie wystarcza usunąć punktu tylko z opisu
wzoru odwrotnego, pozostawiając jako przeciwdziedzinę bijekcji całą sferę. -/
theorem fock_range {p₀ : ℝ} (hp : 0 < p₀) :
    Set.range (fun p => fockForward p p₀) = {u | Sphere3 u ∧ u ≠ southPole} := by
  ext u
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fockForward_onS3 p hp, fun h => fock_omits_southPole hp ⟨p,h⟩⟩
  · rintro ⟨hu, hn⟩
    exact ⟨fockInverse u p₀, fockForward_fockInverse hu (mt (southPole_iff hu).mpr hn) hp⟩

/-- Jawna bijekcja z dziedziną odwrotności zapisaną w typie. -/
def fockEquiv (p₀ : ℝ) (hp : 0 < p₀) :
    (ℝ × ℝ × ℝ) ≃ {u // Sphere3 u ∧ u 3 ≠ -1} where
  toFun p := ⟨fockForward p p₀, fockForward_onS3 p hp, (fock_fourth_gt_neg_one p hp).ne'⟩
  invFun u := fockInverse u p₀
  left_inv p := fockInverse_fockForward p hp
  right_inv u := Subtype.ext (fockForward_fockInverse u.property.1 u.property.2 hp)

/-- K31. Dokładnie jedno rozwiązanie dla każdego dopuszczalnego celu. -/
theorem fock_unique_preimage {u : Fin 4 → ℝ} {p₀ : ℝ} (hp : 0 < p₀) :
    (∃! p, fockForward p p₀ = u) ↔ Sphere3 u ∧ u ≠ southPole := by
  change _ ↔ u ∈ {v | Sphere3 v ∧ v ≠ southPole}
  rw [← fock_range hp]
  constructor
  · rintro ⟨p, h, _⟩
    exact ⟨p, h⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, rfl, fun q h => (fockEquiv p₀ hp).injective (Subtype.ext h)⟩

/-- Wersja wprost dla amplitud SEED. Biegun odpowiada parze (0,−i). -/
def fockSeedEquiv (p₀ : ℝ) (hp : 0 < p₀) :
    (ℝ × ℝ × ℝ) ≃ {u : SeedPair // normSq u = 1 ∧ u.2.im ≠ -1} where
  toFun p := ⟨r4ToSeed (fockForward p p₀), (onS3_iff _).mp (by
    unfold OnS3
    rw [seedToR4_r4ToSeed]
    exact fockForward_onS3 p hp), (fock_fourth_gt_neg_one p hp).ne'⟩
  invFun u := fockInverse (seedToR4 u) p₀
  left_inv p := by
    change fockInverse (seedToR4 (r4ToSeed (fockForward p p₀))) p₀ = p
    rw [seedToR4_r4ToSeed, fockInverse_fockForward _ hp]
  right_inv u := by
    apply Subtype.ext
    change r4ToSeed (fockForward (fockInverse (seedToR4 u) p₀) p₀) = u.val
    rw [fockForward_fockInverse ((onS3_iff u).mpr u.property.1) u.property.2 hp,
      r4ToSeed_seedToR4]

theorem southPole_seed : seedToR4 (0, -Complex.I) = southPole := by
  funext i
  fin_cases i <;> norm_num [seedToR4, southPole]

/-- Przy p₀ = 0 różne pędy niezerowe trafiają w wyłączony punkt. -/
theorem fock_zero_scale :
    fockForward (1,0,0) 0 = southPole ∧ fockForward (0,1,0) 0 = southPole := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [fockForward, fockDenom, momentumSq, southPole]

/-- Druga oś odczytu jest Im C. Dodatnia skala zachowuje oba znaki. -/
theorem fock_orientation (u : SeedPair) {p₀ : ℝ} (hp : 0 < p₀) :
    (0 < fockForward (direction u) p₀ 1 ↔ 0 < (blochC u).im) ∧
    (fockForward (direction u) p₀ 1 < 0 ↔ (blochC u).im < 0) := by
  have hd := fockDenom_pos (direction u) hp
  have hc : 0 < 2*p₀ := by positivity
  change (0 < 2*p₀*(blochC u).im/fockDenom (direction u) p₀ ↔ _) ∧
    (2*p₀*(blochC u).im/fockDenom (direction u) p₀ < 0 ↔ _)
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd, zero_mul,
    mul_pos_iff_of_pos_left hc]
  refine ⟨Iff.rfl, ?_⟩
  calc
    _ ↔ 2*p₀*(blochC u).im < 2*p₀*0 := by rw [mul_zero]
    _ ↔ _ := mul_lt_mul_iff_right₀ hc

/-- Poza przekrojem Y = 0. Dla pary (1,i) mamy Y = +2 oraz u₂ = +1 przy p₀ = 2.
Argumentem rzutu jest kierunek w ℝ³, a nie rzeczywiste rozwinięcie amplitud. -/
theorem fock_positive_axis :
    (direction (1,Complex.I)).2.1 = 2 ∧
    fockForward (direction (1,Complex.I)) 2 = ![0,1,0,0] := by
  have hy := coordinate_conventions.2.2
  have hd : direction (1,Complex.I) = (0,2,0) := by
    refine Prod.ext ?_ (Prod.ext hy ?_) <;>
      norm_num [direction, blochX, blochC, Complex.star_def, Complex.mul_re]
  refine ⟨hy, ?_⟩
  rw [hd]
  funext i
  fin_cases i <;> norm_num [fockForward, fockDenom, momentumSq]

/-- Kwadrat cięciwy w otaczającej ℝ⁴. Odczyt w ℝ³ po projekcji Hopfa ma
odrębną cięciwę i nie zachowuje pełnej informacji o fazie. -/
def chordSq4 (u v : Fin 4 → ℝ) : ℝ := ∑ i, (u i - v i)^2

theorem chordSq4_onS3 {u v : Fin 4 → ℝ} (hu : Sphere3 u) (hv : Sphere3 v) :
    chordSq4 u v = 2 - 2*∑ i, u i * v i := by
  rw [Sphere3, Fin.sum_univ_four] at hu hv
  rw [chordSq4, Fin.sum_univ_four, Fin.sum_univ_four]
  linear_combination hu + hv

/-- Czynnik geometryczny dla dwóch pędów, również przy p = q. Dowód nie
zakłada postaci funkcji falowej ani równania wartości własnych. -/
theorem fock_chord_sq (p q : ℝ × ℝ × ℝ) {p₀ : ℝ} (hp : 0 < p₀) :
    chordSq4 (fockForward p p₀) (fockForward q p₀) =
      4*p₀^2*momentumSq (p - q) / ((p₀^2 + momentumSq p)*(p₀^2 + momentumSq q)) := by
  have hd := fockDenom_pos p hp
  have he := fockDenom_pos q hp
  rw [chordSq4_onS3 (fockForward_onS3 p hp) (fockForward_onS3 q hp), Fin.sum_univ_four]
  change 2 - 2*(2*p₀*p.1/fockDenom p p₀ * (2*p₀*q.1/fockDenom q p₀) +
    2*p₀*p.2.1/fockDenom p p₀ * (2*p₀*q.2.1/fockDenom q p₀) +
    2*p₀*p.2.2/fockDenom p p₀ * (2*p₀*q.2.2/fockDenom q p₀) +
    (p₀^2 - momentumSq p)/fockDenom p p₀ * ((p₀^2 - momentumSq q)/fockDenom q p₀)) =
    4*p₀^2*momentumSq (p - q)/(fockDenom p p₀ * fockDenom q p₀)
  field_simp
  simp only [fockDenom, momentumSq, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Sformułowanie całego warunku zasięgu w języku Ziarna. -/
theorem fock_seed_iff (u : SeedPair) {p₀ : ℝ} (hp : 0 < p₀) :
    (∃! p, fockForward p p₀ = seedToR4 u) ↔ normSq u = 1 ∧ u.2.im ≠ -1 := by
  rw [fock_unique_preimage hp]
  exact ⟨fun ⟨hu, hn⟩ => ⟨(onS3_iff u).mp hu, (seed_off_pole_iff hu).mp hn⟩,
    fun ⟨hu, hn⟩ => ⟨(onS3_iff u).mpr hu, (seed_off_pole_iff ((onS3_iff u).mpr hu)).mpr hn⟩⟩

/-- Cięciwa w ℝ⁴ mierzy pełną różnicę amplitud. -/
theorem chordSq4_seed (u v : SeedPair) :
    chordSq4 (seedToR4 u) (seedToR4 v) = normSq (u - v) := by
  rw [← seedToR4_normSq, chordSq4]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> rfl

/-- Dwupunktowa postać prawa skali. Czynniki przy obu końcach cięciwy mają
wspólną skalę p₀ i każdy z nich jest dodatni. -/
theorem fock_chord_factors (p q : ℝ × ℝ × ℝ) {p₀ : ℝ} (hp : 0 < p₀) :
    chordSq4 (fockForward p p₀) (fockForward q p₀) =
      ((1 + fockForward p p₀ 3)/p₀) * ((1 + fockForward q p₀ 3)/p₀) * momentumSq (p - q) := by
  rw [fock_chord_sq p q hp, fock_conformal_factor p hp, fock_conformal_factor q hp]
  have hd : 0 < p₀^2 + momentumSq p := fockDenom_pos p hp
  have he : 0 < p₀^2 + momentumSq q := fockDenom_pos q hp
  field_simp
  ring

end SeedCore.L5_FockSphereAndMadelungBounds

/-! ## B. Porządek Madelunga dla dowolnej liczby powłok

Wynik próby Madelung28 w samodzielnej postaci. Używamy dokładnej funkcji
−1/k² + εn/k⁴ dla k = n + ℓ. Parametr ε jest dany z zewnątrz. Dowód
ostrości polega na porównaniu konkretnych par indeksów, bez dopasowania
do danych spektroskopowych. Etykieta fizyczna dotyczy tylko warunku ℓ < n.
-/

namespace SeedCore.L5_FockSphereAndMadelungBounds.Madelung

/-- Para (n, ℓ). Obie współrzędne są naturalne. -/
abbrev Subshell := ℕ × ℕ

def Valid (physical : Bool) (a : Subshell) : Prop :=
  1 ≤ a.1 ∧ (physical = true → a.2 < a.1)

/-- Porządek leksykograficzny klucza (n + ℓ, n). -/
def keyLE (a b : Subshell) : Prop :=
  a.1 + a.2 < b.1 + b.2 ∨ (a.1 + a.2 = b.1 + b.2 ∧ a.1 ≤ b.1)

def keyLT (a b : Subshell) : Prop :=
  a.1 + a.2 < b.1 + b.2 ∨ (a.1 + a.2 = b.1 + b.2 ∧ a.1 < b.1)

/-- Waga arytmetyczna. Ograniczenia dziedziny są zawarte w Valid. -/
def weight (ε : ℝ) (a : Subshell) : ℝ :=
  let k : ℝ := ((a.1 + a.2 : ℕ) : ℝ)
  (-1/k^2 + ε * (a.1 : ℝ) / k^4)

def cutoff (physical : Bool) : ℝ := if physical then 6/7 else 4/5

def Agreement (physical : Bool) (ε : ℝ) : Prop :=
  ∀ a b : Subshell, Valid physical a → Valid physical b →
    (weight ε a ≤ weight ε b ↔ keyLE a b)

def StrictAgreement (physical : Bool) (ε : ℝ) : Prop :=
  ∀ a b : Subshell, Valid physical a → Valid physical b →
    (weight ε a < weight ε b ↔ keyLT a b)

/-- Składowe klucza (n + ℓ, n) rozróżniają wszystkie pary naturalne. -/
theorem keyLE_antisymm {a b : Subshell} (ab : keyLE a b) (ba : keyLE b a) : a = b := by
  unfold keyLE at ab ba
  exact Prod.ext (by omega) (by omega)

theorem keyLT_iff_not_keyLE (a b : Subshell) : keyLT a b ↔ ¬ keyLE b a := by
  unfold keyLT keyLE
  omega

theorem strict_iff (physical : Bool) (ε : ℝ) :
    StrictAgreement physical ε ↔ Agreement physical ε := by
  constructor
  · intro h a b ha hb
    rw [← not_lt, h b a hb ha, keyLT_iff_not_keyLE, not_not]
  · intro h a b ha hb
    rw [← not_le, h b a hb ha, keyLT_iff_not_keyLE]

/-- Oszacowanie jednostajne od drugiej powłoki. Pierwszą badamy osobno. -/
theorem correction_bound {k ε : ℝ} (hk : 2 ≤ k) (hε : ε < 1) :
    -1/k^2 + ε / k^3 < -1/(k+1)^2 := by
  have hp : 0 < k := by linarith
  have hr : ε * (k+1)^2 < 1 * (k+1)^2 :=
    mul_lt_mul_of_pos_right hε (by positivity)
  have hz : 0 ≤ (k-2)*(k+1) := mul_nonneg (by linarith) (by linarith)
  have gap : ε * (k+1)^2 < k*(2*k+1) := by linarith only [hr,hz]
  field_simp
  linarith only [gap]

/-- Różne wartości k dają ściśle rozdzielone wagi w całym dozwolonym zakresie. -/
theorem shell_separation {physical : Bool} {ε : ℝ} (he : 0 < ε) (hε : ε < cutoff physical)
    {a b : Subshell} (ha : Valid physical a) (hb : Valid physical b) (hab : a.1+a.2 < b.1+b.2) :
    weight ε a < weight ε b := by
  have h1 := ha.1
  have h2 := hb.1
  have hc : ε < 6/7 := by cases physical <;> norm_num [cutoff] at hε <;> linarith
  by_cases hk2 : a.1+a.2 < 2
  · have ea : a = (1,0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
    subst a
    change 1 + 0 < b.1 + b.2 at hab
    by_cases h3 : 3 ≤ b.1+b.2
    · have hp : (3:ℝ) ≤ ((b.1+b.2:ℕ):ℝ) := by exact_mod_cast h3
      have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3^2)
        (pow_le_pow_left₀ (by norm_num) hp 2)
      have hd : (0:ℝ) ≤ ε * (b.1:ℝ) / ((b.1+b.2 : ℕ):ℝ)^4 := by positivity
      simp only [weight, add_zero, Nat.cast_one, one_pow, mul_one, div_one]
      rw [neg_div]
      linarith
    · have hcases : b = (1,1) ∨ b = (2,0) := by
        by_cases h : b.1 = 1
        · exact Or.inl (Prod.ext h (by dsimp; omega))
        · exact Or.inr (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rcases hcases with rfl | rfl
      · cases physical
        · norm_num [cutoff] at hε
          norm_num [weight]
          linarith
        · exact False.elim (by simpa using hb.2 rfl)
      · norm_num [weight]
        linarith
  let k : ℝ := ((a.1+a.2 : ℕ) : ℝ)
  let t : ℝ := ((b.1+b.2 : ℕ) : ℝ)
  have hk : 2 ≤ k := by unfold k; exact_mod_cast (show 2 ≤ a.1+a.2 by omega)
  have ht : k + 1 ≤ t := by unfold k t; exact_mod_cast hab
  have hnk : (a.1 : ℝ) ≤ k := by unfold k; exact_mod_cast Nat.le_add_right a.1 a.2
  have kp : 0 < k := by linarith
  have tp : 0 < t := by linarith
  have corr : ε * (a.1 : ℝ) / k^4 ≤ ε / k^3 := by
    calc
      _ ≤ ε * k / k^4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnk he.le) (by positivity)
      _ = _ := by field_simp
  have denom : 1/t^2 ≤ 1/(k+1)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ht 2)
  change -1/k^2 + ε * (a.1 : ℝ) / k^4 < -1/t^2 + ε * (b.1 : ℝ) / t^4
  have nel : 0 ≤ ε * (b.1 : ℝ) / t^4 := by positivity
  calc
    _ ≤ -1/k^2 + ε / k^3 := add_le_add le_rfl corr
    _ < -1/(k+1)^2 := correction_bound hk (by linarith)
    _ ≤ -1/t^2 := by rw [neg_div, neg_div]; exact neg_le_neg denom
    _ ≤ _ := le_add_of_nonneg_right nel

/-- Wewnątrz powłoki dodatnia poprawka rozstrzyga porządek według n. -/
theorem weight_le_iff {physical : Bool} {ε : ℝ} (he : 0 < ε) (hε : ε < cutoff physical)
    (a b : Subshell) (ha : Valid physical a) (hb : Valid physical b) :
    weight ε a ≤ weight ε b ↔ keyLE a b := by
  have h2 := hb.1
  unfold keyLE
  rcases lt_trichotomy (a.1+a.2) (b.1+b.2) with h | h | h
  · exact ⟨fun _ => Or.inl h, fun _ => (shell_separation he hε ha hb h).le⟩
  · have hp : (0 : ℝ) < ((b.1+b.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [weight, h, lt_self_iff_false, false_or, true_and,
      add_le_add_iff_left, div_le_div_iff_of_pos_right (pow_pos hp 4),
      mul_le_mul_iff_right₀ he, Nat.cast_le]
  · have hn := not_le.mpr (shell_separation he hε hb ha h)
    exact ⟨fun hle => False.elim (hn hle), fun hle => by omega⟩

/-- Warunek konieczny i wystarczający. Kolejno badamy remis w jednej powłoce
oraz sąsiedztwo pierwszej powłoki w obu dziedzinach. -/
theorem sharp (physical : Bool) (ε : ℝ) :
    Agreement physical ε ↔ 0 < ε ∧ ε < cutoff physical := by
  constructor
  · intro h
    constructor
    · have hh := h (3,0) (2,1) (by simp [Valid]) (by simp [Valid])
      norm_num [keyLE, weight] at hh
      linarith
    · cases physical
      · have hh := h (1,1) (1,0) (by simp [Valid]) (by simp [Valid])
        norm_num [keyLE, weight] at hh
        norm_num [cutoff]
        linarith
      · have hh := h (2,0) (1,0) (by simp [Valid]) (by simp [Valid])
        norm_num [keyLE, weight] at hh
        norm_num [cutoff]
        linarith
  · exact fun ⟨he,hε⟩ => weight_le_iff he hε

theorem full (ε : ℝ) : Agreement false ε ↔ 0 < ε ∧ ε < 4/5 := sharp false ε
theorem physical_indices (ε : ℝ) : Agreement true ε ↔ 0 < ε ∧ ε < 6/7 := sharp true ε
/-- Równoważność ostrych porządków obejmuje oba kierunki i dowolną liczbę par. -/
theorem strict_sharp (physical : Bool) (ε : ℝ) :
    StrictAgreement physical ε ↔ 0 < ε ∧ ε < cutoff physical :=
  (strict_iff physical ε).trans (sharp physical ε)

theorem weight_lt_iff {physical : Bool} {ε : ℝ} (he : 0 < ε) (hε : ε < cutoff physical)
    (a b : Subshell) (ha : Valid physical a) (hb : Valid physical b) :
    weight ε a < weight ε b ↔ keyLT a b :=
  (strict_sharp physical ε).mpr ⟨he,hε⟩ a b ha hb

/-- W dozwolonym przedziale nie ma remisów między różnymi parami indeksów. -/
theorem weight_eq_iff {physical : Bool} {ε : ℝ} (he : 0 < ε) (hε : ε < cutoff physical)
    (a b : Subshell) (ha : Valid physical a) (hb : Valid physical b) :
    weight ε a = weight ε b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have ab := (weight_le_iff he hε a b ha hb).mp h.le
  have ba := (weight_le_iff he hε b a hb ha).mp h.ge
  exact keyLE_antisymm ab ba

/-- Wspólny bezpieczny zakres obejmuje sam punkt ε = 3/4. -/
theorem three_quarters (physical : Bool) {ε : ℝ} (he : 0 < ε) (hε : ε ≤ 3/4) :
    StrictAgreement physical ε := by
  apply (strict_sharp physical ε).mpr
  exact ⟨he, hε.trans_lt (by cases physical <;> norm_num [cutoff])⟩

/-- N ogranicza wyłącznie parametr. Nie ma wymogu n + ℓ ≤ N. -/
theorem inverse_cube (physical : Bool) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (he : 0 < ε) (hε : ε ≤ 1/(2*(N:ℝ)^3)) : StrictAgreement physical ε := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : (1:ℝ) ≤ (N:ℝ)^3 := one_le_pow₀ hn
  apply three_quarters physical he
  exact hε.trans ((one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2*(N:ℝ)^3 by linarith)).trans (by norm_num))

/-- Dolny koniec. Te same k = 3 i różne n dają remis w obu dziedzinach. -/
theorem zero_tie (physical : Bool) :
    Valid physical (2,1) ∧ Valid physical (3,0) ∧ keyLT (2,1) (3,0) ∧
    weight 0 (2,1) = weight 0 (3,0) ∧ ¬ StrictAgreement physical 0 := by
  rw [strict_sharp]
  norm_num [Valid, keyLT, weight]

/-- Górny koniec pełnej dziedziny. Para (1,1) odpada po narzuceniu ℓ < n. -/
theorem four_fifths_tie :
    Valid false (1,0) ∧ Valid false (1,1) ∧ ¬ Valid true (1,1) ∧
    keyLT (1,0) (1,1) ∧ weight (4/5) (1,0) = weight (4/5) (1,1) ∧
    ¬ StrictAgreement false (4/5) ∧ StrictAgreement true (4/5) := by
  rw [strict_sharp, strict_sharp]
  norm_num [Valid, keyLT, weight, cutoff]

/-- Górny koniec po ograniczeniu ℓ < n. Oba indeksy są dopuszczalne. -/
theorem six_sevenths_tie :
    Valid true (1,0) ∧ Valid true (2,0) ∧ keyLT (1,0) (2,0) ∧
    weight (6/7) (1,0) = weight (6/7) (2,0) ∧ ¬ StrictAgreement true (6/7) := by
  rw [strict_sharp]
  norm_num [Valid, keyLT, weight, cutoff]

/-- Po przekroczeniu progów te same pary odwracają nierówność. -/
theorem reversed_outside (ε : ℝ) :
    (ε < 0 → weight ε (3,0) < weight ε (2,1)) ∧
    (4/5 < ε → weight ε (1,1) < weight ε (1,0)) ∧
    (6/7 < ε → weight ε (2,0) < weight ε (1,0)) := by
  norm_num [weight]
  exact ⟨fun h => by linarith, fun h => by linarith, fun h => by linarith⟩

/-- Obie dziedziny rozróżnia cały półotwarty przedział, a nie tylko punkt 4/5. -/
theorem physical_only (ε : ℝ) :
    (StrictAgreement true ε ∧ ¬ StrictAgreement false ε) ↔ 4/5 ≤ ε ∧ ε < 6/7 := by
  rw [strict_sharp, strict_sharp]
  norm_num [cutoff]
  constructor
  · rintro ⟨⟨he,ht⟩,h⟩
    exact ⟨h he,ht⟩
  · rintro ⟨hg,ht⟩
    exact ⟨⟨by linarith,ht⟩, fun _ => hg⟩

end SeedCore.L5_FockSphereAndMadelungBounds.Madelung

/-! ## Zależności aksjomatyczne wszystkich jawnych deklaracji obu sekcji -/

namespace SeedCore.L5_FockSphereAndMadelungBounds

#print axioms seedToR4
#print axioms r4ToSeed
#print axioms r4ToSeed_seedToR4
#print axioms seedToR4_r4ToSeed
#print axioms seedToR4_normSq
#print axioms Sphere3
#print axioms OnS3
#print axioms onS3_iff
#print axioms seedSphereEquiv
#print axioms southPole
#print axioms southPole_onS3
#print axioms southPole_iff
#print axioms seed_off_pole_iff
#print axioms momentumSq
#print axioms fockDenom
#print axioms fockDenom_pos
#print axioms fockForward
#print axioms fockInverse
#print axioms fockForward_onS3
#print axioms fock_conformal_factor
#print axioms fock_fourth_gt_neg_one
#print axioms fock_omits_southPole
#print axioms fockInverse_fockForward
#print axioms fockInverse_denom
#print axioms fockForward_fockInverse
#print axioms fock_range
#print axioms fockEquiv
#print axioms fock_unique_preimage
#print axioms fockSeedEquiv
#print axioms southPole_seed
#print axioms fock_zero_scale
#print axioms fock_orientation
#print axioms fock_positive_axis
#print axioms chordSq4
#print axioms chordSq4_onS3
#print axioms fock_chord_sq
#print axioms fock_seed_iff
#print axioms chordSq4_seed
#print axioms fock_chord_factors

end SeedCore.L5_FockSphereAndMadelungBounds

namespace SeedCore.L5_FockSphereAndMadelungBounds.Madelung

#print axioms Subshell
#print axioms Valid
#print axioms keyLE
#print axioms keyLT
#print axioms weight
#print axioms cutoff
#print axioms Agreement
#print axioms StrictAgreement
#print axioms keyLE_antisymm
#print axioms keyLT_iff_not_keyLE
#print axioms strict_iff
#print axioms correction_bound
#print axioms shell_separation
#print axioms weight_le_iff
#print axioms sharp
#print axioms full
#print axioms physical_indices
#print axioms strict_sharp
#print axioms weight_lt_iff
#print axioms weight_eq_iff
#print axioms three_quarters
#print axioms inverse_cube
#print axioms zero_tie
#print axioms four_fifths_tie
#print axioms six_sevenths_tie
#print axioms reversed_outside
#print axioms physical_only

end SeedCore.L5_FockSphereAndMadelungBounds.Madelung
