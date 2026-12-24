import SeedCore.L0_RayActionAndPhaseSymmetry
import SeedCore.L3_LinkTransport
import SeedCore.L3_LatticeHodge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fala 31A · Izolowane łącze, dwie sondy i energia różnic

R42 opisuje amplitudy na dwóch końcach jednego wiązania w ramce U = 1.
R44 bada informację dostępną przy zadanym prawie pomiaru.
R63 dotyczy skalarnego laplasjanu o zadanych wagach rzeczywistych.
Na torusie liczymy krotności przesunięć nawet dla osi długości 1 albo 2.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L3_BondTransferAndWeightedLaplacian

open SeedCore.L0_Seed
open SeedCore.L0_RayActionAndPhaseSymmetry (hermitian)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

/-! ## R42 · Równanie dwóch końców -/

/-- R42. Stałe sprzężenie κ. Obie współrzędne oznaczają tę samą składową na różnych
końcach. Macierz Q działa wierszami według `Q_eq_linearStep`. -/
def pairFlow (κ t : ℝ) (z : SeedPair) : SeedPair :=
  rot (-(κ * t)) • Q (κ * t) z

/-- R42. Wspólna faza izolowanego łącza wynosi exp(−iκt). -/
theorem pairFlow_exp (κ t : ℝ) (z : SeedPair) :
    pairFlow κ t z = Complex.exp (-Complex.I * (κ : ℂ) * t) • Q (κ * t) z := by
  rw [show -Complex.I * (κ : ℂ) * t = ((-(κ * t) : ℝ) : ℂ) * Complex.I by
        push_cast
        ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold pairFlow rot
  rw [mul_comm (Complex.I : ℂ)]

/-- R42. Warunek początkowy dla dowolnej pary końców. -/
theorem initial (κ : ℝ) (z : SeedPair) : pairFlow κ 0 z = z := by
  simp [pairFlow, Q_zero, rot]

/-- R42. Faza wspólna nie zmienia sumy kwadratów na obu końcach. -/
theorem pairFlow_normSq (κ t : ℝ) (z : SeedPair) : normSq (pairFlow κ t z) = normSq z := by
  have h := (SeedCore.L3_LinkTransport.pairLink_recovers_Q (κ * t) z z).2
  simpa only [pairFlow, normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul,
      mul_pow, rot_norm_sq_eq_one, one_mul] using h

/-- R42. Pochodna pierwszej amplitudy. Różnica ma znak od pierwszego końca do drugiego. -/
theorem edge_rate (κ t : ℝ) (z : SeedPair) :
    HasDerivAt (fun s => (pairFlow κ s z).1)
      (-Complex.I * (κ : ℂ) * ((pairFlow κ t z).1 - (pairFlow κ t z).2)) t := by
  have hc : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) ((-Real.sin (κ * t) : ℝ) : ℂ) (κ * t) :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (Real.hasDerivAt_cos _)
  have hs : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos (κ * t) : ℂ) (κ * t) :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (Real.hasDerivAt_sin _)
  have hi := hs.const_mul Complex.I
  have h := ((hc.sub hi).mul ((hc.mul_const z.1).add (hi.mul_const z.2))).scomp t
    ((hasDerivAt_id t).const_mul κ)
  simp only [pairFlow, rot, Q, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg]
  refine h.congr_deriv ?_
  simp only [Complex.real_smul, Complex.ofReal_neg, mul_one, Pi.add_apply, Pi.sub_apply]
  linear_combination
    (-(κ : ℂ) * (Real.sin (κ * t) : ℂ) *
      (2 * (Real.cos (κ * t) : ℂ) * z.1 +
        Complex.I * (Real.sin (κ * t) : ℂ) * (z.2 - z.1))) * Complex.I_sq

/-- R42. Drugi koniec spełnia równanie z odwróconą różnicą. -/
theorem edge_rate_second (κ t : ℝ) (z : SeedPair) :
    HasDerivAt (fun s => (pairFlow κ s z).2)
      (-Complex.I * (κ : ℂ) * ((pairFlow κ t z).2 - (pairFlow κ t z).1)) t := by
  have h := edge_rate κ t z.swap
  simpa only [pairFlow, Q, Prod.smul_fst, Prod.smul_snd, Prod.fst_swap, Prod.snd_swap,
    add_comm] using h

/-- R42. Suma norm różnicy dwóch rozwiązań będzie stała.
Dla dowolnego rozwiązania śledzimy ją bez dzielenia przez amplitudę. -/
theorem bond_power (κ : ℝ) (a b : ℝ → ℂ)
    (ha : ∀ t, HasDerivAt a (-Complex.I * (κ : ℂ) * (a t - b t)) t)
    (hb : ∀ t, HasDerivAt b (-Complex.I * (κ : ℂ) * (b t - a t)) t) (t : ℝ) :
    ‖a t‖^2 + ‖b t‖^2 = ‖a 0‖^2 + ‖b 0‖^2 := by
  let power (s : ℝ) := star (a s) * a s + star (b s) * b s
  have hd (s : ℝ) : HasDerivAt power 0 s := by
    have da (f : ℝ → ℂ) (v : ℂ) (h : HasDerivAt f v s) :
        HasDerivAt (fun r => star (f r)) (star v) s :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s h
    refine (((da _ _ (ha s)).mul (ha s)).add ((da _ _ (hb s)).mul (hb s))).congr_deriv ?_
    simp only [star_mul, star_sub, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  apply Complex.ofReal_injective
  simpa only [power, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow,
    Complex.ofReal_add] using h

/-- R42. Dwa równania i stan w chwili zero jednoznacznie wyznaczają ruch
na izolowanym wiązaniu, również przy zerowym sprzężeniu. -/
theorem pairFlow_unique (κ : ℝ) (z : SeedPair) (a b : ℝ → ℂ)
    (ha : ∀ t, HasDerivAt a (-Complex.I * (κ : ℂ) * (a t - b t)) t)
    (hb : ∀ t, HasDerivAt b (-Complex.I * (κ : ℂ) * (b t - a t)) t)
    (h0 : (a 0, b 0) = z) (t : ℝ) : (a t, b t) = pairFlow κ t z := by
  have diff := bond_power κ (fun s => a s - (pairFlow κ s z).1)
    (fun s => b s - (pairFlow κ s z).2)
    (fun s => ((ha s).sub (edge_rate κ s z)).congr_deriv (by ring))
    (fun s => ((hb s).sub (edge_rate_second κ s z)).congr_deriv (by ring)) t
  subst z
  rw [initial] at diff
  simp at diff
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖b t - (pairFlow κ t (a 0,b 0)).2‖])
  · apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a t - (pairFlow κ t (a 0,b 0)).1‖])

/-- R42. Przy κt = π/2 zachodzi dokładna zamiana końców, łącznie z fazą.
Złożenie wielu wiązań wymaga osobnego generatora. -/
theorem one_bond_transfer (κ t : ℝ) (h : κ * t = Real.pi / 2) (z : SeedPair) :
    pairFlow κ t z = z.swap := by
  change rot (-(κ * t)) • Q (κ * t) z = _
  rw [h]
  apply Prod.ext <;> simp [rot, Q, ← mul_assoc]

/-- R42. W szczególności amplituda (1,0) przechodzi w (0,1). -/
theorem transfer_unit :
    (pairFlow 1 (Real.pi / 2) (1,0)).1 = 0 ∧ ‖(pairFlow 1 (Real.pi / 2) (1,0)).2‖ = 1 := by
  rw [one_bond_transfer _ _ (one_mul _)]
  simp

/-! ## R44 · Identyfikowalność przy ustalonym prawie sondy -/

/-- R44. U mnoży drugi argument w prądzie skierowanym z u do v.
Sonda mierzy przyrost prądu po pomnożeniu U przez r względem r = 1. -/
def signal (κ : ℝ) (U : ℂ) (u v : SeedPair) (r : ℂ) : ℝ :=
  κ * (seedLinkCurrent (r * U) u v - seedLinkCurrent U u v)

def score (p m : ℝ) : ℝ := (p^2 + m^2) / 2

/-- R44. Znak iloczynu Grama odpowiada sprzężeniu pierwszego argumentu.
Odwrócenie kierunku i jednoczesne sprzężenie łącznika oraz sondy zmienia znak. -/
theorem signal_reverse (κ : ℝ) (U : ℂ) (u v : SeedPair) (r : ℂ) :
    signal κ (star U) v u (star r) = -signal κ U u v r := by
  unfold signal
  rw [← star_mul', seedLinkCurrent_reverse, seedLinkCurrent_reverse]
  ring

theorem current_gram (U : ℂ) (u v : SeedPair) :
    seedLinkCurrent U u v = (U * hermitian u v).im := by
  unfold seedLinkCurrent hermitian
  congr 1
  ring

/-- R44. Dwie sondy ±i odtwarzają zespolony iloczyn κ U ⟨u,v⟩.
Pojedynczy zerowy pomiar prądu podstawowego nie daje takiej informacji. -/
theorem reconstruction (κ : ℝ) (U : ℂ) (u v : SeedPair) :
    let p := signal κ U u v Complex.I
    let m := signal κ U u v (-Complex.I)
    (⟨(p - m) / 2, -(p + m) / 2⟩ : ℂ) = (κ : ℂ) * U * hermitian u v := by
  dsimp only [signal]
  simp only [current_gram, mul_assoc]
  apply Complex.ext <;> simp [Complex.mul_im, Complex.mul_re] <;> ring

/-- R44. Suma kwadratów sygnałów podzielona przez dwa odzyskuje normę
kwadratową iloczynu. W tym wzorze U może mieć dowolną normę. -/
theorem overlap (κ : ℝ) (U : ℂ) (u v : SeedPair) :
    score (signal κ U u v Complex.I) (signal κ U u v (-Complex.I)) =
      κ^2 * ‖U‖^2 * ‖hermitian u v‖^2 := by
  have h := congrArg Complex.normSq (reconstruction κ U u v)
  rw [Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at h
  unfold score
  rw [← h]
  ring

/-- R44. Na łączu jednostkowym wspólna niewidoczność dla obu sond jest
równoważna zerowemu sprzężeniu albo ortogonalności stanów. -/
theorem invisible_iff (κ : ℝ) (U : ℂ) (u v : SeedPair) (hu : ‖U‖ = 1) :
    score (signal κ U u v Complex.I) (signal κ U u v (-Complex.I)) = 0 ↔
      κ = 0 ∨ hermitian u v = 0 := by
  rw [overlap, hu]
  simp [mul_eq_zero]

/-- R44. Przy znanych κ ≠ 0 i nieortogonalnych stanach można podzielić
przez znany czynnik i odzyskać łącznik z dwóch odczytów. -/
theorem recover_transporter (κ : ℝ) (U : ℂ) (u v : SeedPair)
    (hk : κ ≠ 0) (hg : hermitian u v ≠ 0) :
    let p := signal κ U u v Complex.I
    let m := signal κ U u v (-Complex.I)
    (⟨(p - m) / 2, -(p + m) / 2⟩ : ℂ) / ((κ : ℂ) * hermitian u v) = U := by
  dsimp only
  rw [reconstruction]
  exact (div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) hg)).mpr (by ring)

/-- R44. Zerowy prąd przy r = 1 i jednocześnie dodatni wynik sondy. -/
theorem zero_current_visible :
    seedLinkCurrent 1 (1,0) (1,0) = 0 ∧
      score (signal 1 1 (1,0) (1,0) Complex.I) (signal 1 1 (1,0) (1,0) (-Complex.I)) = 1 := by
  rw [overlap, current_gram]
  simp [hermitian]

/-- R44. Gdy sześć niezerowych sygnałów zespolonych jest identycznych,
iloraz mocy sumy i sumy mocy wynosi sześć. Wymaga to założenia o sygnałach. -/
theorem equal_six {ι : Type*} (s : Finset ι) (a : ι → ℂ) (v : ℂ) (hv : v ≠ 0)
    (hs : s.card = 6) (ha : ∀ i ∈ s, a i = v) :
    0 < ∑ i ∈ s, ‖a i‖^2 ∧ ‖∑ i ∈ s, a i‖^2 / (∑ i ∈ s, ‖a i‖^2) = 6 := by
  have sm : (∑ i ∈ s, a i) = (6 : ℂ) * v := by
    rw [Finset.sum_congr rfl ha, Finset.sum_const, nsmul_eq_mul, hs]
    norm_num
  have sq : (∑ i ∈ s, ‖a i‖^2) = 6 * ‖v‖^2 := by
    rw [Finset.sum_congr rfl (fun i hi => congrArg (fun z : ℂ => ‖z‖^2) (ha i hi)),
      Finset.sum_const, nsmul_eq_mul, hs]
    norm_num
  have pos : 0 < 6 * ‖v‖^2 := by positivity
  rw [sq, sm, norm_mul, div_eq_iff pos.ne']
  refine ⟨pos, ?_⟩
  norm_num
  ring

/-- R44. Momenty siedmiu dodatnich wag, wśród których jedna jest inna,
pokrywają się z momentami sześciu wag jednostkowych. -/
theorem seven_mimic_six :
    6 * (5/7:ℝ) + 12/7 = 6 ∧ 6 * (5/7:ℝ)^2 + (12/7:ℝ)^2 = 6 ∧ (5/7:ℝ) ≠ 12/7 := by
  norm_num

def moments {n : ℕ} (a : Fin n → ℝ) : ℝ × ℝ :=
  (∑ i, a i, ∑ i, (a i)^2)

def seven : Fin 7 → ℝ := Fin.cons (12/7 : ℝ) (fun _ : Fin 6 => 5/7)

/-- R44. Na dwóch różnych dodatnich rodzinach dowolna funkcja samych
momentów musi oddać taki sam wynik. -/
theorem moment_collision :
    (∀ i, 0 < seven i) ∧ moments seven = moments (fun _ : Fin 6 => (1 : ℝ)) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun _ => ?_) i <;> norm_num [seven]
  · obtain ⟨h, k, _⟩ := seven_mimic_six
    unfold moments
    apply Prod.ext
    · rw [show (∑ i, seven i) = 6 by
        rw [Fin.sum_univ_succ]
        simpa [seven, add_comm] using h]
      norm_num
    · rw [show (∑ i, (seven i)^2) = 6 by
        rw [Fin.sum_univ_succ]
        simpa [seven, add_comm] using k]
      norm_num

/-- R44. Nawet przy dodatnich wagach nie ma funkcji dwóch momentów
odtwarzającej stopień dla każdej sieci. -/
theorem no_degree_decoder :
    ¬ ∃ decode : ℝ × ℝ → ℕ, ∀ n : ℕ, 0 < n → ∀ a : Fin n → ℝ,
      (∀ i, 0 < a i) → decode (moments a) = n := by
  rintro ⟨d,h⟩
  have he := h 7 (by decide) seven moment_collision.1
  rw [moment_collision.2, h 6 (by decide) _ (fun _ => zero_lt_one)] at he
  exact (by decide : (6 : ℕ) ≠ 7) he

/-! ## R63 · Laplasjan na dowolnym skończonym zbiorze wierzchołków -/

section Graph
variable {V : Type*} [Fintype V]

/-- R63. Przyjmujemy znak dodatni laplasjanu. Wyraz diagonalny znika. -/
def LcW (c : V → V → ℝ) (x : V → ℝ) (u : V) : ℝ :=
  ∑ v, c u v * (x u - x v)

/-- R63. Symetryzacja sumy po obu orientacjach daje postać dwuliniową
różnic. Wagi mogą mieć dowolny znak. -/
theorem weighted_green (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (x y : V → ℝ) :
    2 * ∑ u, x u * LcW c y u = ∑ u, ∑ v, c u v * (x u - x v) * (y u - y v) := by
  let f (u v : V) := x u * (c u v * (y u - y v))
  have hx : (∑ u, x u * LcW c y u) = ∑ u, ∑ v, f u v := by
    simp only [LcW, Finset.mul_sum, f]
  have flip : (∑ u, ∑ v, f u v) = ∑ u, ∑ v, f v u := Finset.sum_comm
  calc
    _ = (∑ u, ∑ v, f u v) + (∑ u, ∑ v, f v u) := by rw [← flip, hx, two_mul]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold f
      rw [hs v u]
      ring

/-- R63. Dla wag symetrycznych operator jest samosprzężony względem sumy
iloczynów w wierzchołkach. -/
theorem weighted_reciprocity (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (x y : V → ℝ) :
    (∑ u, x u * LcW c y u) = ∑ u, y u * LcW c x u := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [weighted_green c hs, weighted_green c hs]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- R63. Pełna suma po uporządkowanych parach liczy obie orientacje wiązania.
Stąd współczynnik dwa po stronie formy kwadratowej. -/
theorem energia_LcW (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (x : V → ℝ) :
    2 * ∑ u, x u * LcW c x u = ∑ u, ∑ v, c u v * (x u - x v)^2 := by
  simpa only [sq, mul_assoc] using weighted_green c hs x x

/-- R63. Nieujemność wynika z oddzielnego założenia o znakach wag.
Dopuszczamy wagi zerowe i grafy niespójne. -/
theorem weighted_psd (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u)
    (hc : ∀ u v, 0 ≤ c u v) (x : V → ℝ) : 0 ≤ ∑ u, x u * LcW c x u := by
  have hp : 0 ≤ ∑ u, ∑ v, c u v * (x u - x v)^2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hc u v) (sq_nonneg _)
  rw [← energia_LcW c hs] at hp
  linarith

/-- R63. Symetria bez ograniczenia znaku nie zapewnia dodatniej półokreśloności. -/
theorem negative_edge :
    ∃ (c : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ), (∀ u v, c u v = c v u) ∧
      (∑ u, x u * LcW c x u) < 0 := by
  refine ⟨fun _ _ => -1, ![0, 1], fun _ _ => rfl, ?_⟩
  norm_num [LcW, Fin.sum_univ_two]

end Graph

section Periodic
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- R63. Każde przesunięcie dodatnie i ujemne wnosi własną jedynkę.
Jeżeli sąsiad z obu stron jest ten sam, zachowujemy krotność dwa. -/
def torusWeights (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (u v : Sites n) : ℝ :=
  ∑ a : Fin 3, ((if after a u = v then (1:ℝ) else 0) +
              (if before a u = v then (1:ℝ) else 0))

theorem torusWeights_symmetric (x y : Sites n) : torusWeights n x y = torusWeights n y x := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (u v : Sites n) : after a u = v ↔ before a v = u :=
    (translation (n := n) a).eq_symm_apply.symm.trans eq_comm
  simp only [h, add_comm]

theorem torusWeights_nonneg (x y : Sites n) : 0 ≤ torusWeights n x y := by
  unfold torusWeights
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> norm_num

/-- R63. Zgodność operatorów punkt po punkcie dla wszystkich dodatnich rozmiarów.
W L3 używamy `electro p = −gradient p` i `lap p = divergence (electro p)`. -/
theorem weighted_torus_lap (p : ScalarField n) : LcW (torusWeights n) p = lap p := by
  funext x
  unfold LcW torusWeights lap divergence
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have inv : after a (before a x) = x := (translation (n := n) a).apply_symm_apply x
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq,
    diff, electro, inv]
  ring

/-- R63. Suma po obu orientacjach jest dwukrotnością mocy łączy
liczonej w L3 tylko po kierunkach dodatnich. -/
theorem weighted_torus_power (p : ScalarField n) :
    (∑ x, ∑ y, torusWeights n x y * (p x - p y)^2) = 2 * linkPower (electro p) := by
  rw [← energia_LcW _ torusWeights_symmetric, weighted_torus_lap]
  unfold linkPower lap
  rw [integration_by_parts]

end Periodic

/-! ## Kontrola aksjomatów -/

#print axioms pairFlow
#print axioms pairFlow_exp
#print axioms initial
#print axioms pairFlow_normSq
#print axioms edge_rate
#print axioms edge_rate_second
#print axioms bond_power
#print axioms pairFlow_unique
#print axioms one_bond_transfer
#print axioms transfer_unit
#print axioms signal
#print axioms score
#print axioms signal_reverse
#print axioms current_gram
#print axioms reconstruction
#print axioms overlap
#print axioms invisible_iff
#print axioms recover_transporter
#print axioms zero_current_visible
#print axioms equal_six
#print axioms seven_mimic_six
#print axioms moments
#print axioms seven
#print axioms moment_collision
#print axioms no_degree_decoder
#print axioms LcW
#print axioms weighted_green
#print axioms weighted_reciprocity
#print axioms energia_LcW
#print axioms weighted_psd
#print axioms negative_edge
#print axioms torusWeights
#print axioms torusWeights_symmetric
#print axioms torusWeights_nonneg
#print axioms weighted_torus_lap
#print axioms weighted_torus_power

end SeedCore.L3_BondTransferAndWeightedLaplacian
