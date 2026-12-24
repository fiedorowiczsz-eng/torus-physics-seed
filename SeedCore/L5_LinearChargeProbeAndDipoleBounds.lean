import SeedCore.L5_DiracQuantizationAndColorCenter
import SeedCore.L5_CoulombAndGreen

/-!
# Fala 31B · L5 · Układ liniowy, błąd sondy i dipol

12.a, 20.c i 22.a opisują odpowiednio układ z zadanym składem,
rekonstrukcję na cyklu oraz energię pola na periodycznej kracie.
Nie wyprowadzają dynamicznie składu K12, stałej α w K20 ani uwięzienia K22.
-/

set_option autoImplicit false

/-!
## 12.a i 20.c — układ addytywny i sonda na pełnym cyklu

W 12.a skład i sumy są danymi. Porównanie z hiperładunkiem dotyczy
konkretnej parametryzacji trzech kolorów. Nie wyprowadza dynamicznego wyboru
kwarków, jednostki ładunku ani trwałości konfiguracji w K12.

W 20.c permutacja może mieć kilka orbit. Tożsamość jest lokalna, natomiast
identyfikacja i kontrola błędu korzystają z całych skończonych cykli. Badamy
odczyty dyskretne. Nie zakładamy kalibracji surowego prądu, nie wnioskujemy
o radialności, wykładniku siły ani wartości stałej α w K20.
-/

noncomputable section

namespace SeedCore.L5_LinearChargeProbeAndDipoleBounds

namespace Charge

open SeedCore.L5_DiracQuantizationAndColorCenter

/-- 12.a. Odwrócenie obu sum addytywnych dla dowolnych danych rzeczywistych. -/
theorem charges (u d p n : ℝ) :
    (2 * u + d = p ∧ u + 2 * d = n) ↔
      u = (2 * p - n) / 3 ∧ d = (2 * n - p) / 3 := by
  constructor <;> rintro ⟨hp, hn⟩ <;> constructor <;> linarith

/-- 12.a. Przy zadanym składzie uud, udd i sumach 1, 0 to dokładnie jedna para.
Jest to układ liniowy, bez twierdzenia o dynamicznym wyborze kwarków w K12. -/
theorem uud_udd (u d : ℝ) :
    (2 * u + d = 1 ∧ u + 2 * d = 0) ↔ u = 2 / 3 ∧ d = -1 / 3 := by
  rw [charges]
  norm_num

/-- 12.a. W przyjętym układzie wag y ± 1/2 obie sumy są równoważne
warunkom anomalii dla trzech kolorów z modułu o kwantowaniu Diraca. -/
theorem hypercharge_iff (y : ℝ) :
    (2 * (y + 1 / 2) + (y - 1 / 2) = 1 ∧ (y + 1 / 2) + 2 * (y - 1 / 2) = 0) ↔
      Ladunek.mixed 3 y = 0 ∧ Ladunek.cubic 3 y = 0 := by
  rw [uud_udd, Ladunek.anomaly 3 y (by norm_num)]
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith

/-- 12.a. Zgodność z sondami barwnymi wymaga wybranej drogi do centrum SU(3)
z `L5_DiracQuantizationAndColorCenter`. Samo rozwiązanie nie wybiera tej drogi. -/
theorem colour_probes (u d : ℝ) (hp : 2 * u + d = 1) (hn : u + 2 * d = 0) :
    Kolor.ColorProbe u ∧ Kolor.ColorProbe d ∧ Monopol.Probe (-1) := by
  obtain ⟨rfl, rfl⟩ := (uud_udd u d).mp ⟨hp, hn⟩
  have h := Kolor.multiplet (1 / 6) ((hypercharge_iff _).mp (by norm_num))
  norm_num at h ⊢
  exact h

end Charge

namespace ProbeCycle

variable {α : Type*} (s : Equiv.Perm α)

/-! ### 20.c. Odczyty i równanie sondy trójpunktowej -/

/-- 20.c. Odczyt energii o wagach (1, 4, 1)/6. -/
def U (f : α → ℝ) (i : α) : ℝ := (f (s.symm i) + 4 * f i + f (s i)) / 6

/-- 20.c. Zorientowana różnica sąsiadów z ustaloną normalizacją. -/
def D (f : α → ℝ) (i : α) : ℝ := (f (s.symm i) - f (s i)) / 3

def stencil (d : α → ℝ) (i : α) : ℝ := d (s.symm i) + 4 * d i + d (s i)

def rhs (u : α → ℝ) (i : α) : ℝ := 2 * (u (s.symm i) - u (s i))

/-- 20.c. Dokładna tożsamość, także bez skończoności. -/
theorem equation (f : α → ℝ) : stencil s (D s f) = rhs s (U s f) := by
  funext i
  simp only [stencil, D, rhs, U, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  ring

section FiniteCycle

variable [Finite α]

/-- 20.c. W maksimum modułu dwa wyrazy pozadiagonalne kosztują najwyżej 2|x|.
Kontrola wszystkich równań zapewnia współczynnik 1/2 dla reszty. -/
theorem residual_bound (x : α → ℝ) (ε : ℝ) (h : ∀ i, |stencil s x i| ≤ ε) (j : α) :
    |x j| ≤ ε / 2 := by
  let : Nonempty α := ⟨j⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => |x i|)
  have hh := abs_le.mp (h k)
  unfold stencil at hh
  have h₁ := abs_le.mp (hk (s.symm k))
  have h₂ := abs_le.mp (hk (s k))
  apply (hk j).trans
  rcases le_total 0 (x k) with hpos | hneg
  · rw [abs_of_nonneg hpos] at h₁ h₂ ⊢
    linarith
  · rw [abs_of_nonpos hneg] at h₁ h₂ ⊢
    linarith

/-- 20.c. Jednoznaczność rozwiązania na całych skończonych orbitach. -/
theorem stencil_injective : Function.Injective (stencil s) := by
  intro d v h
  have hz (i : α) : |stencil s (d - v) i| ≤ 0 := by
    have hi := congrFun h i
    simp only [stencil, Pi.sub_apply] at hi ⊢
    exact abs_nonpos_iff.mpr (by linarith)
  funext j
  have hj := residual_bound s (d - v) 0 hz j
  simpa only [Pi.sub_apply, zero_div, abs_nonpos_iff, sub_eq_zero] using hj

/-- 20.c. Pełny cykl identyfikuje dokładnie różnicę D. -/
theorem identify (f d : α → ℝ) : stencil s d = rhs s (U s f) ↔ d = D s f := by
  rw [← equation, (stencil_injective s).eq_iff]

end FiniteCycle

/-! ### 20.c. Rozkład na dwa filtry geometryczne

Dla przesunięcia S i r = 2 − √3 mamy
(I + r S)(I + r S⁻¹) = r (4 I + S + S⁻¹).
Przeciwne kierunki filtracji dają różnicę, w której znika wyraz centralny.
-/

/-- 20.c. Moduł ilorazu kolejnych wyrazów jądra. -/
def decay : ℝ := 2 - Real.sqrt 3

/-- 20.c. Jednostajna stała przy błędzie odczytu na wszystkich skończonych cyklach. -/
def optimalGain : ℝ := 2 * (Real.sqrt 3 - 1)

/-- 20.c. Granica modułu pojedynczego filtru przy danych ograniczonych przez δ. -/
def radius (δ : ℝ) : ℝ := δ / (1 - decay)

theorem decay_pos : 0 < decay := by
  exact sub_pos.mpr ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))

theorem decay_lt_one : decay < 1 := by
  have h := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num : (1 : ℝ)^2 < 3)
  unfold decay
  linarith

theorem decay_root : decay ^ 2 + 1 = 4 * decay := by
  unfold decay
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem gain_bounds : 0 < optimalGain ∧ optimalGain < 2 := by
  have hp := decay_pos
  have hl := decay_lt_one
  unfold decay at hp hl
  unfold optimalGain
  constructor <;> linarith

theorem radius_step (δ : ℝ) : radius δ = δ + decay * radius δ := by
  have h : 0 < 1 - decay := sub_pos.mpr decay_lt_one
  unfold radius
  field_simp
  ring

theorem gain_radius (δ : ℝ) : optimalGain * δ = 4 * decay * radius δ := by
  have h : 0 < 1 - decay := sub_pos.mpr decay_lt_one
  have hk : optimalGain * (1 - decay) = 4 * decay := by
    unfold optimalGain decay
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  unfold radius
  field_simp
  linear_combination δ * hk

/-- 20.c. Złożenie obu czynników odtwarza trójpunktowe równanie. -/
theorem factor_identity (e a : α → ℝ) (ha : ∀ i, a i + decay * a (s i) = e i) (i : α) :
    decay * stencil s a i = e i + decay * e (s.symm i) := by
  rw [← ha i, ← ha (s.symm i), Equiv.apply_symm_apply, stencil]
  linear_combination -(a i) * decay_root

/-- 20.c. Dwa filtry jednostronne dają dokładną odpowiedź na błąd energii e. -/
theorem filter_response (e a b : α → ℝ)
    (ha : ∀ i, a i + decay * a (s i) = e i)
    (hb : ∀ i, b i + decay * b (s.symm i) = e i) :
    stencil s (fun i => 2 * (a i - b i)) = rhs s e := by
  funext i
  have h₁ := factor_identity s e a ha i
  have h₂ := factor_identity s.symm e b hb i
  apply mul_left_cancel₀ decay_pos.ne'
  simp only [stencil, rhs, Equiv.symm_symm] at h₁ h₂ ⊢
  linarith

section FiniteCycle

variable [Finite α]

/-- 20.c. Zasada maksimum dla jednego kierunku filtracji. -/
theorem filter_bound (a : α → ℝ) (δ : ℝ) (h : ∀ i, |a i + decay * a (s i)| ≤ δ)
    (j : α) : |a j| ≤ radius δ := by
  let : Nonempty α := ⟨j⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => |a i|)
  have ht : |a k| ≤ δ + decay * |a k| := by
    calc
      |a k| = |(a k + decay * a (s k)) - decay * a (s k)| := by rw [add_sub_cancel_right]
      _ ≤ |a k + decay * a (s k)| + |decay * a (s k)| := abs_sub _ _
      _ ≤ δ + decay * |a k| := by
        rw [abs_mul, abs_of_pos decay_pos]
        exact add_le_add (h k) (mul_le_mul_of_nonneg_left (hk (s k)) decay_pos.le)
  apply (hk j).trans
  exact (le_div_iff₀ (sub_pos.mpr decay_lt_one)).mpr (by linarith)

/-- 20.c. W skończonym wymiarze iniekcja filtru zapewnia istnienie dla każdych danych. -/
theorem filter_exists (e : α → ℝ) :
    ∃ a : α → ℝ, ∀ i, a i + decay * a (s i) = e i := by
  let L : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun a i => a i + decay * a (s i)
      map_add' := by
        intro a b
        funext i
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c a
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hh (i : α) : |a i + decay * a (s i)| ≤ 0 :=
      abs_nonpos_iff.mpr (congrFun ha i)
    funext j
    have hj := filter_bound s a 0 hh j
    simpa only [radius, zero_div, abs_nonpos_iff, Pi.zero_apply] using hj
  obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective hi e
  exact ⟨a, fun i => congrFun ha i⟩

/-- 20.c. Nawet przy dowolnym odczycie u rekonstrukcja d istnieje i jest jedyna. -/
theorem reconstruct (u : α → ℝ) : ∃! d, stencil s d = rhs s u := by
  obtain ⟨a, ha⟩ := filter_exists s u
  obtain ⟨b, hb⟩ := filter_exists s.symm u
  have h := filter_response s u a b ha hb
  exact ⟨_, h, fun _ hg => stencil_injective s (hg.trans h.symm)⟩

end FiniteCycle

/-! ### 20.c. Różnica filtrów na dwóch przeciwbieżnych orbitach

Znak (−1)^k zamienia ujemny iloraz jądra na dodatni. W punkcie zerowym
dane z obu kierunków znoszą się. Ponowny powrót do tego punktu wyklucza
równość w oszacowaniu jednostajnym dla dodatniego δ.
-/

def contrast (a b : α → ℝ) (j : α) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (a ((s ^ k) j) - b (((s⁻¹) ^ k) j))

theorem contrast_zero (a b : α → ℝ) (j : α) : contrast s a b j 0 = a j - b j := by
  simp [contrast]

theorem contrast_step (e a b : α → ℝ)
    (ha : ∀ i, a i + decay * a (s i) = e i)
    (hb : ∀ i, b i + decay * b (s.symm i) = e i) (j : α) (k : ℕ) :
    contrast s a b j k = contrast s e e j k + decay * contrast s a b j (k + 1) := by
  unfold contrast
  rw [← ha _, ← hb _, pow_succ' s, pow_succ' s⁻¹, pow_succ (-1 : ℝ),
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  ring

theorem contrast_bound (a b : α → ℝ) (M : ℝ)
    (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M) (j : α) (k : ℕ) :
    |contrast s a b j k| ≤ 2 * M := by
  simp only [contrast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, two_mul]
  exact (abs_sub _ _).trans (add_le_add (ha _) (hb _))

section FiniteCycle

variable [Finite α]

theorem contrast_limit (e a b : α → ℝ) (δ : ℝ) (he : ∀ i, |e i| ≤ δ)
    (ha : ∀ i, a i + decay * a (s i) = e i)
    (hb : ∀ i, b i + decay * b (s.symm i) = e i) (j : α) (k : ℕ) :
    |contrast s a b j k| ≤ 2 * radius δ :=
  contrast_bound s a b _ (filter_bound s a δ (fun i => (ha i).symm ▸ he i))
    (filter_bound s.symm b δ (fun i => (hb i).symm ▸ he i)) j k

/-- 20.c. Przy δ > 0 żaden skończony cykl nie osiąga kresu wszystkich długości.
Równość wymuszałaby nasycenie na każdym następnym kroku, także po powrocie. -/
theorem contrast_strict (e a b : α → ℝ) (δ : ℝ) (hδ : 0 < δ) (he : ∀ i, |e i| ≤ δ)
    (ha : ∀ i, a i + decay * a (s i) = e i)
    (hb : ∀ i, b i + decay * b (s.symm i) = e i) (j : α) :
    |contrast s a b j 1| < 2 * radius δ := by
  by_contra! h
  have sat (k : ℕ) : 2 * radius δ ≤ |contrast s a b j (k + 1)| := by
    induction k with
    | zero => exact h
    | succ k ih =>
      have htri := abs_add_le (contrast s e e j (k + 1))
        (decay * contrast s a b j (k + 1 + 1))
      rw [← contrast_step s e a b ha hb, abs_mul, abs_of_pos decay_pos] at htri
      have hdata := contrast_bound s e e δ he he j (k + 1)
      apply le_of_mul_le_mul_left _ decay_pos
      linarith only [radius_step δ, ih, htri, hdata]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos s).ne'
  change orderOf s = k + 1 at hk
  have hret := sat k
  rw [← hk, contrast, inv_pow, pow_orderOf_eq_one, inv_one, Equiv.Perm.one_apply,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hret
  have hz := contrast_step s e a b ha hb j 0
  rw [contrast_zero, contrast_zero, sub_self, zero_add] at hz
  rw [hz, abs_mul, abs_of_pos decay_pos] at hret
  have hm := mul_le_mul_of_nonneg_left (contrast_limit s e a b δ he ha hb j 1) decay_pos.le
  linarith only [hδ, hret, hm, radius_step δ]

/-- 20.c. Odpowiedź na sam błąd odczytu ma jednostajny współczynnik 2(√3 − 1). -/
theorem signal_bound (e d : α → ℝ) (δ : ℝ) (he : ∀ i, |e i| ≤ δ)
    (hd : stencil s d = rhs s e) (j : α) :
    |d j| ≤ optimalGain * δ ∧ (0 < δ → |d j| < optimalGain * δ) := by
  obtain ⟨a, ha⟩ := filter_exists s e
  obtain ⟨b, hb⟩ := filter_exists s.symm e
  have hd' := stencil_injective s (hd.trans (filter_response s e a b ha hb).symm)
  have hz := contrast_step s e a b ha hb j 0
  rw [contrast_zero, contrast_zero, sub_self, zero_add] at hz
  have hgain : optimalGain * δ = 2 * decay * (2 * radius δ) := by rw [gain_radius]; ring
  have hdj : d j = 2 * (a j - b j) := congrFun hd' j
  rw [hdj, hz, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos decay_pos, ← mul_assoc, hgain]
  have hp : 0 < 2 * decay := mul_pos (by norm_num) decay_pos
  exact ⟨mul_le_mul_of_nonneg_left (contrast_limit s e a b δ he ha hb j 1) hp.le,
    fun hδ => mul_lt_mul_of_pos_left (contrast_strict s e a b δ hδ he ha hb j) hp⟩

/-- 20.c. Ostra granica jednostajna dla pełnych cykli. Dla δ > 0 na każdym
skończonym cyklu nierówność jest ścisła. Nie jest to prawo siły w K20. -/
theorem noisy_energy_sharp (f u d : α → ℝ) (δ ε : ℝ)
    (e : ∀ i, |u i - U s f i| ≤ δ) (h : ∀ i, |stencil s d i - rhs s u i| ≤ ε) (j : α) :
    |d j - D s f j| ≤ ε / 2 + optimalGain * δ ∧
      (0 < δ → |d j - D s f j| < ε / 2 + optimalGain * δ) := by
  obtain ⟨v, hv, _⟩ := reconstruct s (u - U s f)
  have hr (i : α) : |stencil s (d - D s f - v) i| ≤ ε := by
    have hi : stencil s (d - D s f - v) i = stencil s d i - rhs s u i := by
      have h₁ := congrFun (equation s f) i
      have h₂ := congrFun hv i
      simp only [stencil, rhs, Pi.sub_apply] at h₁ h₂ ⊢
      linarith
    rw [hi]
    exact h i
  have hres := residual_bound s _ ε hr j
  have hsig := signal_bound s _ v δ e hv j
  have ht := abs_sub_le (d j - D s f j) (v j) 0
  simp only [sub_zero] at ht
  exact ⟨ht.trans (add_le_add hres hsig.1),
    fun hδ => lt_of_le_of_lt ht (add_lt_add_of_le_of_lt hres (hsig.2 hδ))⟩

/-- 20.c. Granica ε/2 + 2δ z zadania. Współczynnik 2 przy δ jest zgrubny. -/
theorem noisy_energy (f u d : α → ℝ) (δ ε : ℝ)
    (e : ∀ i, |u i - U s f i| ≤ δ) (h : ∀ i, |stencil s d i - rhs s u i| ≤ ε) (j : α) :
    |d j - D s f j| ≤ ε / 2 + 2 * δ := by
  have hδ := (abs_nonneg _).trans (e j)
  exact (noisy_energy_sharp s f u d δ ε e h j).1.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right gain_bounds.2.le hδ) _)

end FiniteCycle

/-! ### 20.c. Świadkowie ostrości

Na parzystym cyklu długości 2n + 2 ustawiamy przeciwne błędy po obu stronach
zera ze zmianą znaku co krok. Przez n kroków kontrast danych ma wartość 2δ.
Po n krokach pozostaje ogon kontrolowany przez (2 − √3)^n. Niezależnie można
nałożyć naprzemienną resztę równania o module ε.
-/

/-- 20.c. Skończone rozwinięcie z dokładną resztą dla n nasyconych różnic. -/
theorem geometric_prefix (e a b : α → ℝ) (δ : ℝ)
    (ha : ∀ i, a i + decay * a (s i) = e i)
    (hb : ∀ i, b i + decay * b (s.symm i) = e i) (j : α) (n : ℕ)
    (hp : ∀ k : ℕ, 0 < k → k ≤ n → contrast s e e j k = 2 * δ) :
    2 * (a j - b j) = optimalGain * δ +
      2 * decay ^ (n + 1) * (contrast s a b j (n + 1) - 2 * radius δ) := by
  induction n with
  | zero =>
    have hz := contrast_step s e a b ha hb j 0
    rw [contrast_zero, contrast_zero, sub_self, zero_add] at hz
    rw [gain_radius, hz, pow_one]
    ring
  | succ n ih =>
    have hh := ih (fun k hk hkn => hp k hk (Nat.le_succ_of_le hkn))
    have ht := contrast_step s e a b ha hb j (n + 1)
    rw [hp (n + 1) (Nat.succ_pos n) le_rfl] at ht
    have hc : contrast s a b j (n + 1) - 2 * radius δ =
        decay * (contrast s a b j (n + 1 + 1) - 2 * radius δ) := by
      linarith only [ht, radius_step δ]
    rw [hh, hc, pow_succ decay (n + 1)]
    ring

/-- 20.c. Dolna granica rekonstrukcji w punkcie, wokół którego n par
próbek daje maksymalny kontrast. -/
theorem prefix_lower [Finite α] (e d : α → ℝ) (δ : ℝ) (he : ∀ i, |e i| ≤ δ)
    (hd : stencil s d = rhs s e) (j : α) (n : ℕ)
    (hp : ∀ k : ℕ, 0 < k → k ≤ n → contrast s e e j k = 2 * δ) :
    optimalGain * δ * (1 - 2 * decay ^ n) ≤ d j := by
  obtain ⟨a, ha⟩ := filter_exists s e
  obtain ⟨b, hb⟩ := filter_exists s.symm e
  have hd' := stencil_injective s (hd.trans (filter_response s e a b ha hb).symm)
  have hdj : d j = 2 * (a j - b j) := congrFun hd' j
  have ht := (abs_le.mp (contrast_limit s e a b δ he ha hb j (n + 1))).1
  have hm := mul_le_mul_of_nonneg_left ht (pow_pos decay_pos (n + 1)).le
  rw [hdj, geometric_prefix s e a b δ ha hb j n hp, gain_radius, pow_succ]
  rw [pow_succ] at hm
  linarith only [hm]

/-- 20.c. Naprzemienny tryb na cyklu parzystym, z dowolną amplitudą t. -/
def alternating (n : ℕ) (t : ℝ) (i : Fin (2 * n + 2)) : ℝ := (-1 : ℝ) ^ i.val * t

theorem alternating_step (n : ℕ) (t : ℝ) (i : Fin (2 * n + 2)) :
    alternating n t (finRotate _ i) = -alternating n t i := by
  simp only [alternating, finRotate_apply, Fin.val_add, Fin.val_one]
  by_cases h : i.val + 1 < 2 * n + 2
  · rw [Nat.mod_eq_of_lt h, pow_succ]
    ring
  · have hi : i.val + 1 = 2 * n + 2 := by omega
    have ho : Odd i.val := ⟨n, by omega⟩
    rw [hi, Nat.mod_self, pow_zero, ho.neg_one_pow]
    ring

/-- 20.c. Przy zerowym błędzie energii dᵢ = (−1)^i ε/2 osiąga ε/2
w każdym punkcie każdego cyklu tej rodziny, włącznie z cyklem długości 2. -/
theorem residual_sharp (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (i : Fin (2 * n + 2)) :
    |stencil (finRotate _) (alternating n (ε / 2)) i| = ε ∧
      |alternating n (ε / 2) i| = ε / 2 := by
  have hp := alternating_step n (ε / 2) ((finRotate _).symm i)
  rw [Equiv.apply_symm_apply] at hp
  have hm : alternating n (ε / 2) ((finRotate _).symm i) = -alternating n (ε / 2) i := by
    linarith
  have hd : stencil (finRotate _) (alternating n (ε / 2)) i = 2 * alternating n (ε / 2) i := by
    rw [stencil, hm, alternating_step]
    ring
  have ha : |alternating n (ε / 2) i| = ε / 2 := by
    rw [alternating, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg]
    exact div_nonneg hε (by norm_num)
  rw [hd, abs_mul, ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨by ring, rfl⟩

/-- 20.c. Przeciwne znaki po dwóch stronach początku cyklu. -/
def splitNoise (n : ℕ) (δ : ℝ) (i : Fin (2 * n + 2)) : ℝ :=
  if i.val ≤ n then alternating n δ i else -alternating n δ (-i)

theorem splitNoise_bound (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (i : Fin (2 * n + 2)) :
    |splitNoise n δ i| ≤ δ := by
  unfold splitNoise
  split <;> simp [alternating, abs_mul, abs_pow, abs_of_nonneg hδ]

open scoped Fin.NatCast in
/-- 20.c. Pierwsze n par nie nakłada się, więc wszystkie mogą nasycić kontrast. -/
theorem splitNoise_prefix (n : ℕ) (δ : ℝ) (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    contrast (finRotate _) (splitNoise n δ) (splitNoise n δ) 0 k = 2 * δ := by
  have hp (m : ℕ) : ((finRotate (2 * n + 2) ^ m) 0) = (m : Fin (2 * n + 2)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ]
  have hm (m : ℕ) : (((finRotate (2 * n + 2))⁻¹ ^ m) 0) = -(m : Fin (2 * n + 2)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def,
        finRotate_symm_apply, Nat.cast_succ]
      abel
  have hv : (k : Fin (2 * n + 2)).val = k := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hn : (k : Fin (2 * n + 2)) ≠ 0 := by
    intro he
    rw [he, Fin.val_zero] at hv
    omega
  have hg : ¬ (-(k : Fin (2 * n + 2))).val ≤ n := by
    rw [Fin.val_neg, ite_eq_right hn, hv]
    omega
  rw [contrast, hp k, hm k, splitNoise, splitNoise, ite_eq_right hg, neg_neg, hv, ite_eq_left hkn,
    alternating, hv]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> ring

/-! ### 20.c. Ostre współczynniki jednostajne obu rodzajów błędu -/

/-- 20.c. Jedna rodzina parzystych cykli realizuje jednocześnie pełny wkład reszty
i dolną granicę wkładu odczytu z geometrycznie malejącym błędem. -/
theorem finite_witness (n : ℕ) (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    ∃ u d : Fin (2 * n + 2) → ℝ,
      (∀ i, |u i - U (finRotate _) 0 i| ≤ δ) ∧
      (∀ i, |stencil (finRotate _) d i - rhs (finRotate _) u i| ≤ ε) ∧
      ε / 2 + optimalGain * δ * (1 - 2 * decay ^ n) ≤ |d 0 - D (finRotate (2 * n + 2)) 0 0| := by
  obtain ⟨v, hv, _⟩ := reconstruct (finRotate _) (splitNoise n δ)
  refine ⟨splitNoise n δ, v + alternating n (ε / 2), ?_, ?_, ?_⟩
  · intro i
    simpa [U] using splitNoise_bound n δ hδ i
  · intro i
    have hc : stencil (finRotate _) (v + alternating n (ε / 2)) i -
        rhs (finRotate _) (splitNoise n δ) i =
        stencil (finRotate _) (alternating n (ε / 2)) i := by
      rw [← hv]
      simp only [stencil, Pi.add_apply]
      ring
    rw [hc, (residual_sharp n ε hε i).1]
  · have hl := prefix_lower (finRotate _) (splitNoise n δ) v δ
      (splitNoise_bound n δ hδ) hv 0 n (splitNoise_prefix n δ)
    apply le_trans _ (le_abs_self _)
    simp only [Pi.add_apply, alternating, Fin.val_zero, pow_zero, one_mul, D,
      Pi.zero_apply, sub_self, zero_div, sub_zero]
    linarith only [hl]

/-- 20.c. Każdą liczbę mniejszą od ε/2 + 2(√3 − 1)δ można przekroczyć
na pewnym pojedynczym skończonym cyklu, nawet dla sygnału f = 0. -/
theorem near_sharp (δ ε B : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hB : B < ε / 2 + optimalGain * δ) :
    ∃ (n : ℕ) (u d : Fin (2 * n + 2) → ℝ),
      (∀ i, |u i - U (finRotate _) 0 i| ≤ δ) ∧
      (∀ i, |stencil (finRotate _) d i - rhs (finRotate _) u i| ≤ ε) ∧
      B < |d 0 - D (finRotate (2 * n + 2)) 0 0| := by
  have hg := gain_bounds.1
  have hpos : 0 < 1 + 2 * optimalGain * δ := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hB) hpos) decay_lt_one
  obtain ⟨u, d, he, hr, hl⟩ := finite_witness n δ ε hδ hε
  refine ⟨n, u, d, he, hr, lt_of_lt_of_le ?_ hl⟩
  linarith only [(lt_div_iff₀ hpos).mp hn, pow_pos decay_pos n]

/-- 20.c. Pełna klasyfikacja jednostajnych współczynników Aε + Bδ.
Stała 1/2 jest osiągana. Stała 2(√3 − 1) jest kresem po długościach cykli. -/
theorem optimal_coefficients (A B : ℝ) :
    (∀ (ι : Type) [Finite ι] (p : Equiv.Perm ι) (f u d : ι → ℝ) (δ ε : ℝ),
      (∀ i, |u i - U p f i| ≤ δ) → (∀ i, |stencil p d i - rhs p u i| ≤ ε) →
      ∀ j, |d j - D p f j| ≤ A * ε + B * δ) ↔
      1 / 2 ≤ A ∧ optimalGain ≤ B := by
  constructor
  · intro h
    constructor
    · by_contra! hA
      obtain ⟨n, u, d, he, hr, hl⟩ := near_sharp 0 1 A le_rfl (by norm_num) (by simpa using hA)
      have := h _ (finRotate _) 0 u d 0 1 he hr 0
      linarith
    · by_contra! hB
      obtain ⟨n, u, d, he, hr, hl⟩ := near_sharp 1 0 B (by norm_num) le_rfl (by simpa using hB)
      have := h _ (finRotate _) 0 u d 1 0 he hr 0
      linarith
  · rintro ⟨hA, hB⟩ ι _ p f u d δ ε he hr j
    have hδ := (abs_nonneg _).trans (he j)
    have hε := (abs_nonneg _).trans (hr j)
    apply (noisy_energy_sharp p f u d δ ε he hr j).1.trans
    have ha := mul_le_mul_of_nonneg_right hA hε
    exact add_le_add (by linarith only [ha]) (mul_le_mul_of_nonneg_right hB hδ)

end ProbeCycle

end SeedCore.L5_LinearChargeProbeAndDipoleBounds

end

noncomputable section

namespace SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_CoulombAndGreen

/-! ### 22.a. Rozszerzenie rozkładu jednostajnego na cyklu

Przesuwamy masę z pierwszych `m` węzłów na pierwsze `m+1` węzłów.
Współrzędne liczymy od położenia ładunku, w orientacji `after`.
Ostatnia krawędź cyklu ma zerowy strumień dla `m < N`. -/

variable {N m : ℕ}

/-- 22.a. Rozkład na początkowym odcinku długości `m`. -/
def lineMass (m : ℕ) (u : Fin N) : ℝ :=
  if u.val < m then 1 / (m : ℝ) else 0

/-- 22.a. Skumulowana różnica dwóch kolejnych rozkładów na cyklu. -/
def lineFlow (m : ℕ) (u : Fin N) : ℝ :=
  if u.val < m then ((u.val : ℝ) + 1) / ((m : ℝ) * (m + 1)) else 0

theorem lineMass_sum (hm : 0 < m) (hN : m ≤ N) :
    (∑ u : Fin N, lineMass m u) = 1 := by
  let f : ℕ → ℝ := fun j => if j < m then 1 / (m : ℝ) else 0
  have he : ∑ j ∈ Finset.range m, f j = ∑ j ∈ Finset.range N, f j := by
    refine Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_
    exact ite_eq_right (by simpa only [Finset.mem_range] using hj)
  change ∑ u : Fin N, f u.val = 1
  rw [Fin.sum_univ_eq_sum_range f, ← he]
  have hconst : ∑ j ∈ Finset.range m, f j = ∑ _j ∈ Finset.range m, 1 / (m : ℝ) :=
    Finset.sum_congr rfl fun _ hj => ite_eq_left (Finset.mem_range.mp hj)
  rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp

theorem lineMass_bounds (m : ℕ) (u : Fin N) :
    0 ≤ lineMass m u ∧ lineMass m u ≤ 1 / (m : ℝ) := by
  unfold lineMass
  split <;> constructor <;> first | exact le_rfl | positivity

theorem lineFlow_bounds (m : ℕ) (u : Fin N) :
    0 ≤ lineFlow m u ∧ lineFlow m u ≤ lineMass m u := by
  unfold lineFlow lineMass
  split
  · rename_i h
    have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hu : (u.val : ℝ) + 1 ≤ m := by exact_mod_cast h
    constructor
    · positivity
    · field_simp
      linarith
  · exact ⟨le_rfl, le_rfl⟩

/-- 22.a. Różnica wsteczna strumienia, łącznie z przejściem przez zero cyklu. -/
theorem lineFlow_diff [NeZero N] (hm : 0 < m) (hN : m < N) (u : Fin N) :
    lineFlow m u - lineFlow m (u - 1) = lineMass m u - lineMass (m + 1) u := by
  have hp : lineFlow m (u - 1) =
      if u.val < m + 1 then (u.val : ℝ) / ((m : ℝ) * (m + 1)) else 0 := by
    by_cases hz : u = 0
    · subst u
      have hw : ((0 : Fin N) - 1).val = N - 1 := by
        rw [Fin.val_sub, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N),
          Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      rw [lineFlow, hw, ite_eq_right (by omega : ¬ N - 1 < m)]
      simp
    · have hpos : 1 ≤ u.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hz)
      rw [lineFlow, Fin.val_sub_one_of_ne_zero hz, Nat.cast_sub hpos, Nat.cast_one,
        sub_add_cancel]
      simp only [show u.val - 1 < m ↔ u.val < m + 1 by omega]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [hp, lineFlow, lineMass, lineMass, Nat.cast_add, Nat.cast_one]
  rcases lt_trichotomy u.val m with h | h | h
  · simp only [ite_eq_left h, ite_eq_left (show u.val < m + 1 by omega)]
    field_simp
    ring
  · simp only [h, lt_self_iff_false, ite_false, Nat.lt_succ_self, ite_true]
    field_simp
  · simp [h.not_gt, show ¬u.val < m + 1 by omega]

/-! ### 22.a. Jeden krok na torusie `N³`

Wzdłuż osi `i` płynie jednowymiarowy strumień. W pozostałych kierunkach
ważymy go rozkładem już rozszerzonym dla `j < i` i starym dla `i < j`.
W dywergencji pośrednie rozkłady prostokątne znoszą się parami. -/

/-- 22.a. Czynnik w kierunku `j` dla strumienia w kierunku `i`. -/
def layerFactor (m : ℕ) (i j : Fin 3) (u : Fin N) : ℝ :=
  if j = i then lineFlow m u else if j < i then lineMass (m + 1) u else lineMass m u

theorem layerFactor_bounds (hm : 0 < m) (i j : Fin 3) (u : Fin N) :
    0 ≤ layerFactor m i j u ∧ layerFactor m i j u ≤ 1 / (m : ℝ) := by
  unfold layerFactor
  split
  · exact ⟨(lineFlow_bounds m u).1, (lineFlow_bounds m u).2.trans (lineMass_bounds m u).2⟩
  split
  · have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
    exact ⟨(lineMass_bounds (m + 1) u).1, (lineMass_bounds (m + 1) u).2.trans
      (div_le_div_of_nonneg_left zero_le_one hpos (by simp))⟩
  exact lineMass_bounds m u

theorem layerFactor_sum_le (hm : 0 < m) (hN : m < N) (i j : Fin 3) :
    (∑ u : Fin N, layerFactor m i j u) ≤ 1 := by
  by_cases he : j = i
  · simp only [layerFactor, ite_eq_left he]
    exact (Finset.sum_le_sum fun u _ => (lineFlow_bounds m u).2).trans_eq
      (lineMass_sum hm hN.le)
  by_cases hl : j < i
  · simp only [layerFactor, ite_eq_right he, ite_eq_left hl]
    exact (lineMass_sum (Nat.succ_pos m) hN).le
  simp only [layerFactor, ite_eq_right he, ite_eq_right hl]
  exact (lineMass_sum hm hN.le).le

variable [NeZero N]

/-- 22.a. Rozkład na kostce o boku `m` zaczynającej się w `a`, z zawijaniem modulo `N`. -/
def cubeMass (m : ℕ) (a : Sites (fun _ => N)) : ScalarField (fun _ => N) :=
  fun z => ∏ i : Fin 3, lineMass m (z i - a i)

/-- 22.a. Pole próbne dla jednego rozszerzenia kostki. -/
def layer (m : ℕ) (a : Sites (fun _ => N)) : LinkArray (fun _ => N) :=
  fun i z => ∏ j : Fin 3, layerFactor m i j (z j - a j)

omit [NeZero N] in
theorem layer_bounds (hm : 0 < m) (a : Sites (fun _ => N)) (i : Fin 3)
    (z : Sites (fun _ => N)) :
    0 ≤ layer m a i z ∧ layer m a i z ≤ 1 / (m : ℝ) ^ 3 := by
  have hn (j : Fin 3) (_ : j ∈ Finset.univ) := (layerFactor_bounds hm i j (z j - a j)).1
  refine ⟨Finset.prod_nonneg hn, ?_⟩
  calc layer m a i z
    _ ≤ ∏ _j : Fin 3, 1 / (m : ℝ) :=
      Finset.prod_le_prod₀ hn fun j _ => (layerFactor_bounds hm i j (z j - a j)).2
    _ = _ := by simp

theorem layer_sum_le (hm : 0 < m) (hN : m < N) (a : Sites (fun _ => N)) (i : Fin 3) :
    (∑ z, layer m a i z) ≤ 1 := by
  let f : Fin 3 → Fin N → ℝ := fun j u => layerFactor m i j (u - a j)
  have he (j : Fin 3) : (∑ u, f j u) ≤ 1 := by
    have e : (∑ u, f j u) = ∑ u : Fin N, layerFactor m i j u :=
      Equiv.sum_comp (Equiv.subRight (a j)) (layerFactor m i j)
    exact e.trans_le (layerFactor_sum_le hm hN i j)
  calc (∑ z, layer m a i z)
    _ = ∏ j, ∑ u, f j u := (Fintype.prod_sum f).symm
    _ ≤ 1 := Finset.prod_le_one₀ (fun j _ => Finset.sum_nonneg fun u _ =>
      (layerFactor_bounds hm i j (u - a j)).1) fun j _ => he j

/-- 22.a. Tożsamość dywergencji na wszystkich węzłach, także na szwach torusa. -/
theorem divergence_layer (hm : 0 < m) (hN : m < N) (a : Sites (fun _ => N)) :
    divergence (layer m a) = cubeMass m a - cubeMass (m + 1) a := by
  funext z
  have hd (i : Fin 3) := lineFlow_diff hm hN (z i - a i)
  simp only [divergence, Fin.sum_univ_three, diff, layer, cubeMass, Fin.prod_univ_three,
    layerFactor, before, Pi.sub_apply]
  simp (config := { decide := true }) only [Function.update_apply,
    ite_true, ite_false, Fin.isValue]
  rw [sub_right_comm (z 0) 1, sub_right_comm (z 1) 1, sub_right_comm (z 2) 1]
  linear_combination
    lineMass m (z 1 - a 1) * lineMass m (z 2 - a 2) * hd 0 +
    lineMass (m + 1) (z 0 - a 0) * lineMass m (z 2 - a 2) * hd 1 +
    lineMass (m + 1) (z 0 - a 0) * lineMass (m + 1) (z 1 - a 1) * hd 2

/-! ### 22.a. Suma warstw i koszt wyrazów mieszanych

Dla przyrostu `v` i wyniku `w = u + v ≥ 0` mamy
`w² - u² = 2vw - v² ≤ 2w/m³`. Na każdej osi suma `w` nie przekracza `m`.
Stąd przyrost sumy kwadratów na trzech osiach wynosi najwyżej
`6/m² ≤ 12(1/m - 1/(m+1))`. Nie zakładamy ortogonalności warstw. -/

omit [NeZero N] in
theorem power_layer_le (hm : 0 < m) (a : Sites (fun _ => N)) (E : LinkArray (fun _ => N))
    (hn : ∀ i z, 0 ≤ (E + layer m a) i z)
    (hs : ∀ i, (∑ z, (E + layer m a) i z) ≤ (m : ℝ)) :
    linkPower (E + layer m a) ≤ linkPower E + 12 * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
  let c : ℝ := 2 * (1 / (m : ℝ) ^ 3)
  have htotal : (∑ i, ∑ z, (E + layer m a) i z) ≤ 3 * (m : ℝ) := by
    calc _
      _ ≤ ∑ _i : Fin 3, (m : ℝ) := Finset.sum_le_sum fun i _ => hs i
      _ = _ := by simp
  have hstep (x y : ℝ) (hp : 0 ≤ x + y) (hy : y ≤ 1 / (m : ℝ) ^ 3) :
      (x + y) * (x + y) ≤ x * x + c * (x + y) := by
    dsimp [c]
    nlinarith only [mul_le_mul_of_nonneg_right hy hp, sq_nonneg y]
  have hcost : c * (3 * (m : ℝ)) ≤ 12 * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hm1 : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    dsimp [c]
    field_simp
    linarith
  calc _
    _ ≤ linkPower E + c * ∑ i, ∑ z, (E + layer m a) i z := by
      unfold linkPower dotLinks
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ =>
        hstep (E i z) (layer m a i z) (hn i z) (layer_bounds hm a i z).2
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left htotal
      (show 0 ≤ c by dsimp [c]; positivity)).trans hcost)

/-- 22.a. Indukcyjnie zbudowane pole rozprowadza masę z jednego punktu na kostkę.
Suma kwadratów jest ograniczona również przy `m = N`. -/
theorem spread_to_cube (a : Sites (fun _ => N)) (hm : 1 ≤ m) (hN : m ≤ N) :
    ∃ E : LinkArray (fun _ => N), divergence E = cubeMass 1 a - cubeMass m a ∧
      (∀ i z, 0 ≤ E i z) ∧ (∀ i, (∑ z, E i z) ≤ (m : ℝ) - 1) ∧
      linkPower E ≤ 12 * (1 - 1 / (m : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact ⟨0, by simp [divergence, diff, funext_iff], by simp, by simp,
      by simp [linkPower, dotLinks]⟩
  | succ m hm ih =>
    obtain ⟨E, hd, hn, hs, hp⟩ := ih (by omega)
    have hn' (i : Fin 3) (z : Sites (fun _ => N)) : 0 ≤ (E + layer m a) i z :=
      add_nonneg (hn i z) (layer_bounds hm a i z).1
    have hs' (i : Fin 3) : (∑ z, (E + layer m a) i z) ≤ (m : ℝ) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      linarith only [hs i, layer_sum_le hm hN a i]
    refine ⟨E + layer m a, ?_, hn', ?_, ?_⟩
    · have hadd : divergence (E + layer m a) = divergence E + divergence (layer m a) := by
        funext z
        simp only [divergence, diff, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hadd, hd, divergence_layer hm hN, sub_add_sub_cancel]
    · simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hs'
    · rw [Nat.cast_add, Nat.cast_one]
      linarith only [hp, power_layer_le hm a E hn' hs']

/-- 22.a. Pierwsza kostka jest deltą w punkcie `a`. -/
theorem cubeMass_one (a z : Sites (fun _ => N)) :
    cubeMass 1 a z = if z = a then 1 else 0 := by
  split
  · subst z
    simp [cubeMass, lineMass]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hn : (z i - a i).val ≠ 0 := Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr hi)
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (show lineMass 1 (z i - a i) = 0 from ite_eq_right (by omega : ¬ (z i - a i).val < 1))

omit [NeZero N] in
/-- 22.a. Ostatnia kostka daje to samo tło dla wszystkich punktów startowych. -/
theorem cubeMass_full (a z : Sites (fun _ => N)) :
    cubeMass N a z = 1 / (N : ℝ) ^ 3 := by
  simp [cubeMass, lineMass]

/-! ### 22.a. Od dwóch kostek do źródła neutralnego -/

/-- 22.a. Dipol jednostkowy `δₐ − δᵦ`, również dla pokrywających się punktów. -/
def dipole (a b : Sites (fun _ => N)) : ScalarField (fun _ => N) :=
  fun z => (if z = a then 1 else 0) - (if z = b then 1 else 0)

omit [NeZero N] in
theorem dipole_eq_localized (a b : Sites (fun _ => N)) :
    dipole a b = fun z =>
      diracDensity (localizedSpinor a z) - diracDensity (localizedSpinor b z) := by
  funext z
  rw [dipole, diracDensity_localizedSpinor, diracDensity_localizedSpinor]

omit [NeZero N] in
theorem dipole_sum (a b : Sites (fun _ => N)) : (∑ z, dipole a b z) = 0 := by
  simp [dipole, Finset.sum_sub_distrib]

/-- 22.a. Oba pola mają nieujemne składowe, więc odejmowanie usuwa wspólne tło
i daje niedodatni wyraz mieszany w energii. W definicji `linkEnergy` jest już czynnik `1/2`. -/
theorem dipole_trial (a b : Sites (fun _ => N)) (s : ℝ) :
    ∃ F : LinkArray (fun _ => N), divergence F = (fun z => s * dipole a b z) ∧
      linkEnergy F ≤ 12 * s ^ 2 * (1 - 1 / (N : ℝ)) := by
  obtain ⟨A, ha, ha0, _, hpa⟩ := spread_to_cube a (NeZero.pos N) le_rfl
  obtain ⟨B, hb, hb0, _, hpb⟩ := spread_to_cube b (NeZero.pos N) le_rfl
  let F : LinkArray (fun _ => N) := fun i z => s * (A i z - B i z)
  refine ⟨F, ?_, ?_⟩
  · funext z
    have hd : divergence F z = s * (divergence A z - divergence B z) := by
      unfold divergence diff F
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hd, ha, hb, Pi.sub_apply, Pi.sub_apply, cubeMass_one, cubeMass_one,
      cubeMass_full, cubeMass_full, dipole]
    ring
  · have hp : linkPower F ≤ s ^ 2 * (linkPower A + linkPower B) := by
      unfold linkPower dotLinks F
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      linarith only [mul_nonneg (sq_nonneg s) (mul_nonneg (ha0 i z) (hb0 i z))]
    unfold linkEnergy
    linarith only [hp, mul_le_mul_of_nonneg_left (add_le_add hpa hpb) (sq_nonneg s)]

/-! ### 22.a. Pole Greena jako jedyny minimizator -/

/-- 22.a. Pole z `L5_CoulombAndGreen.dipole_energy_green_formula` dla źródła
`s(δₐ − δᵦ)`, w konwencji `electro` z `L3_LatticeHodge`. -/
def greenDipole (a b : Sites (fun _ => N)) (s : ℝ) : LinkArray (fun _ => N) :=
  electro fun z => s * lapGreen (dipole a b) z

/-- 22.a. Dokładna dywergencja i wzór Greena w tym samym słowniku energii. -/
theorem greenDipole_spec (a b : Sites (fun _ => N)) (s : ℝ) :
    divergence (greenDipole a b s) = (fun z => s * dipole a b z) ∧
    linkEnergy (greenDipole a b s) =
      (s ^ 2 / 2) * (lapGreen (dipole a b) a - lapGreen (dipole a b) b) := by
  refine ⟨(electro_green_energy_identity s (dipole a b) (dipole_sum a b)).1, ?_⟩
  rw [greenDipole, dipole_eq_localized]
  exact (dipole_energy_green_formula s a b).2

/-- 22.a. Przy ustalonej dywergencji tylko pole Greena osiąga minimum.
Różnica energii to połowa sumy kwadratów składowych różnicy pól. -/
theorem greenDipole_minimum (a b : Sites (fun _ => N)) (s : ℝ)
    (E : LinkArray (fun _ => N)) (h : divergence E = divergence (greenDipole a b s)) :
    linkEnergy (greenDipole a b s) ≤ linkEnergy E ∧
      (linkEnergy E = linkEnergy (greenDipole a b s) ↔ E = greenDipole a b s) := by
  have he : linkEnergy E = linkEnergy (greenDipole a b s) + linkEnergy (E - greenDipole a b s) :=
    energy_orthogonal_split (fun z => s * lapGreen (dipole a b) z) E h
  constructor
  · rw [he]
    exact le_add_of_nonneg_right (div_nonneg (linkPower_nonneg _) (by norm_num))
  · constructor
    · intro heq
      have hz : linkPower (E - greenDipole a b s) = 0 := by
        unfold linkEnergy at he heq
        linarith only [he, heq]
      exact sub_eq_zero.mp ((linkPower_eq_zero_iff _).mp hz)
    · rintro rfl
      rfl

/-- 22.a. Porównanie z polem próbnym daje mocniejszą, zależną tylko od boku granicę. -/
theorem greenDipole_energy_le (a b : Sites (fun _ => N)) (s : ℝ) :
    linkEnergy (greenDipole a b s) ≤ 12 * s ^ 2 * (1 - 1 / (N : ℝ)) := by
  obtain ⟨F, hF, hle⟩ := dipole_trial a b s
  exact (greenDipole_minimum a b s F (hF.trans (greenDipole_spec a b s).1.symm)).1.trans hle

/-- 22.a. Na periodycznej siatce `N³` dla każdego `N > 0` i rzeczywistego `s`
istnieje jedyne pole minimalnej energii o dywergencji `s(δₓ − δᵧ)`.
Granica `648 s²` jest niezależna od rozmiaru i odległości. Dopuszczamy `x = y` oraz `N = 1`.
Wynik dotyczy wyłącznie dyskretnego pola. Nie obejmuje składników materii M12,
nie rozstrzyga uwięzienia K22 ani wartości stałej α w K20. -/
theorem cubic (N : ℕ) [NeZero N] (x y : Sites (fun _ => N)) (s : ℝ) :
    ∃ F : LinkArray (fun _ => N), divergence F = (fun z => s * dipole x y z) ∧
      linkEnergy F ≤ 648 * s ^ 2 ∧
      ∀ E : LinkArray (fun _ => N), divergence E = divergence F →
        linkEnergy F ≤ linkEnergy E ∧ (linkEnergy E = linkEnergy F ↔ E = F) := by
  refine ⟨greenDipole x y s, (greenDipole_spec x y s).1, ?_, greenDipole_minimum x y s⟩
  calc _
    _ ≤ 12 * s ^ 2 * (1 - 1 / (N : ℝ)) := greenDipole_energy_le x y s
    _ ≤ 12 * s ^ 2 := mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg s)

end SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube
end

/-! ## Kontrola aksjomatów -/

#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.charges
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.uud_udd
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.hypercharge_iff
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.colour_probes
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.U
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.D
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.stencil
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.rhs
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.equation
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.residual_bound
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.stencil_injective
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.identify
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.decay
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.optimalGain
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.radius
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.decay_pos
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.decay_lt_one
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.decay_root
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.gain_bounds
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.radius_step
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.gain_radius
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.factor_identity
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.filter_response
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.filter_bound
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.filter_exists
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.reconstruct
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_zero
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_step
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_bound
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_limit
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_strict
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.signal_bound
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.noisy_energy_sharp
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.noisy_energy
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.geometric_prefix
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.prefix_lower
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.alternating
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.alternating_step
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.residual_sharp
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.splitNoise
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.splitNoise_bound
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.splitNoise_prefix
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.finite_witness
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.near_sharp
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.optimal_coefficients
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineMass
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineFlow
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineMass_sum
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineMass_bounds
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineFlow_bounds
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineFlow_diff
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layerFactor
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layerFactor_bounds
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layerFactor_sum_le
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.cubeMass
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layer
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layer_bounds
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layer_sum_le
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.divergence_layer
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.power_layer_le
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.spread_to_cube
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.cubeMass_one
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.cubeMass_full
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.dipole
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.dipole_eq_localized
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.dipole_sum
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.dipole_trial
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole_spec
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole_minimum
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole_energy_le
#print axioms SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.cubic
