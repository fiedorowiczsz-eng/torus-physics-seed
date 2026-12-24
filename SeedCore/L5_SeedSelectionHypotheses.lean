import SeedCore.L4_DiracKramersAndWilsonSelection
import SeedCore.L5_HiggsSelectionAndDerrickScale
import SeedCore.L5_DiracQuantizationAndColorCenter

/-!
# Zasady selekcji i ich wspólne konsekwencje (L5)

Dane wejściowe dotyczą surowego symbolu, potencjału dubletu, domknięcia
dwóch dróg fazowych i zewnętrznych parametrów EYMH. Współczynniki Wilsona
i dubletu, liczby całkowite oraz rozwiązanie równań anomalii nie są danymi.

Wybieramy drogę `Kolor.C` w niezależnym czynniku SU(3). Wartości `s`
(minimum w zmiennej `normSq`) i `v` (skala pola dołączonego) są niezależne.
W sektorze EYMH dopuszczamy granicę BPS `lam = 0` i wyłączenie grawitacji `αG = 0`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_SeedSelectionHypotheses

open SeedCore.L0_Seed (SeedPair normSq rot)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (Sites LinkArray gridLink fourierPhase_eq)
open SeedCore.L3_LinkTransport (linkMismatchCost)
open SeedCore.L3_LatticeNonAbelian (NonAbelianLinks)
open SeedCore.L5_THooftProjectionAndDirac1D (tHooftInner)
open SeedCore.L5_BargmannChargeAndTwistedJR (bargmannMonopoleCharge)
open SeedCore.L4_DiracMaxwellBridge (DiracField diracH diracInner)
open SeedCore.L4_ClockDiracWilson
open SeedCore.L0_SpinorLorentz (Mat2)
open SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracKramersAndWilsonSelection
open SeedCore.L5_HiggsSelectionAndDerrickScale
open SeedCore.L5_DiracQuantizationAndColorCenter
open SeedCore.L5_SU3YangMillsDynamics (IsSU3Mat)
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BlochHiggsJackiwRebbi (blochHiggs)
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Reprezentant sfery o kwadracie normy `s ≥ 0`. -/
def shell (s : ℝ) : SeedPair := Higgs.pole (Real.sqrt s)

/-- Realizacja każdej nieujemnej wartości zmiennej radialnej. -/
theorem norm_shell {s : ℝ} (hs : 0 ≤ s) : normSq (shell s) = s := by
  simp [shell, Higgs.pole, normSq, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs]

/-- Minimalne dane testów. W teście Wilsona wystarczy jeden koniec osi.
Minimum jest ścisłe między sferami, bez ustalania zera energii.
Oba testy fazowe dotyczą tylko końca drogi po jednym obrocie. -/
structure SeedSelectionHypotheses where
  wc : ℝ
  wa : Wilson.Mom
  wb : Wilson.Mom
  zero : Wilson.nearest wc wa wb 0 = 0
  even : ∀ p, Wilson.nearest wc wa wb (-p) = Wilson.nearest wc wa wb p
  isotropic : ∀ i j, Wilson.nearest wc wa wb (Wilson.axis i Real.pi) =
    Wilson.nearest wc wa wb (Wilson.axis j Real.pi)
  corner : ∀ m : ℝ, 0 ≤ m → m + Wilson.nearest wc wa wb (Wilson.axis 0 Real.pi) ≠ 0
  V : SeedPair → ℝ
  s : ℝ
  s_pos : 0 < s
  invariant : Higgs.Invariant V
  degree : ∃ a d b e c : ℝ, ∀ t : ℝ, V (Higgs.pole t) = a*t^4 + d*t^3 + b*t^2 + e*t + c
  minimum : ∀ u, normSq u ≠ s → V (shell s) < V u
  q : ℝ
  g₀ : ℝ
  ℏ : ℝ
  g_ne : g₀ ≠ 0
  hbar_ne : ℏ ≠ 0
  phase : Ladunek.phase (2*q*g₀/ℏ) (2*Real.pi) = 1
  y : ℝ
  color : Kolor.colored (y - 1/2) (2*Real.pi) = 1
  αG : ℝ
  v : ℝ
  lam : ℝ
  grav : 0 ≤ αG
  scale : 0 < v
  coupling : 0 ≤ lam

/-! ## Wilson — od jednego końca osi do wszystkich mas i pędów -/

/-- W klasie `nearest` porównanie trzech par próbek eliminuje części sinusowe. -/
theorem sine_coefficients (c : ℝ) (a b : Wilson.Mom)
    (ht : ∀ i, Wilson.nearest c a b (Wilson.axis i (-(Real.pi/2))) =
      Wilson.nearest c a b (Wilson.axis i (Real.pi/2))) : b = fun _ => 0 := by
  funext i
  have h := ht i
  rw [Wilson.axisFormula, Wilson.axisFormula, Real.cos_neg, Real.sin_neg,
    Real.sin_pi_div_two] at h
  linarith

/-- Skończony test parzystości jest równoważny globalnemu. -/
theorem parity_samples (c : ℝ) (a b : Wilson.Mom) :
    (∀ p, Wilson.nearest c a b (-p) = Wilson.nearest c a b p) ↔
    ∀ i, Wilson.nearest c a b (Wilson.axis i (-(Real.pi/2))) =
      Wilson.nearest c a b (Wilson.axis i (Real.pi/2)) := by
  constructor
  · intro h i
    have hneg : -Wilson.axis i (Real.pi/2) = Wilson.axis i (-(Real.pi/2)) := by
      funext j
      by_cases hj : j = i <;> simp [Wilson.axis, hj]
    rw [← hneg, h]
  · intro ht p
    rw [sine_coefficients c a b ht]
    simp [Wilson.nearest]

/-- Na końcu osi część kinetyczna znika. Wykluczenie zera masy efektywnej
w tym punkcie dla wszystkich `m ≥ 0` równoważy pełny warunek L4. -/
theorem corner_iff_noExtra (r : ℝ) :
    (∀ m : ℝ, 0 ≤ m → m + r * Wilson.W (Wilson.axis 0 Real.pi) ≠ 0) ↔
      Wilson.NoExtra r := by
  rw [Wilson.sign, Wilson.axisW]
  constructor
  · intro h
    by_contra! hr
    exact h (-2*r) (by linarith) (by ring)
  · intro hr m hm
    exact (by positivity : 0 < m + r * 2).ne'

/-- Przy jednej masie zerowej oba znaki niezerowego `r` usuwają podwajacze. -/
theorem massless_iff (r : ℝ) :
    (∀ p : Wilson.Mom, diracWilsonDispersionSq 0 r p = 0 ↔
      ∀ i, Real.cos (p i) = 1) ↔ r ≠ 0 := by
  constructor
  · rintro h rfl
    have hs (i : Fin 3) : Real.sin (Wilson.axis 0 Real.pi i) = 0 := by
      by_cases hi : i = 0 <;> simp [Wilson.axis, hi]
    have hz : diracWilsonDispersionSq 0 0 (Wilson.axis 0 Real.pi) = 0 := by
      simp [diracWilsonDispersionSq, wilsonEffMass, hs]
    have hh := (h _).mp hz 0
    norm_num [Wilson.axis] at hh
  · intro hr p
    have hp := (Wilson.sign |r|).mpr (abs_pos.mpr hr) 0 le_rfl p
    rw [show diracWilsonDispersionSq 0 |r| p = diracWilsonDispersionSq 0 r p by
      rcases le_total 0 r with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Wilson.massless_sign_blind]] at hp
    simpa only [true_and] using hp

namespace SeedSelectionHypotheses

variable (S : SeedSelectionHypotheses)

/-- Mierzony współczynnik Wilsona, bez wyboru jego znaku. -/
def r : ℝ := Wilson.nearest S.wc S.wa S.wb (Wilson.axis 0 Real.pi) / 2

/-- Symetrie wyznaczają cały symbol z jednej wartości. -/
theorem symbol (p : Wilson.Mom) : Wilson.nearest S.wc S.wa S.wb p = S.r * Wilson.W p := by
  obtain ⟨r₀, hr, _⟩ := Wilson.classify S.wc S.wa S.wb S.zero S.even S.isotropic
  rw [hr, r, hr, Wilson.axisW]
  ring

/-- Wniosek z surowego testu jednego końca osi. -/
theorem noExtra : Wilson.NoExtra S.r := by
  apply (corner_iff_noExtra S.r).mp
  rw [← S.symbol]
  exact S.corner

/-- Znak jest wymuszony po narzuceniu testu dla wszystkich nieujemnych mas. -/
theorem r_pos : 0 < S.r := (Wilson.sign S.r).mp S.noExtra

/-- Odzyskanie także surowych współczynników symbolu. -/
theorem coefficients :
    S.wc = 3*S.r ∧ S.wa = (fun _ => -S.r) ∧ S.wb = (fun _ => 0) := by
  have ha (i : Fin 3) : S.wa i = -S.r := by
    have h := S.symbol (Wilson.axis i Real.pi)
    rw [Wilson.axisFormula, S.zero, Real.cos_pi, Real.sin_pi, Wilson.axisW] at h
    linarith
  have hb := sine_coefficients S.wc S.wa S.wb ((parity_samples _ _ _).mp S.even)
  refine ⟨?_, funext ha, hb⟩
  have h := S.zero
  simp [Wilson.nearest, ha] at h
  linarith

end SeedSelectionHypotheses

/-! ## Higgs — klasyfikacja z dowolnym poziomem zerowym energii -/

/-- Po ustaleniu niezmienniczości i stopnia wystarczą trzy próbki o
kwadratach promienia `0, s, 2s`. Równość wartości skrajnych wyznacza oś
symetrii, a obniżenie środka wymusza ścisłe minimum na całej półosi. -/
theorem radial_samples (V : SeedPair → ℝ) (s : ℝ) (hs : 0 < s) (hinv : Higgs.Invariant V)
    (hdeg : ∃ a d b e c : ℝ, ∀ t : ℝ, V (Higgs.pole t) = a*t^4 + d*t^3 + b*t^2 + e*t + c) :
    (∀ u, normSq u ≠ s → V (shell s) < V u) ↔
    V (shell (2*s)) = V (shell 0) ∧ V (shell s) < V (shell 0) := by
  obtain ⟨a, d, b, e, c, ht⟩ := hdeg
  have hp := Higgs.polynomial V hinv a d b e c ht
  have hv (x : ℝ) (hx : 0 ≤ x) : V (shell x) = Higgs.P a b c x := by rw [hp, norm_shell hx]
  rw [hv (2*s) (by positivity), hv 0 le_rfl, hv s hs.le]
  constructor
  · intro h
    have hmin (x : ℝ) (hx : 0 ≤ x) (hne : x ≠ s) : Higgs.P a b c s < Higgs.P a b c x := by
      rw [← hv x hx]
      exact h (shell x) (by rwa [norm_shell hx])
    obtain ⟨_, he⟩ := Higgs.classify a b c s hs hmin
    exact ⟨by linarith [he 0, he (2*s)], hmin 0 le_rfl hs.ne⟩
  · rintro ⟨he, hlt⟩ u hne
    have hlin : 2*a*s+b = 0 := by
      apply (mul_eq_zero.mp (show s * (2*a*s+b) = 0 by unfold Higgs.P at he; linarith)).resolve_left
      exact hs.ne'
    have hsq (x : ℝ) : Higgs.P a b c x - Higgs.P a b c s = a*(x-s)^2 := by
      unfold Higgs.P
      linear_combination (x-s)*hlin
    have hpos := sub_pos.mpr hlt
    rw [hsq] at hpos
    have ha := pos_of_mul_pos_left hpos (sq_nonneg _)
    rw [hp, ← sub_pos, hsq]
    exact mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

namespace SeedSelectionHypotheses

variable (S : SeedSelectionHypotheses)

/-- Rzeczywista wartość minimum, dopuszczalna jest dowolna stała addytywna. -/
def Vmin : ℝ := S.V (shell S.s)

/-- Współczynnik odzyskany przez przesunięcie kwadratu promienia o jeden. -/
def κ : ℝ := S.V (shell (S.s+1)) - S.Vmin

/-- Niezmienniczość usuwa wyrazy nieparzyste. Ścisłe minimum na sferze
wymusza stopień dokładnie cztery i dodatnią krzywiznę radialną. -/
theorem quartic : 0 < S.κ ∧ ∀ u, S.V u - S.Vmin = S.κ * (normSq u - S.s)^2 := by
  obtain ⟨a, d, b, e, c, ht⟩ := S.degree
  have hp := Higgs.polynomial S.V S.invariant a d b e c ht
  have hmin (x : ℝ) (hx : 0 ≤ x) (hne : x ≠ S.s) : Higgs.P a b c S.s < Higgs.P a b c x := by
    have hh := S.minimum (shell x) (by rwa [norm_shell hx])
    rwa [hp, hp, norm_shell S.s_pos.le, norm_shell hx] at hh
  obtain ⟨ha, hsq⟩ := Higgs.classify a b c S.s S.s_pos hmin
  have hform (u : SeedPair) : S.V u - S.Vmin = a * (normSq u - S.s)^2 := by
    rw [Vmin, hp, hp, norm_shell S.s_pos.le, hsq]
  have hk : S.κ = a := by
    rw [κ, hform, norm_shell (by linarith [S.s_pos])]
    ring
  rw [hk]
  exact ⟨ha, hform⟩

/-- Zera znormalizowanego potencjału dubletu to dokładnie jedna sfera. -/
theorem vacuum (u : SeedPair) : S.V u - S.Vmin = 0 ↔ normSq u = S.s := by
  rw [S.quartic.2]
  simp [S.quartic.1.ne', sub_eq_zero]

/-- Potencjał w reprezentacji dołączonej z rzeczywistym śladem macierzy Blocha. -/
def adj (u : SeedPair) : ℝ :=
  (S.lam / 4) * ((1/2:ℝ) * (Matrix.trace (blochHiggs u * blochHiggs u)).re - S.v^2)^2

/-- Na osi dubletu otrzymujemy stopień osiem, o ile `lam ≠ 0`. -/
theorem adj_axis (t : ℝ) : S.adj (Higgs.pole t) = S.lam / 4 * (t^4 - S.v^2)^2 := by
  rw [adj, Higgs.adjoint]
  simp only [Higgs.pole, normSq, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- W granicy BPS każdy dublet zeruje potencjał dołączony. -/
theorem adj_vacuum (u : SeedPair) : S.adj u = 0 ↔ S.lam = 0 ∨ normSq u = S.v := by
  have hn : 0 ≤ normSq u := by unfold normSq; positivity
  have hplus : normSq u + S.v ≠ 0 := (add_pos_of_nonneg_of_pos hn S.scale).ne'
  rw [adj, Higgs.adjoint, sq_sub_sq]
  simp [hplus, sub_eq_zero]

/-- Dokładne kryterium zgodności zbiorów próżni obu reprezentacji. -/
theorem same_vacua :
    (∀ u, S.V u - S.Vmin = 0 ↔ S.adj u = 0) ↔ 0 < S.lam ∧ S.s = S.v := by
  constructor
  · intro h
    have hv := h (shell S.v)
    rw [S.vacuum, S.adj_vacuum, norm_shell S.scale.le] at hv
    refine ⟨S.coupling.lt_of_ne ?_, (hv.mpr (Or.inr rfl)).symm⟩
    intro he
    have hz := h (shell 0)
    rw [S.vacuum, S.adj_vacuum, norm_shell le_rfl] at hz
    exact S.s_pos.ne (hz.mpr (Or.inl he.symm))
  · rintro ⟨hl, hs⟩ u
    rw [S.vacuum, S.adj_vacuum, hs, or_iff_right hl.ne']

/-- Przy uzgodnionych próżniach stosunek potencjałów zależy od pola.
Tożsamość bez dzielenia obowiązuje również na sferze minimum. -/
theorem adj_factor (hs : S.s = S.v) (u : SeedPair) :
    4*S.κ * S.adj u = S.lam * (normSq u + S.v)^2 * (S.V u - S.Vmin) := by
  rw [adj, Higgs.adjoint, S.quartic.2, hs]
  ring

/-- Żadne parametry dopuszczone przez pakiet nie utożsamiają tych potencjałów
po odjęciu minimum dubletu. -/
theorem distinct_potentials : ¬ ∀ u, S.V u - S.Vmin = S.adj u := by
  intro he
  obtain ⟨hl, hs⟩ := S.same_vacua.mp (fun u => by rw [he])
  have eq (x : ℝ) (hx : 0 ≤ x) (hne : x ≠ S.v) : 4*S.κ = S.lam * (x + S.v)^2 := by
    have h := S.adj_factor hs (shell x)
    rw [← he, norm_shell hx] at h
    exact mul_right_cancel₀ (mt (S.vacuum _).mp (by rwa [hs, norm_shell hx])) h
  have h0 := eq 0 le_rfl S.scale.ne
  have h2 := eq (2*S.v) (by linarith [S.scale]) (by linarith [S.scale])
  linarith [mul_pos hl (sq_pos_of_pos S.scale)]

end SeedSelectionHypotheses

/-! ## Faza Diraca i niezależny czynnik SU(3) -/

/-- Droga użyta w teście jest ciągła w SU(3) i kończy się
w nietrywialnym elemencie centralnym rzędu trzy. -/
theorem center_path :
    Continuous Kolor.C ∧ (∀ t, IsSU3Mat (Kolor.C t)) ∧ Kolor.C 0 = 1 ∧
    Kolor.C (2*Real.pi) = Kolor.ζ • (1 : Kolor.M3) ∧ Kolor.ζ^3 = 1 ∧ Kolor.ζ ≠ 1 :=
  ⟨Kolor.path_cont, Kolor.isColor, Kolor.unit, Kolor.central_end, Kolor.order⟩

/-- Test w jednym punkcie macierzowym i test na wszystkich regularnych
kostkach z definicji `ColorProbe` są równoważne. -/
theorem color_endpoint (w : ℝ) :
    Kolor.colored w (2*Real.pi) = 1 ↔ Kolor.ColorProbe w := by
  rw [Kolor.colored, Kolor.central_end, smul_smul, Kolor.ζ, Kolor.freq,
    Kolor.all_colours, ← Kolor.endpoint]
  constructor
  · intro h
    simpa using congrArg (fun A : Kolor.M3 => A 0 0) h
  · intro h
    rw [h, one_smul]

/-- W pojedynczej kostce o ładunku całkowitym `m` faza skalarna trypletu
domyka się bez koloru dokładnie wtedy, gdy `m` jest wielokrotnością trzech. -/
theorem bare_on_cell (w : ℝ) (hw : Kolor.ColorProbe w) (m : ℤ) :
    Ladunek.Good (w * (m:ℝ)) ↔ (3:ℤ) ∣ m := by
  obtain ⟨z, hz⟩ := (Kolor.all_colours w).mp hw
  rw [Ladunek.quantize, show w = (z:ℝ) - 1/3 by linarith]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨z*m-k, ?_⟩
    exact_mod_cast (show (m:ℝ) = 3*((z:ℝ)*m - k) by linarith)
  · rintro ⟨k, rfl⟩
    exact ⟨3*z*k-k, by push_cast; ring⟩

/-- Żadna waga zgodna z wybraną drogą trypletu nie działa jako singlet. -/
theorem color_not_scalar (w : ℝ) (hw : Kolor.ColorProbe w) : ¬ Monopol.Probe w := by
  intro h
  have he := (Ladunek.quantize w).mpr ((Monopol.all_probes w).mp h)
  have ht := (bare_on_cell w hw 1).mp (by simpa using he)
  omega

/-- Różnica wag dwóch trypletów jest wagą dozwoloną dla singletu. -/
theorem singlet_of_triplets (y w : ℝ)
    (hu : Kolor.ColorProbe ((y + 1/2)*w)) (hd : Kolor.ColorProbe ((y - 1/2)*w)) :
    Monopol.Probe w := by
  obtain ⟨i, hi⟩ := (Kolor.all_colours _).mp hu
  obtain ⟨j, hj⟩ := (Kolor.all_colours _).mp hd
  exact (Monopol.all_probes w).mpr ⟨i-j, by push_cast; linarith⟩

namespace SeedSelectionHypotheses

variable (S : SeedSelectionHypotheses)

/-- Domknięcie jednej fazy daje okresowość, test wszystkich regularnych
konfiguracji monopola na `torus3` i jednoznaczny indeks na kracie Diraca. -/
theorem dirac :
    Ladunek.Good (2*S.q*S.g₀/S.ℏ) ∧ Monopol.Probe (2*S.q*S.g₀/S.ℏ) ∧
    ∃! z : ℤ, S.q = (z:ℝ)*S.ℏ/(2*S.g₀) := by
  have hz := (Kolor.endpoint _).mp S.phase
  have hprobe := (Monopol.all_probes _).mpr hz
  obtain ⟨z, he⟩ := (Monopol.probe_lattice S.q S.g₀ S.ℏ S.g_ne S.hbar_ne).mp hprobe
  refine ⟨(Ladunek.quantize _).mpr hz, hprobe, z, he, ?_⟩
  intro k hk
  have h := hk.symm.trans he
  field_simp [S.g_ne, S.hbar_ne] at h
  exact_mod_cast h

/-- Sam warunek końcowy ustala hiperładunek tylko modulo liczby całkowite. -/
theorem hypercharge : ∃! k : ℤ, S.y = 1/6 + (k:ℝ) := by
  obtain ⟨k, hk⟩ := (Kolor.all_colours _).mp ((color_endpoint _).mp S.color)
  refine ⟨k, by linarith, fun j hj => ?_⟩
  exact_mod_cast (show (j:ℝ) = k by linarith)

/-- Wybór reprezentanta w przedziale podstawowym jest w tej rodzinie
równoważny warunkowi mieszanemu. Równanie sześcienne wynika z mieszanego. -/
theorem normalization :
    (0 ≤ S.y ∧ S.y < 1 ↔ S.y = 1/6) ∧
    (Ladunek.mixed 3 S.y = 0 ↔ S.y = 1/6) ∧
    (Ladunek.mixed 3 S.y = 0 → Ladunek.cubic 3 S.y = 0) := by
  have hc : Ladunek.mixed 3 S.y = 0 → Ladunek.cubic 3 S.y = 0 := by
    intro hm
    rw [Ladunek.dependence, hm, mul_zero]
  have ha := Ladunek.anomaly 3 S.y (by norm_num)
  norm_num at ha
  refine ⟨?_, ⟨fun hm => ha.mp ⟨hm, hc hm⟩, fun h => (ha.mpr h).1⟩, hc⟩
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨k, hk, _⟩ := S.hypercharge
    have hu : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
    have hl : -1 < k := by exact_mod_cast (show -1 < (k:ℝ) by linarith)
    rw [hk, show k = 0 by omega, Int.cast_zero, add_zero]
  · intro h
    norm_num [h]

/-- Przy jednoczesnym skalowaniu obu trypletów przez `w` dokładny warunek
jest ostrzejszy niż całkowitość Diraca. Używamy tej samej drogi `C t`,
bez przeskalowania jej parametru wraz z wagą. -/
theorem scaled_colors (w : ℝ) :
    (Kolor.ColorProbe ((S.y + 1/2)*w) ∧ Kolor.ColorProbe ((S.y - 1/2)*w)) ↔
      ∃ k : ℤ, w = 1 + 3*(k:ℝ) := by
  obtain ⟨j, hj, _⟩ := S.hypercharge
  constructor
  · rintro ⟨hu, hd⟩
    obtain ⟨z, hz⟩ := (Monopol.all_probes _).mp (singlet_of_triplets _ _ hu hd)
    obtain ⟨l, hl⟩ := (Kolor.all_colours _).mp hd
    rw [hj, hz] at hl
    exact ⟨j*z-l, by rw [hz]; push_cast; linarith⟩
  · rintro ⟨k, rfl⟩
    rw [hj, Kolor.all_colours, Kolor.all_colours]
    exact ⟨⟨1+2*k+j*(1+3*k), by push_cast; ring⟩, ⟨j*(1+3*k)-k, by push_cast; ring⟩⟩

/-- Zgodność całego multipletu i konieczność czynnika koloru dla obu wag. -/
theorem multiplet :
    Kolor.ColorProbe (S.y + 1/2) ∧ Kolor.ColorProbe (S.y - 1/2) ∧
    Monopol.Probe (-1) ∧ ¬ Monopol.Probe (S.y + 1/2) ∧ ¬ Monopol.Probe (S.y - 1/2) := by
  have h := (S.scaled_colors 1).mpr ⟨0, by norm_num⟩
  rw [mul_one, mul_one] at h
  exact ⟨h.1, h.2, (Monopol.all_probes _).mpr ⟨-1, by norm_num⟩,
    color_not_scalar _ h.1, color_not_scalar _ h.2⟩

end SeedSelectionHypotheses

/-- Wspólny test dla pojedynczej kostki o ładunku `B`. Obie wagi
trypletów dzielą ten sam indeks magnetyczny co sonda Diraca. -/
def CellPhases (S : SeedSelectionHypotheses) (B : ℝ) : Prop :=
  ∃ m : ℤ, B = m ∧ Ladunek.Good (2*S.q*(S.g₀*B)/S.ℏ) ∧
    Function.Periodic (fun t => Kolor.colored (S.y + 1/2) (B*t)) (2*Real.pi) ∧
    Function.Periodic (fun t => Kolor.colored (S.y - 1/2) (B*t)) (2*Real.pi) ∧
    (Ladunek.Good ((S.y + 1/2)*B) ↔ (3:ℤ) ∣ m) ∧
    (Ladunek.Good ((S.y - 1/2)*B) ↔ (3:ℤ) ∣ m)

/-- Przeniesienie obu testów z `torus3` na każdą regularną kratę.
Wystarcza niezerowość iloczynów ’t Hoofta, bez dodatkowych warunków normy. -/
theorem SeedSelectionHypotheses.lattice_phases (S : SeedSelectionHypotheses)
    {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (he : ∀ a x, tHooftInner U u a x ≠ 0) (x : Sites n) :
    CellPhases S (bargmannMonopoleCharge U u x) := by
  obtain ⟨m, hm, hp⟩ := Ladunek.with_monopole U u he x S.q S.g₀ S.ℏ
  obtain ⟨z, hz⟩ := (Monopol.all_probes _).mp S.dirac.2.1
  obtain ⟨hu, hd, _⟩ := S.multiplet
  have periodic (w : ℝ) (hw : Kolor.ColorProbe w) :
      Function.Periodic (fun t => Kolor.colored w (bargmannMonopoleCharge U u x * t)) (2*Real.pi) := by
    intro t
    dsimp only
    rw [hm, mul_add]
    exact ((Kolor.criterion w).mpr ((Kolor.all_colours w).mp hw)).int_mul m _
  refine ⟨m, hm, hp.mpr ⟨z*m, by rw [hz]; push_cast; rfl⟩, periodic _ hu, periodic _ hd, ?_, ?_⟩
  · rw [hm]
    exact bare_on_cell _ hu m
  · rw [hm]
    exact bare_on_cell _ hd m

/-! ## Powiązanie z operatorami i jednostkami 31B -/

namespace SeedSelectionHypotheses

variable (S : SeedSelectionHypotheses)

/-- Dla zmierzonego `r` i ładunku sondy `q` znak wkładu Wilsona da się
odczytać na dowolnej kracie, jeśli suma kosztów jest dodatnia. -/
theorem operator_cost {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
    (m : ℝ) (A : LinkArray n) (Ψ : DiracField n)
    (hc : 0 < wilsonLinkCost S.q A (fun x => (Ψ x).1) +
      wilsonLinkCost S.q A (fun x => (Ψ x).2)) :
    0 < (∑ x : Sites n, diracInner (chiralSwap (Ψ x))
      (diracWilsonH m S.r S.q A Ψ x - diracH m S.q A Ψ x)).re :=
  (Wilson.measured_cost m S.r S.q A Ψ hc).mpr S.noExtra

/-- Konkretny odczyt `r` z operatora dla każdej niezerowo naładowanej sondy.
Stałe łącza o fazie `-1` i jedna stała składowa dają sygnał `6r` na węzeł. -/
theorem calibrated_signal (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (m : ℝ) (hq : S.q ≠ 0) :
    let A : LinkArray n := fun _ _ => Real.pi / S.q
    let Ψ : DiracField n := fun _ => ((1,0),(0,0))
    let signal := (∑ x : Sites n, diracInner (chiralSwap (Ψ x))
      (diracWilsonH m S.r S.q A Ψ x - diracH m S.q A Ψ x)).re
    signal = 6*S.r*(Fintype.card (Sites n):ℝ) ∧ 0 < signal := by
  intro A Ψ signal
  have hU (i : Fin 3) (x : Sites n) : gridLink S.q A i x = -1 := by
    change SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.fourierPhase
      (S.q * (Real.pi / S.q)) = -1
    rw [mul_div_cancel₀ _ hq, fourierPhase_eq]
    simp [rot]
  have hc : wilsonLinkCost S.q A (fun x => (Ψ x).1) +
      wilsonLinkCost S.q A (fun x => (Ψ x).2) = 12*(Fintype.card (Sites n):ℝ) := by
    norm_num [wilsonLinkCost, linkMismatchCost, Ψ, hU]
    ring
  constructor
  · unfold signal
    rw [diracWilsonH_scalar_wilson_part_eq_linkCost, Complex.ofReal_re, hc]
    ring
  · apply S.operator_cost
    rw [hc]
    have hn : 0 < Fintype.card (Sites n) := Fintype.card_pos
    positivity

/-- Dla fizycznego ładunku odniesienia `Q` oba tryplety wybierają
dokładnie jedną klasę modulo trzy na kracie Diraca. -/
theorem charge_class (Q : ℝ) :
    (Kolor.ColorProbe (2*((S.y + 1/2)*Q)*S.g₀/S.ℏ) ∧
     Kolor.ColorProbe (2*((S.y - 1/2)*Q)*S.g₀/S.ℏ)) ↔
      ∃ k : ℤ, Q = (1 + 3*(k:ℝ))*S.ℏ/(2*S.g₀) := by
  have hw (a : ℝ) : 2*(a*Q)*S.g₀/S.ℏ = a*(2*Q*S.g₀/S.ℏ) := by ring
  rw [hw, hw, S.scaled_colors]
  refine exists_congr fun k => ?_
  constructor <;> intro he <;> field_simp [S.g_ne, S.hbar_ne] at he ⊢ <;> linarith

/-- Szósta różnica centralna zeruje wszystkie składniki stopnia co najwyżej
cztery, lecz wykrywa niezerowy wyraz ósmego stopnia potencjału dołączonego. -/
theorem adj_degree :
    (∃ a d b e c : ℝ, ∀ t : ℝ, S.adj (Higgs.pole t) = a*t^4 + d*t^3 + b*t^2 + e*t + c) ↔
      S.lam = 0 := by
  constructor
  · rintro ⟨a, d, b, e, c, h⟩
    simp only [S.adj_axis] at h
    have hz : 2520*S.lam = 0 := by
      linear_combination h (-3) - 6*h (-2) + 15*h (-1) - 20*h 0 + 15*h 1 - 6*h 2 + h 3
    linarith
  · intro hl
    exact ⟨0, 0, 0, 0, 0, fun t => by simp [S.adj_axis, hl]⟩

/-- W niepłaskim potencjale dołączonym wybrana próżnia daje kierunek
bezmasowy i masę poprzeczną o skali wyznaczonej przez `v`. -/
theorem vacuum_spectrum {u : SeedPair} (hl : 0 < S.lam) (hu : S.adj u = 0)
    {A : Mat2} (hA : IsSu2Alg A) :
    (ggMassSq (blochHiggs u) A = 0 ↔ ∃ c : ℝ, A = (c:ℂ) • blochHiggs u) ∧
    ((Matrix.trace (A * blochHiggs u)).re = 0 →
      ggMassSq (blochHiggs u) A = 2*S.v^2*(Matrix.trace (A*A)).re ∧
      (A ≠ 0 → 0 < ggMassSq (blochHiggs u) A)) := by
  have hv := ((S.adj_vacuum u).mp hu).resolve_left hl.ne'
  have hn : normSq u ≠ 0 := hv.trans_ne S.scale.ne'
  refine ⟨ggMassSq_eq_zero_iff_parallel hn hA, fun ho => ?_⟩
  rw [← hv]
  exact ggMassSq_W_bosons_pos hn hA ho

/-- Normalizacja BFM. Dzielimy przez `v⁴` i podstawiamy `normSq u = v*h`. -/
theorem adj_bfm {u : SeedPair} {h : ℝ} (hu : normSq u = S.v*h) :
    S.adj u / S.v^4 = S.lam/4 * (h^2 - 1)^2 := by
  rw [adj, blochHiggs_higgsPotential_eq_bfm S.lam S.v h hu]
  field_simp [S.scale.ne']

/-- Dokładny przyrost prawej strony równania masy po włączeniu potencjału,
przy ustalonych wartościach pól i ich pochodnych. -/
theorem mass_gap {u : SeedPair} {h : ℝ} (hu : normSq u = S.v*h) (ρ N w wp hp : ℝ) :
    bfmMassDeriv S.αG S.lam ρ N w wp h hp - bfmMassDeriv S.αG 0 ρ N w wp h hp =
      S.αG * ρ^2 * (S.adj u / S.v^4) := by
  rw [S.adj_bfm hu]
  unfold bfmMassDeriv
  ring

/-- Przy nieujemnym `N` obie prawe strony BFM są nieujemne dla `ρ > 0`. -/
theorem bfm_signs {ρ N : ℝ} (hρ : 0 < ρ) (hN : 0 ≤ N) (w wp h hp : ℝ) :
    0 ≤ bfmMassDeriv S.αG S.lam ρ N w wp h hp ∧ 0 ≤ bfmLogADeriv S.αG ρ wp hp :=
  ⟨bfmMassDeriv_nonneg S.grav S.coupling hN w wp h hp,
    bfmLogADeriv_nonneg S.grav hρ wp hp⟩

/-- Pełne kryterium zera prawej strony równania masy poza początkiem.
Warunek `N = 0` może wyzerować tylko wkład pochodnych. -/
theorem mass_zero {ρ N : ℝ} (hρ : 0 < ρ) (hN : 0 ≤ N) (w wp h hp : ℝ) :
    bfmMassDeriv S.αG S.lam ρ N w wp h hp = 0 ↔
    S.αG = 0 ∨ S.lam = 0 ∧ w^2 = 1 ∧ h = 0 ∧ (N = 0 ∨ wp = 0 ∧ hp = 0) := by
  have hl := S.coupling
  have hd : 0 ≤ N * (wp^2 + (1/2:ℝ) * ρ^2 * hp^2) := by positivity
  have hw : 0 ≤ (w^2-1)^2 / (2 * ρ^2) := by positivity
  have hi : 0 ≤ w^2 * h^2 := by positivity
  have hv : 0 ≤ S.lam / 4 * ρ^2 * (h^2-1)^2 := by positivity
  rw [bfmMassDeriv, mul_eq_zero,
    add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg hd hw) hi) hv,
    add_eq_zero_iff_of_nonneg (add_nonneg hd hw) hi,
    add_eq_zero_iff_of_nonneg hd hw, mul_eq_zero,
    add_eq_zero_iff_of_nonneg (sq_nonneg wp) (by positivity)]
  simp [hρ.ne', sub_eq_zero]
  constructor
  · rintro (hg | ⟨⟨⟨hkin, hmag⟩, hint⟩, hpot⟩)
    · exact Or.inl hg
    have hw0 : w ≠ 0 := by intro he; norm_num [he] at hmag
    have hh := hint.resolve_left hw0
    exact Or.inr ⟨hpot.resolve_right (by norm_num [hh]), hmag, hh, hkin⟩
  · rintro (hg | ⟨hlam, hmag, hh, hkin⟩)
    · exact Or.inl hg
    exact Or.inr ⟨⟨⟨hkin, hmag⟩, Or.inr hh⟩, Or.inl hlam⟩

/-- Dodatnie `αG` i `lam` są konieczne i wystarczające dla ścisłej
dodatniości gęstości przy wszystkich polach, także dla `N = 0`. -/
theorem mass_positive_iff :
    (∀ ρ N w wp h hp : ℝ, 0 < ρ → 0 ≤ N → 0 < bfmMassDeriv S.αG S.lam ρ N w wp h hp) ↔
      0 < S.αG ∧ 0 < S.lam := by
  constructor
  · intro h
    have ht := (h 1 1 1 0 0 0 (by norm_num) (by norm_num)).ne'
    rw [ne_eq, S.mass_zero (by norm_num) (by norm_num)] at ht
    norm_num at ht
    exact ⟨lt_of_le_of_ne S.grav (Ne.symm ht.1), lt_of_le_of_ne S.coupling (Ne.symm ht.2)⟩
  · rintro ⟨hg, hl⟩ ρ N w wp h hp hρ hN
    refine ((S.bfm_signs hρ hN w wp h hp).1).lt_of_ne (Ne.symm ?_)
    rw [ne_eq, S.mass_zero hρ hN]
    exact not_or.mpr ⟨hg.ne', fun hz => hl.ne' hz.1⟩

/-- Każde rozwiązanie równania masy rośnie ściśle na przedziale
`0 ≤ a < b` przy dodatnich sprzężeniach. Nie zakładamy dodatniości masy
początkowej ani istnienia punktu poza próżnią potencjału. -/
theorem mass_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hg : 0 < S.αG) (hl : 0 < S.lam)
    {μ N w wp h hp : ℝ → ℝ} (hN : ∀ t ∈ Set.Icc a b, 0 ≤ N t)
    (hμ : ∀ t ∈ Set.Icc a b,
      HasDerivAt μ (bfmMassDeriv S.αG S.lam t (N t) (w t) (wp t) (h t) (hp t)) t) :
    μ a < μ b := by
  let ρ := (a+b)/2
  have hρ : ρ ∈ Set.Ioo a b := by constructor <;> dsimp [ρ] <;> linarith
  have hp0 := S.mass_positive_iff.mpr ⟨hg, hl⟩ ρ (N ρ) (w ρ) (wp ρ) (h ρ) (hp ρ)
    (ha.trans_lt hρ.1) (hN ρ ⟨hρ.1.le, hρ.2.le⟩)
  exact sub_pos.mp (bfmMass_pos_of_pos_point (μ := fun t => μ t - μ a)
    S.grav S.coupling hρ hN (fun t ht => (hμ t ht).sub_const (μ a))
    (by simp) hp0)

end SeedSelectionHypotheses

/-! ## Wszystkie realizacje i niezależność parametrów -/

/-- Współrzędne rodziny świadków. `offset` jest swobodnym poziomem energii,
`z` indeksem Diraca, a `k` przesunięciem hiperładunku. -/
structure SelectionParameters where
  r : ℝ
  κ : ℝ
  s : ℝ
  offset : ℝ
  z : ℤ
  g₀ : ℝ
  ℏ : ℝ
  k : ℤ
  αG : ℝ
  v : ℝ
  lam : ℝ
  hr : 0 < r
  hκ : 0 < κ
  hs : 0 < s
  hg : g₀ ≠ 0
  hh : ℏ ≠ 0
  hα : 0 ≤ αG
  hv : 0 < v
  hl : 0 ≤ lam

/-- Równość danych wystarcza do równości pakietów, niezależnie od dowodów. -/
theorem SeedSelectionHypotheses.ext {S T : SeedSelectionHypotheses}
    (hc : S.wc = T.wc) (ha : S.wa = T.wa) (hb : S.wb = T.wb) (hV : S.V = T.V)
    (hs : S.s = T.s) (hq : S.q = T.q) (hg : S.g₀ = T.g₀) (hh : S.ℏ = T.ℏ)
    (hy : S.y = T.y) (hα : S.αG = T.αG) (hv : S.v = T.v) (hl : S.lam = T.lam) :
    S = T := by
  cases S
  cases T
  congr 1

namespace SelectionParameters

variable (P : SelectionParameters)

/-- Współczynniki kosinusów są przeciwne do parametru Wilsona. -/
theorem raw_symbol (p : Wilson.Mom) :
    Wilson.nearest (3*P.r) (fun _ => -P.r) (fun _ => 0) p = P.r * Wilson.W p := by
  simp only [Wilson.nearest, Wilson.W, Fin.sum_univ_three]
  ring

/-- Jawna konstrukcja jednoczesnego świadka dla każdych dopuszczalnych
parametrów. Żadne z równań klasyfikacyjnych nie jest polem hipotez. -/
def realize : SeedSelectionHypotheses where
  wc := 3*P.r
  wa := fun _ => -P.r
  wb := fun _ => 0
  zero := by rw [P.raw_symbol]; simp [Wilson.W]
  even := by
    apply (parity_samples _ _ _).mpr
    intro i
    rw [Wilson.axisFormula, Wilson.axisFormula, Real.cos_neg, zero_mul, zero_mul]
  isotropic := by intro i j; rw [P.raw_symbol, P.raw_symbol, Wilson.axisW, Wilson.axisW]
  corner := by
    rw [P.raw_symbol]
    exact (corner_iff_noExtra _).mpr ((Wilson.sign _).mpr P.hr)
  V := fun u => P.offset + P.κ * (normSq u - P.s)^2
  s := P.s
  s_pos := P.hs
  invariant := (Higgs.radial _).mpr ⟨fun x => P.offset + P.κ * (x - P.s)^2, fun _ => rfl⟩
  degree := by
    refine ⟨P.κ, 0, -2*P.κ*P.s, 0, P.offset + P.κ*P.s^2, fun t => ?_⟩
    simp [Higgs.pole, normSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  minimum := by
    intro u hu
    rw [norm_shell P.hs.le, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
    exact add_lt_add_right (mul_pos P.hκ (sq_pos_of_ne_zero (sub_ne_zero.mpr hu))) _
  q := (P.z:ℝ)*P.ℏ/(2*P.g₀)
  g₀ := P.g₀
  ℏ := P.ℏ
  g_ne := P.hg
  hbar_ne := P.hh
  phase := (Kolor.endpoint _).mpr ((Ladunek.quantize _).mp
    ((Ladunek.charge_lattice _ _ _ P.hg P.hh).mpr ⟨P.z, rfl⟩))
  y := 1/6 + (P.k:ℝ)
  color := (color_endpoint _).mpr ((Kolor.all_colours _).mpr ⟨P.k, by ring⟩)
  αG := P.αG
  v := P.v
  lam := P.lam
  grav := P.hα
  scale := P.hv
  coupling := P.hl

/-- Odzyskanie współczynnika Wilsona, minimum i współczynnika dubletu z każdej realizacji. -/
theorem recover :
    P.realize.r = P.r ∧ P.realize.Vmin = P.offset ∧ P.realize.κ = P.κ := by
  have hm : P.realize.Vmin = P.offset := by
    change P.offset + P.κ * (normSq (shell P.s) - P.s)^2 = P.offset
    rw [norm_shell P.hs.le]
    ring
  refine ⟨?_, hm, ?_⟩
  · change Wilson.nearest (3*P.r) (fun _ => -P.r) (fun _ => 0) (Wilson.axis 0 Real.pi) / 2 = P.r
    rw [P.raw_symbol, Wilson.axisW]
    ring
  · rw [SeedSelectionHypotheses.κ, hm]
    change P.offset + P.κ * (normSq (shell (P.s+1)) - P.s)^2 - P.offset = P.κ
    rw [norm_shell (by linarith [P.hs])]
    ring

/-- Dwa zestawy parametrów dają tę samą realizację tylko przy zgodności
każdej współrzędnej, w tym obu indeksów całkowitych. -/
theorem realize_injective : Function.Injective realize := by
  intro P Q he
  have hr : P.r = Q.r := by rw [← P.recover.1, he, Q.recover.1]
  have hκ : P.κ = Q.κ := by rw [← P.recover.2.2, he, Q.recover.2.2]
  have ho : P.offset = Q.offset := by rw [← P.recover.2.1, he, Q.recover.2.1]
  have hs : P.s = Q.s := congrArg SeedSelectionHypotheses.s he
  have hg : P.g₀ = Q.g₀ := congrArg SeedSelectionHypotheses.g₀ he
  have hh : P.ℏ = Q.ℏ := congrArg SeedSelectionHypotheses.ℏ he
  have hz : P.z = Q.z := by
    have h : (P.z:ℝ)*P.ℏ/(2*P.g₀) = (Q.z:ℝ)*Q.ℏ/(2*Q.g₀) := congrArg SeedSelectionHypotheses.q he
    rw [hg, hh] at h
    field_simp [Q.hg, Q.hh] at h
    exact_mod_cast h
  have hk : P.k = Q.k := by
    have h : 1/6 + (P.k:ℝ) = 1/6 + (Q.k:ℝ) := congrArg SeedSelectionHypotheses.y he
    exact_mod_cast (add_left_cancel h)
  have hα : P.αG = Q.αG := congrArg SeedSelectionHypotheses.αG he
  have hv : P.v = Q.v := congrArg SeedSelectionHypotheses.v he
  have hl : P.lam = Q.lam := congrArg SeedSelectionHypotheses.lam he
  cases P
  cases Q
  congr 1

/-- Zupełność. Każdy pakiet wejściowy pochodzi z podanej rodziny. -/
theorem realize_surjective : Function.Surjective realize := by
  intro S
  obtain ⟨z, hz, _⟩ := S.dirac.2.2
  obtain ⟨k, hk, _⟩ := S.hypercharge
  obtain ⟨hc, ha, hb⟩ := S.coefficients
  let P : SelectionParameters :=
    ⟨S.r, S.κ, S.s, S.Vmin, z, S.g₀, S.ℏ, k, S.αG, S.v, S.lam,
      S.r_pos, S.quartic.1, S.s_pos, S.g_ne, S.hbar_ne, S.grav, S.scale, S.coupling⟩
  refine ⟨P, SeedSelectionHypotheses.ext hc.symm ha.symm hb.symm ?_ rfl hz.symm rfl rfl
    hk.symm rfl rfl rfl⟩
  funext u
  change S.Vmin + S.κ * (normSq u - S.s)^2 = S.V u
  linarith [S.quartic.2 u]

/-- Pełna parametryzacja bez dodatkowych identyfikacji. -/
theorem realize_bijective : Function.Bijective realize :=
  ⟨realize_injective, realize_surjective⟩

end SelectionParameters

/-- Przyjęto `q = g₀ = 1`, `ℏ = 2`, `y = 1/6` i `s = v = 1`. -/
def unitParameters : SelectionParameters :=
  ⟨1, 1, 1, 0, 1, 1, 2, 0, 1, 1, 4,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Konkretny świadek niesprzeczności ze wszystkimi sektorami włączonymi. -/
def witness : SeedSelectionHypotheses := unitParameters.realize

/-- Drugi świadek różni się wyłącznie wyborem dodatniej skali Wilsona. -/
def otherWitness : SeedSelectionHypotheses :=
  SelectionParameters.realize { unitParameters with r := 2, hr := by norm_num }

/-- Zgodność hipotez nie implikuje jednoznaczności liczb modelowych. -/
theorem two_witnesses : witness ≠ otherWitness := by
  intro h
  have hr := congrArg SelectionParameters.r (SelectionParameters.realize_injective h)
  norm_num [unitParameters] at hr

/-! ## Wspólne konsekwencje do wykorzystania w warstwie nadrzędnej -/

/-- Wnioski dla jednego i tego samego zestawu danych. Pola są udowodnione
przez `selection_consequences`, nie występują w konstruktorze hipotez. -/
structure SeedSelectionConsequences (S : SeedSelectionHypotheses) : Prop where
  coordinates : ∃! P : SelectionParameters, P.realize = S
  wilson : 0 < S.r ∧ Wilson.NoExtra S.r ∧
    ∀ p, Wilson.nearest S.wc S.wa S.wb p = S.r * Wilson.W p
  coefficients : S.wc = 3*S.r ∧ S.wa = (fun _ => -S.r) ∧ S.wb = (fun _ => 0)
  operatorCost : ∀ {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (m : ℝ) (A : LinkArray n) (Ψ : DiracField n),
    0 < wilsonLinkCost S.q A (fun x => (Ψ x).1) + wilsonLinkCost S.q A (fun x => (Ψ x).2) →
    0 < (∑ x : Sites n, diracInner (chiralSwap (Ψ x))
      (diracWilsonH m S.r S.q A Ψ x - diracH m S.q A Ψ x)).re
  higgs : 0 < S.κ ∧ ∀ u, S.V u - S.Vmin = S.κ * (normSq u - S.s)^2
  vacua : (∀ u, S.V u - S.Vmin = 0 ↔ S.adj u = 0) ↔ 0 < S.lam ∧ S.s = S.v
  different : ¬ ∀ u, S.V u - S.Vmin = S.adj u
  degree : (∃ a d b e c : ℝ, ∀ t : ℝ,
    S.adj (Higgs.pole t) = a*t^4 + d*t^3 + b*t^2 + e*t + c) ↔ S.lam = 0
  spectrum : ∀ {u : SeedPair}, 0 < S.lam → S.adj u = 0 → ∀ {A : Mat2}, IsSu2Alg A →
    (ggMassSq (blochHiggs u) A = 0 ↔ ∃ c : ℝ, A = (c:ℂ) • blochHiggs u) ∧
    ((Matrix.trace (A * blochHiggs u)).re = 0 →
      ggMassSq (blochHiggs u) A = 2*S.v^2*(Matrix.trace (A*A)).re ∧
      (A ≠ 0 → 0 < ggMassSq (blochHiggs u) A))
  electric : Ladunek.Good (2*S.q*S.g₀/S.ℏ) ∧ Monopol.Probe (2*S.q*S.g₀/S.ℏ) ∧
    ∃! z : ℤ, S.q = (z:ℝ)*S.ℏ/(2*S.g₀)
  center : Continuous Kolor.C ∧ (∀ t, IsSU3Mat (Kolor.C t)) ∧ Kolor.C 0 = 1 ∧
    Kolor.C (2*Real.pi) = Kolor.ζ • (1 : Kolor.M3) ∧ Kolor.ζ^3 = 1 ∧ Kolor.ζ ≠ 1
  hypercharge : ∃! k : ℤ, S.y = 1/6 + (k:ℝ)
  normalization : (0 ≤ S.y ∧ S.y < 1 ↔ S.y = 1/6) ∧
    (Ladunek.mixed 3 S.y = 0 ↔ S.y = 1/6) ∧
    (Ladunek.mixed 3 S.y = 0 → Ladunek.cubic 3 S.y = 0)
  multiplet : Kolor.ColorProbe (S.y + 1/2) ∧ Kolor.ColorProbe (S.y - 1/2) ∧
    Monopol.Probe (-1) ∧ ¬ Monopol.Probe (S.y + 1/2) ∧ ¬ Monopol.Probe (S.y - 1/2)
  cells : ∀ {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (U : NonAbelianLinks n 2) (u : Sites n → SeedPair),
    (∀ a x, tHooftInner U u a x ≠ 0) → ∀ x, CellPhases S (bargmannMonopoleCharge U u x)
  triplets : ∀ Q : ℝ, (Kolor.ColorProbe (2*((S.y + 1/2)*Q)*S.g₀/S.ℏ) ∧
    Kolor.ColorProbe (2*((S.y - 1/2)*Q)*S.g₀/S.ℏ)) ↔
      ∃ k : ℤ, Q = (1 + 3*(k:ℝ))*S.ℏ/(2*S.g₀)
  radial : ∀ {u : SeedPair} {h : ℝ}, normSq u = S.v*h →
    S.adj u / S.v^4 = S.lam/4 * (h^2 - 1)^2
  gap : ∀ {u : SeedPair} {h : ℝ}, normSq u = S.v*h → ∀ ρ N w wp hp : ℝ,
    bfmMassDeriv S.αG S.lam ρ N w wp h hp - bfmMassDeriv S.αG 0 ρ N w wp h hp =
      S.αG * ρ^2 * (S.adj u / S.v^4)
  signs : ∀ {ρ N : ℝ}, 0 < ρ → 0 ≤ N → ∀ w wp h hp : ℝ,
    0 ≤ bfmMassDeriv S.αG S.lam ρ N w wp h hp ∧ 0 ≤ bfmLogADeriv S.αG ρ wp hp
  massZero : ∀ {ρ N : ℝ}, 0 < ρ → 0 ≤ N → ∀ w wp h hp : ℝ,
    bfmMassDeriv S.αG S.lam ρ N w wp h hp = 0 ↔
    S.αG = 0 ∨ S.lam = 0 ∧ w^2 = 1 ∧ h = 0 ∧ (N = 0 ∨ wp = 0 ∧ hp = 0)
  positivity : (∀ ρ N w wp h hp : ℝ, 0 < ρ → 0 ≤ N →
    0 < bfmMassDeriv S.αG S.lam ρ N w wp h hp) ↔ 0 < S.αG ∧ 0 < S.lam
  growth : ∀ {a b : ℝ}, 0 ≤ a → a < b → 0 < S.αG → 0 < S.lam →
    ∀ {μ N w wp h hp : ℝ → ℝ}, (∀ t ∈ Set.Icc a b, 0 ≤ N t) →
    (∀ t ∈ Set.Icc a b,
      HasDerivAt μ (bfmMassDeriv S.αG S.lam t (N t) (w t) (wp t) (h t) (hp t)) t) → μ a < μ b

/-- Wspólny wniosek czterech selekcji i jednoznaczność współrzędnych
przy ustalonych danych. Nie stwierdza jednoznaczności samych danych. -/
theorem selection_consequences (S : SeedSelectionHypotheses) : SeedSelectionConsequences S where
  coordinates := by
    obtain ⟨P, hp⟩ := SelectionParameters.realize_surjective S
    exact ⟨P, hp, fun _ h => SelectionParameters.realize_injective (h.trans hp.symm)⟩
  wilson := ⟨S.r_pos, S.noExtra, S.symbol⟩
  coefficients := S.coefficients
  operatorCost := S.operator_cost
  higgs := S.quartic
  vacua := S.same_vacua
  different := S.distinct_potentials
  degree := S.adj_degree
  spectrum := S.vacuum_spectrum
  electric := S.dirac
  center := center_path
  hypercharge := S.hypercharge
  normalization := S.normalization
  multiplet := S.multiplet
  cells := S.lattice_phases
  triplets := S.charge_class
  radial := S.adj_bfm
  gap := S.mass_gap
  signs := S.bfm_signs
  massZero := S.mass_zero
  positivity := S.mass_positive_iff
  growth := S.mass_strict

/-- Niesprzeczność łączna z potwierdzeniem dwóch różnych realizacji. -/
theorem simultaneous_witnesses :
    ∃ S T : SeedSelectionHypotheses, S ≠ T ∧
      SeedSelectionConsequences S ∧ SeedSelectionConsequences T :=
  ⟨witness, otherWitness, two_witnesses, selection_consequences _, selection_consequences _⟩

/-! ## Kontrola zależności logicznych -/

#print axioms norm_shell
#print axioms sine_coefficients
#print axioms parity_samples
#print axioms corner_iff_noExtra
#print axioms massless_iff
#print axioms SeedSelectionHypotheses.symbol
#print axioms SeedSelectionHypotheses.noExtra
#print axioms SeedSelectionHypotheses.r_pos
#print axioms SeedSelectionHypotheses.coefficients
#print axioms radial_samples
#print axioms SeedSelectionHypotheses.quartic
#print axioms SeedSelectionHypotheses.vacuum
#print axioms SeedSelectionHypotheses.adj_axis
#print axioms SeedSelectionHypotheses.adj_vacuum
#print axioms SeedSelectionHypotheses.same_vacua
#print axioms SeedSelectionHypotheses.adj_factor
#print axioms SeedSelectionHypotheses.distinct_potentials
#print axioms center_path
#print axioms color_endpoint
#print axioms bare_on_cell
#print axioms color_not_scalar
#print axioms singlet_of_triplets
#print axioms SeedSelectionHypotheses.dirac
#print axioms SeedSelectionHypotheses.hypercharge
#print axioms SeedSelectionHypotheses.normalization
#print axioms SeedSelectionHypotheses.scaled_colors
#print axioms SeedSelectionHypotheses.multiplet
#print axioms SeedSelectionHypotheses.lattice_phases
#print axioms SeedSelectionHypotheses.operator_cost
#print axioms SeedSelectionHypotheses.calibrated_signal
#print axioms SeedSelectionHypotheses.charge_class
#print axioms SeedSelectionHypotheses.adj_degree
#print axioms SeedSelectionHypotheses.vacuum_spectrum
#print axioms SeedSelectionHypotheses.adj_bfm
#print axioms SeedSelectionHypotheses.mass_gap
#print axioms SeedSelectionHypotheses.bfm_signs
#print axioms SeedSelectionHypotheses.mass_zero
#print axioms SeedSelectionHypotheses.mass_positive_iff
#print axioms SeedSelectionHypotheses.mass_strict
#print axioms SeedSelectionHypotheses.ext
#print axioms SelectionParameters.raw_symbol
#print axioms SelectionParameters.recover
#print axioms SelectionParameters.realize_injective
#print axioms SelectionParameters.realize_surjective
#print axioms SelectionParameters.realize_bijective
#print axioms two_witnesses
#print axioms selection_consequences
#print axioms simultaneous_witnesses

end SeedCore.L5_SeedSelectionHypotheses
