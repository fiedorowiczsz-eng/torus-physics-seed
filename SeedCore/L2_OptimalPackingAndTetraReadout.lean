import SeedCore.L1_GeometricExtremaToClock
import SeedCore.L1_PhaseSplitAndPeriodSignature
import SeedCore.L2_HistoryCoding240
import SeedCore.L2_OddAxisObstructionAndSheets
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Fala 31B · L2 · Optimum, obserwable i odczyt historii

R101–102 ustalają rozstaw dla czterech wybranych historii oraz swobody
kalibracji. R104–106 rozdzielają kierunek chwilowy od rzutu dwóch
harmonicznych skalibrowanego ilorazu sygnatur. R107 porównuje
te odczyty na tych samych stanach, R108 szacuje koszt zmiany bitu,
a R109 wiąże istnienie konstrukcji z dwoma ekstremami i wyborem okresu.
Wszystkie punkty są zapisane w porządku (X, Im C, Re C) lub w odpowiadającym
mu porządku harmonicznych. Istnienie odczytu nie oznacza współistnienia 240 pól.
-/

set_option autoImplicit false

/-!
## R101 · Optymalny rozstaw czterech historii

Warunkiem zadania jest wybór czterech startów na dwóch równoleżnikach
`3 X² = 1`. Porównujemy kierunki w niezależnie wybranych chwilach.
Wynik dla `d2` dotyczy kwadratu cięciwy. Długość podajemy osobno.
-/

noncomputable section

namespace SeedCore.L2_OptimalPackingAndTetraReadout.Packing

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60 SeedCore.L1_GeometricExtremaToClock
open SeedCore.L2_Memory240 Real

/-- R101. Oba dopuszczalne znaki składowej osiowej. -/
def lat (u : SeedPair) : Prop := normSq u = 1 ∧ 3 * blochX u ^ 2 = 1

/-- R101. Sygnatura drugiej historii względem pierwszej. -/
def ratio (u v : SeedPair) : ℂ :=
  ((blochX v : ℂ) * blochC v ^ 30) / ((blochX u : ℂ) * blochC u ^ 30)

/-- R101. Kwadrat cięciwy na równoleżniku przy różnicy faz π/60. -/
def clearance : ℝ := 4 / 3 * (1 - cos (π / 60))

/-- R101. Ograniczenie dolne dla każdej pary różnych historii i dowolnych chwil. -/
def packed (g : SeedPair → SeedPair) (u : HistoryBits → SeedPair) : Prop :=
  (∀ b, lat (u b)) ∧ ∀ b c, b ≠ c → ∀ i j : ℕ,
    clearance ≤ d2 (direction (g^[i] (u b))) (direction (g^[j] (u c)))

/-- R101. Wyróżniona historia służy wyłącznie do normalizacji sygnatur. -/
def origin : HistoryBits := (false, false)

/-- R101. Znak pochodzi z pierwszego bitu, a ćwierćobrót z drugiego. -/
def label (b : HistoryBits) : ℂ :=
  (if b.1 then -1 else 1) * (if b.2 then Complex.I else 1)

/-- R101. Po normalizacji żadne dwie różne etykiety nie tworzą kąta ostrego. -/
def spaced (f : HistoryBits → ℂ) : Prop :=
  f origin = 1 ∧ (∀ b, ‖f b‖ = 1) ∧ ∀ b c, b ≠ c → (f c / f b).re ≤ 0

/-! ### R101 · Promień, faza i przesuwanie początków historii -/

variable {u v : SeedPair} {g : SeedPair → SeedPair} {w : ℝ}

theorem lat_radius (hu : lat u) : ‖blochC u‖ ^ 2 = 2 / 3 := by
  have h := bloch_radius_identity u
  rw [hu.1] at h
  linarith [hu.2]

theorem lat_x_ne (hu : lat u) : (blochX u : ℂ) ≠ 0 := by
  have hx : blochX u ≠ 0 := by
    intro he
    have := hu.2
    rw [he] at this
    norm_num at this
  exact_mod_cast hx

theorem lat_c_ne (hu : lat u) : blochC u ≠ 0 := by
  intro he
  have := lat_radius hu
  rw [he, norm_zero] at this
  norm_num at this

theorem sig_ne (hu : lat u) : (blochX u : ℂ) * blochC u ^ 30 ≠ 0 :=
  mul_ne_zero (lat_x_ne hu) (pow_ne_zero _ (lat_c_ne hu))

theorem lat_axis (hu : lat u) (hv : lat v) :
    blochX v = blochX u ∨ blochX v = -blochX u :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith [hu.2, hv.2])

theorem clock_ratio_unit (hu : lat u) (hv : lat v) : ‖blochC v / blochC u‖ = 1 := by
  have he : ‖blochC v‖ = ‖blochC u‖ := by
    nlinarith [lat_radius hv, lat_radius hu, norm_nonneg (blochC u), norm_nonneg (blochC v)]
  rw [norm_div, he, div_self (norm_ne_zero_iff.mpr (lat_c_ne hu))]

theorem ratio_split (u v : SeedPair) :
    ratio u v = ((blochX v : ℂ) / (blochX u : ℂ)) * (blochC v / blochC u) ^ 30 := by
  rw [ratio, div_pow, div_mul_div_comm]

theorem ratio_unit (hu : lat u) (hv : lat v) : ‖ratio u v‖ = 1 := by
  rw [ratio_split, norm_mul, norm_pow, clock_ratio_unit hu hv, one_pow, mul_one]
  rcases lat_axis hu hv with he | he <;>
    simp [he, neg_div, div_self (lat_x_ne hu)]

theorem ratio_rebase {r : SeedPair} (hr : lat r) (u v : SeedPair) :
    ratio r v / ratio r u = ratio u v :=
  div_div_div_cancel_right₀ (sig_ne hr) _ _

theorem ratio_self (hu : lat u) : ratio u u = 1 := div_self (sig_ne hu)

theorem half_period (per : orderOf (phaseStep w) = 60) : phaseStep w ^ 30 = -1 := by
  exact SeedCore.L1_PhaseSplitAndPeriodSignature.halfway_neg (by decide : 0 < 30) per

theorem iter_x (sel : ReadsF g w) (u : SeedPair) (k : ℕ) :
    blochX (g^[k] u) = (-1 : ℝ) ^ k * blochX u := by
  exact SeedCore.L2_HistoryCoding240.Code.iterate_axis_F sel u k

theorem iter_c (adm : Admissible g w) (u : SeedPair) (k : ℕ) :
    blochC (g^[k] u) = phaseStep w ^ k * blochC u := by
  exact SeedCore.L2_HistoryCoding240.Code.iterate_dial adm u k

theorem lat_iter (adm : Admissible g w) (sel : ReadsF g w) (hu : lat u) (i : ℕ) :
    lat (g^[i] u) := by
  refine ⟨?_, ?_⟩
  · induction i with
    | zero => exact hu.1
    | succ i ih => rw [Function.iterate_succ_apply', adm.1.1, ih]
  · rw [iter_x sel, mul_pow, pow_right_comm]
    norm_num
    exact hu.2

theorem signature_iter (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (u : SeedPair) (i : ℕ) :
    (blochX (g^[i] u) : ℂ) * blochC (g^[i] u) ^ 30 =
      (blochX u : ℂ) * blochC u ^ 30 := by
  exact SeedCore.L1_PhaseSplitAndPeriodSignature.signature_tick adm sel (by decide : 0 < 30) per u i

theorem ratio_iter (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (u v : SeedPair) (i j : ℕ) :
    ratio (g^[i] u) (g^[j] v) = ratio u v := by
  simp only [ratio, signature_iter adm sel per]

/-- R101. Każdy pierwiastek stopnia 30 z ilorazu sygnatur jest osiągalną
fazą względną przy zgodnych znakach X. Wystarcza zmiana drugiej chwili. -/
theorem match_phase (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : lat u) (hv : lat v)
    {z : ℂ} (hz : z ^ 30 = ratio u v) :
    ∃ k : ℕ, k < 60 ∧ blochX (g^[k] v) = blochX u ∧
      blochC (g^[k] v) = z * blochC u := by
  let q := z * blochC u / blochC v
  have hq : q ^ 30 = (blochX v : ℂ) / (blochX u : ℂ) := by
    dsimp only [q]
    rw [div_pow, mul_pow, hz, ratio]
    field_simp [lat_c_ne hu, lat_c_ne hv, lat_x_ne hu]
  have h60 : q ^ 60 = 1 := by
    rw [show 60 = 30 * 2 by decide, pow_mul, hq]
    rcases lat_axis hu hv with he | he <;> simp [he, neg_div, div_self (lat_x_ne hu)]
  obtain ⟨k, hk, hpow⟩ := (IsPrimitiveRoot.iff_orderOf.mpr per).eq_pow_of_pow_eq_one h60
  refine ⟨k, hk, ?_, ?_⟩
  · have hs : (-1 : ℂ) ^ k = (blochX v : ℂ) / (blochX u : ℂ) := by
      rw [← hq, ← hpow, pow_right_comm, half_period per]
    rw [iter_x sel]
    apply Complex.ofReal_injective
    push_cast
    rw [hs]
    rcases lat_axis hu hv with he | he <;> simp [he, neg_div, div_self (lat_x_ne hu)]
  · rw [iter_c adm, hpow]
    exact div_mul_cancel₀ _ (lat_c_ne hv)

/-! ### R101 · Odległość kierunków i najmniejsza różnica faz -/

theorem direction_chord (u v : SeedPair) :
    d2 (direction u) (direction v) = chordSq u v := by
  simp only [d2, direction, chordSq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

theorem rot_as_exp (t : ℝ) : rot t = Complex.exp (t * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, rot, mul_comm Complex.I]

theorem rot_power (t : ℝ) (n : ℕ) : rot t ^ n = rot (n * t) := by
  rw [rot_as_exp, rot_as_exp, ← Complex.exp_natCast_mul]
  push_cast
  rw [mul_assoc]

theorem rot_arg_unit {z : ℂ} (hz : ‖z‖ = 1) : rot z.arg = z := by
  rw [rot_as_exp]
  simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem principal_rot {t : ℝ} (ht : |t| < π) : (rot t).arg = t := by
  rw [rot_as_exp, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨(abs_lt.mp ht).1, (abs_lt.mp ht).2.le⟩

theorem power_thirty {z : ℂ} (hz : ‖z‖ = 1) :
    z ^ 30 = rot (30 * z.arg) := by
  calc
    _ = rot z.arg ^ 30 := by rw [rot_arg_unit hz]
    _ = _ := by rw [rot_power]; norm_num

/-- R101. Przejście do argumentu głównego po podniesieniu do potęgi
może skrócić kąt. Ograniczenie obejmuje także cięcie przy ±π. -/
theorem root_angle_le {z : ℂ} (hz : ‖z‖ = 1) :
    |(z ^ 30).arg / 30| ≤ |z.arg| := by
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 30 by norm_num)]
  by_cases h : 30 * |z.arg| < π
  · have hlt : |30 * z.arg| < π := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 30 by norm_num)]
      exact h
    rw [power_thirty hz, principal_rot hlt, abs_mul,
      abs_of_pos (show (0 : ℝ) < 30 by norm_num)]
    linarith
  · linarith [Complex.abs_arg_le_pi (z ^ 30)]

theorem phase_distance (hu : lat u) {t : ℝ} (hc : blochC v = rot t * blochC u) :
    d2 (direction u) (direction v) =
      (blochX u - blochX v) ^ 2 + 4 / 3 * (1 - cos t) := by
  have h : ‖1 - rot t‖ ^ 2 = 2 * (1 - cos t) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, rot, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    linear_combination sin_sq_add_cos_sq t
  rw [direction_chord, chordSq, hc,
    show blochC u - rot t * blochC u = (1 - rot t) * blochC u by ring,
    norm_mul, mul_pow, h, lat_radius hu]
  ring

theorem same_axis_ratio (hu : lat u) (he : blochX v = blochX u) :
    ratio u v = (blochC v / blochC u) ^ 30 := by
  rw [ratio_split, he, div_self (lat_x_ne hu), one_mul]

theorem same_axis_distance (hu : lat u) (hv : lat v) (he : blochX v = blochX u) :
    d2 (direction u) (direction v) = 4 / 3 * (1 - cos (blochC v / blochC u).arg) := by
  have hc : blochC v = rot (blochC v / blochC u).arg * blochC u := by
    rw [rot_arg_unit (clock_ratio_unit hu hv), div_mul_cancel₀ _ (lat_c_ne hu)]
  rw [phase_distance hu hc, he, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]

theorem opposite_axis_lower (hu : lat u) (he : blochX v = -blochX u) :
    4 / 3 ≤ d2 (direction u) (direction v) := by
  rw [direction_chord, chordSq, he]
  linarith [hu.2, sq_nonneg ‖blochC u - blochC v‖]

theorem center_lower (hu : lat u) (hv : lat v) :
    4 / 3 * (1 - cos ((ratio u v).arg / 30)) ≤ d2 (direction u) (direction v) := by
  rcases lat_axis hu hv with he | he
  · have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (Complex.abs_arg_le_pi _) (root_angle_le (clock_ratio_unit hu hv))
    rw [cos_abs, cos_abs] at hc
    rw [same_axis_distance hu hv he, same_axis_ratio hu he]
    linarith
  · have hc : 0 < cos ((ratio u v).arg / 30) := by
      have ha := Complex.arg_mem_Ioc (ratio u v)
      exact cos_pos_of_mem_Ioo ⟨by linarith [ha.1, pi_pos], by linarith [ha.2, pi_pos]⟩
    linarith [opposite_axis_lower hu he]

/-- R101. Reprezentant minimalizujący odstęp ma zgodny znak X oraz
różnicę faz C równą jednej trzydziestej głównego argumentu ilorazu. -/
theorem match_center_phase (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : lat u) (hv : lat v) :
    ∃ k : ℕ, k < 60 ∧ blochX (g^[k] v) = blochX u ∧
      blochC (g^[k] v) = rot ((ratio u v).arg / 30) * blochC u := by
  apply match_phase adm sel per hu hv
  rw [rot_power]
  norm_num
  rw [show 30 * ((ratio u v).arg / 30) = (ratio u v).arg by ring]
  exact rot_arg_unit (ratio_unit hu hv)

/-- R101. Ścisłe osiągnięcie wzoru na kwadrat minimalnej cięciwy dwóch historii. -/
theorem match_center (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) {u v : SeedPair} (hu : lat u) (hv : lat v) :
    ∃ k : ℕ, k < 60 ∧ d2 (direction u) (direction (g^[k] v)) =
      4 / 3 * (1 - cos ((ratio u v).arg / 30)) := by
  obtain ⟨k, hk, hx, hc⟩ := match_center_phase adm sel per hu hv
  refine ⟨k, hk, ?_⟩
  rw [phase_distance hu hc, hx, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]

/-- R101. To samo minimum po wszystkich niezależnych parach chwil. -/
theorem orbit_minimum (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : lat u) (hv : lat v) :
    IsLeast {d : ℝ | ∃ i j : ℕ, d2 (direction (g^[i] u)) (direction (g^[j] v)) = d}
      (4 / 3 * (1 - cos ((ratio u v).arg / 30))) := by
  obtain ⟨k, _, hk⟩ := match_center adm sel per hu hv
  refine ⟨⟨0, k, hk⟩, ?_⟩
  rintro _ ⟨i, j, rfl⟩
  have h := center_lower (lat_iter adm sel hu i) (lat_iter adm sel hv j)
  rwa [ratio_iter adm sel per] at h

theorem clearance_iff_angle {z : ℂ} (hz : z ≠ 0) :
    clearance ≤ 4 / 3 * (1 - cos (z.arg / 30)) ↔ z.re ≤ 0 := by
  have half : π / 2 ≤ |z.arg| ↔ z.re ≤ 0 := by
    rw [← not_lt, Complex.abs_arg_lt_pi_div_two_iff, or_iff_left hz, not_lt]
  have ha : |z.arg / 30| = |z.arg| / 30 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 30 by norm_num)]
  rw [← half, clearance, ← cos_abs (z.arg / 30), ha]
  constructor
  · intro h
    by_contra! hlt
    have hc := cos_lt_cos_of_nonneg_of_le_pi
      (show 0 ≤ |z.arg| / 30 by positivity)
      (show π / 60 ≤ π by linarith [pi_pos]) (by linarith)
    linarith
  · intro h
    have hc := cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ π / 60 by positivity)
      (show |z.arg| / 30 ≤ π by linarith [Complex.abs_arg_le_pi z, pi_pos])
      (by linarith)
    linarith

/-- R101. Dokładne kryterium odstępu przy niezależnym wyborze chwil.
Przypadek graniczny obejmuje obie orientacje ćwierćobrotu. -/
theorem gap_iff (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) {u v : SeedPair} (hu : lat u) (hv : lat v) :
    (∀ i j : ℕ, clearance ≤ d2 (direction (g^[i] u)) (direction (g^[j] v))) ↔
      (ratio u v).re ≤ 0 := by
  have hn : ratio u v ≠ 0 := div_ne_zero (sig_ne hv) (sig_ne hu)
  rw [← clearance_iff_angle hn]
  obtain ⟨⟨i, j, h⟩, hl⟩ := orbit_minimum adm sel per hu hv
  constructor
  · intro hmin
    rw [← h]
    exact hmin i j
  · intro hmin a b
    apply hmin.trans
    exact hl ⟨a, b, rfl⟩

/-! ### R101 · Dodatnia długość cięciwy -/

theorem length_pos : 0 < 2 * √(2 / 3) * sin (π / 120) := by
  have hs : 0 < sin (π / 120) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  positivity

theorem clearance_sq : clearance = (2 * √(2 / 3) * sin (π / 120)) ^ 2 := by
  rw [clearance, show π / 60 = 2 * (π / 120) by ring, cos_two_mul_eq_one_sub,
    mul_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  ring

theorem clearance_pos : 0 < clearance := by
  rw [clearance_sq]
  exact pow_pos length_pos _

/-- R101. Najkrótsza długość, po przejściu od kwadratu do dodatniego pierwiastka. -/
theorem clearance_sqrt : √clearance = 2 * √(2 / 3) * sin (π / 120) := by
  rw [clearance_sq, sqrt_sq length_pos.le]

/-! ### R101 · Sztywność układu czterech sygnatur -/

theorem label_unit (b : HistoryBits) : ‖label b‖ = 1 := by
  rcases b with ⟨a, b⟩
  cases a <;> cases b <;> simp [label]

theorem label_separated {b c : HistoryBits} (h : b ≠ c) :
    (label c / label b).re ≤ 0 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, label_unit]
  rcases b with ⟨a, b⟩
  rcases c with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact False.elim (h rfl) | norm_num [label]

theorem label_spaced : spaced label := by
  refine ⟨?_, label_unit, fun _ _ h => label_separated h⟩
  simp [label, origin]

variable {f : HistoryBits → ℂ} {b c : HistoryBits}

theorem spaced_injective (h : spaced f) : Function.Injective f := by
  intro b c he
  by_contra hbc
  have hn : f b ≠ 0 := norm_ne_zero_iff.mp (by rw [h.2.1 b]; norm_num)
  have hc := h.2.2 b c hbc
  rw [← he, div_self hn, Complex.one_re] at hc
  norm_num at hc

theorem spaced_left (h : spaced f) (hb : b ≠ origin) : (f b).re ≤ 0 := by
  simpa only [h.1, div_one] using h.2.2 origin b hb.symm

theorem spaced_dot (h : spaced f) (hbc : b ≠ c) :
    (f c).re * (f b).re + (f c).im * (f b).im ≤ 0 := by
  simpa only [Complex.div_re, Complex.normSq_eq_norm_sq, h.2.1, one_pow, div_one]
    using h.2.2 b c hbc

theorem spaced_im (h : spaced f) (hb : b ≠ origin) (hc : c ≠ origin) (hbc : b ≠ c) :
    (f b).im * (f c).im ≤ 0 := by
  have hpos := mul_nonneg_of_nonpos_of_nonpos (spaced_left h hb) (spaced_left h hc)
  linarith [spaced_dot h hbc.symm]

theorem three_signs {x y z : ℝ} (hxy : x * y ≤ 0) (hxz : x * z ≤ 0) (hyz : y * z ≤ 0) :
    x = 0 ∨ y = 0 ∨ z = 0 := by
  by_contra! h
  have ha := lt_of_le_of_ne hxy (mul_ne_zero h.1 h.2.1)
  have hb := lt_of_le_of_ne hxz (mul_ne_zero h.1 h.2.2)
  have hc := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hyz
  linarith [mul_pos_of_neg_of_neg ha hb]

theorem spaced_coords (h : spaced f) (b : HistoryBits) :
    (f b).re ^ 2 + (f b).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h.2.1, one_pow]

/-- R101. Na domkniętym lewym półokręgu jeden z trzech pozostałych
punktów musi leżeć na osi rzeczywistej, czyli naprzeciwko początku. -/
theorem spaced_antipode (h : spaced f) : ∃ d : HistoryBits, d ≠ origin ∧ f d = -1 := by
  let a : HistoryBits := (true, false)
  let b : HistoryBits := (false, true)
  let c : HistoryBits := (true, true)
  have hi : ∃ d : HistoryBits, d ≠ origin ∧ (f d).im = 0 := by
    rcases three_signs
        (spaced_im (b := a) (c := b) h (by decide) (by decide) (by decide))
        (spaced_im (b := a) (c := c) h (by decide) (by decide) (by decide))
        (spaced_im (b := b) (c := c) h (by decide) (by decide) (by decide)) with ha | hb | hc
    · exact ⟨a, by decide, ha⟩
    · exact ⟨b, by decide, hb⟩
    · exact ⟨c, by decide, hc⟩
  obtain ⟨d, hd, him⟩ := hi
  have hs := spaced_coords h d
  rw [him, zero_pow (by decide : 2 ≠ 0), add_zero] at hs
  have hr : (f d).re = -1 :=
    (sq_eq_one_iff.mp hs).resolve_left (by linarith [spaced_left h hd])
  exact ⟨d, hd, Complex.ext (by simpa using hr) (by simpa using him)⟩

theorem spaced_is_label (h : spaced f) (b : HistoryBits) :
    ∃ c : HistoryBits, f b = label c := by
  by_cases ho : b = origin
  · exact ⟨origin, by rw [ho, h.1, label_spaced.1]⟩
  obtain ⟨d, _, hd⟩ := spaced_antipode h
  by_cases he : b = d
  · exact ⟨(true, false), by simp [he, hd, label]⟩
  have dot := spaced_dot h he
  simp only [hd, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im] at dot
  have hr : (f b).re = 0 := by linarith [spaced_left h ho]
  have hs := spaced_coords h b
  rw [hr, zero_pow (by decide : 2 ≠ 0), zero_add] at hs
  rcases sq_eq_one_iff.mp hs with him | him
  · refine ⟨(false, true), ?_⟩
    apply Complex.ext <;> simp [label, hr, him]
  · refine ⟨(true, true), ?_⟩
    apply Complex.ext <;> simp [label, hr, him]

/-- R101. Cztery punkty jednostkowe o wzajemnych kątach co najmniej π/2,
po unormowaniu względem jednego z nich, są wierzchołkami kwadratu. -/
theorem force_square (h : spaced f) :
    ∃ e : Equiv.Perm HistoryBits, ∀ b, f b = label (e b) := by
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice (spaced_is_label h)
  have hi : Function.Injective p := by
    intro b c he
    apply spaced_injective h
    rw [hp, hp, he]
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi), hp⟩

/-! ### R101 · Warunek konieczny i wystarczający optymalnego pakowania -/

variable {U : HistoryBits → SeedPair}

/-- R101. Optymalny odstęp wymusza dokładnie cztery ćwierćobroty sygnatur. -/
theorem best_label (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) {u : HistoryBits → SeedPair} (hu : packed g u) :
    ∃ e : Equiv.Perm HistoryBits, ∀ b, ratio (u origin) (u b) = label (e b) := by
  apply force_square
  refine ⟨ratio_self (hu.1 origin), fun b => ratio_unit (hu.1 origin) (hu.1 b), ?_⟩
  intro b c hbc
  rw [ratio_rebase (hu.1 origin)]
  exact (gap_iff adm sel per (hu.1 b) (hu.1 c)).mp (hu.2 b c hbc)

/-- R101. Dowolna permutacja wierzchołków kwadratu daje odstęp dla
wszystkich par różnych historii przy wszystkich parach chwil. -/
theorem packed_of_square (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : ∀ b, lat (U b))
    (hs : ∃ e : Equiv.Perm HistoryBits, ∀ b, ratio (U origin) (U b) = label (e b)) :
    packed g U := by
  obtain ⟨e, he⟩ := hs
  refine ⟨hu, ?_⟩
  intro b c hbc
  apply (gap_iff adm sel per (hu b) (hu c)).mpr
  rw [← ratio_rebase (hu origin), he, he]
  exact label_separated (e.injective.ne hbc)

theorem packed_iff_square (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : ∀ b, lat (U b)) :
    packed g U ↔ ∃ e : Equiv.Perm HistoryBits, ∀ b, ratio (U origin) (U b) = label (e b) :=
  ⟨best_label adm sel per, packed_of_square adm sel per hu⟩

theorem label_successor (a : HistoryBits) : ∃ b, label b = Complex.I * label a := by
  rcases a with ⟨x, y⟩
  cases x <;> cases y
  · exact ⟨(false, true), by simp [label]⟩
  · exact ⟨(true, false), by simp [label]⟩
  · exact ⟨(true, true), by simp [label]⟩
  · exact ⟨(false, false), by simp [label]⟩

/-- R101. Równomierność odstępu na obu równoleżnikach. Każda obserwacja
ma sąsiada z innej historii o tym samym X i fazie C większej o π/60. -/
theorem square_neighbor_at (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : ∀ b, lat (U b))
    (hs : ∃ e : Equiv.Perm HistoryBits, ∀ b, ratio (U origin) (U b) = label (e b))
    (a : HistoryBits) (i : ℕ) :
    ∃ b, b ≠ a ∧ ratio (U a) (U b) = Complex.I ∧ ∃ k : ℕ, k < 60 ∧
      blochX (g^[k] (U b)) = blochX (g^[i] (U a)) ∧
      blochC (g^[k] (U b)) = rot (π / 60) * blochC (g^[i] (U a)) ∧
      d2 (direction (g^[i] (U a))) (direction (g^[k] (U b))) = clearance := by
  obtain ⟨e, he⟩ := hs
  obtain ⟨d, hd⟩ := label_successor (e a)
  obtain ⟨b, hb⟩ := e.surjective d
  have hne : label (e a) ≠ 0 := norm_ne_zero_iff.mp (by rw [label_unit]; norm_num)
  have hr : ratio (U a) (U b) = Complex.I := by
    rw [← ratio_rebase (hu origin), he, he, hb, hd, mul_div_cancel_right₀ _ hne]
  have hn : b ≠ a := by
    intro h
    rw [h, ratio_self (hu a)] at hr
    have := congrArg Complex.re hr
    norm_num at this
  have hi := lat_iter adm sel (hu a) i
  have hri : ratio (g^[i] (U a)) (U b) = Complex.I :=
    (ratio_iter adm sel per (U a) (U b) i 0).trans hr
  obtain ⟨k, hk, hx, hc⟩ := match_center_phase adm sel per hi (hu b)
  rw [hri, Complex.arg_I, show π / 2 / 30 = π / 60 by ring] at hc
  refine ⟨b, hn, hr, k, hk, hx, hc, ?_⟩
  rw [phase_distance hi hc, hx, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, clearance]

/-- R101. Sąsiad o sygnaturze i ma reprezentanta o fazie przesuniętej
o π/60 = 3° na tym samym równoleżniku. Daje on dokładnie zadaną cięciwę. -/
theorem square_neighbor (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : ∀ b, lat (U b))
    (hs : ∃ e : Equiv.Perm HistoryBits, ∀ b, ratio (U origin) (U b) = label (e b)) :
    ∃ b, b ≠ origin ∧ ratio (U origin) (U b) = Complex.I ∧ ∃ k : ℕ, k < 60 ∧
      blochX (g^[k] (U b)) = blochX (U origin) ∧
      blochC (g^[k] (U b)) = rot (π / 60) * blochC (U origin) ∧
      d2 (direction (U origin)) (direction (g^[k] (U b))) = clearance :=
  square_neighbor_at adm sel per hu hs origin 0

/-- R101. Kwadraty cięciw między różnymi historiami przy niezależnych chwilach. -/
def between (g : SeedPair → SeedPair) (u : HistoryBits → SeedPair) : Set ℝ :=
  {d | ∃ b c, b ≠ c ∧ ∃ i j : ℕ,
    d2 (direction (g^[i] (u b))) (direction (g^[j] (u c))) = d}

/-- R101. Gdy sygnatury tworzą kwadrat, minimalny odstęp jest osiągnięty
i wszystkie odległości między historiami spełniają ostrą dolną granicę. -/
theorem square_attains (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : ∀ b, lat (U b))
    (hs : ∃ e : Equiv.Perm HistoryBits, ∀ b, ratio (U origin) (U b) = label (e b)) :
    IsLeast (between g U) clearance := by
  obtain ⟨b, hb, _, k, _, _, _, hd⟩ := square_neighbor adm sel per hu hs
  refine ⟨⟨origin, b, hb.symm, 0, k, hd⟩, ?_⟩
  rintro _ ⟨b, c, hbc, i, j, rfl⟩
  exact (packed_of_square adm sel per hu hs).2 b c hbc i j

theorem optimum_iff_square (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : ∀ b, lat (U b)) :
    IsLeast (between g U) clearance ↔
      ∃ e : Equiv.Perm HistoryBits, ∀ b, ratio (U origin) (U b) = label (e b) := by
  refine ⟨fun h => best_label adm sel per ⟨hu, ?_⟩, square_attains adm sel per hu⟩
  exact fun b c hbc i j => h.2 ⟨b, c, hbc, i, j, rfl⟩

/-- R101. W zbiorze długości cięciw minimum jest dodatnie i osiągnięte. -/
theorem packed_length (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : packed g U) :
    IsLeast (Real.sqrt '' between g U) (2 * √(2 / 3) * sin (π / 120)) := by
  have hm := square_attains adm sel per hu.1 (best_label adm sel per hu)
  rw [← clearance_sqrt]
  refine ⟨⟨clearance, hm.1, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact sqrt_le_sqrt (hm.2 hd)

/-- R101. Ograniczenie górne ma świadka już wśród par chwil (0, k) z k < 60. -/
theorem upper_limit_first (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (u : HistoryBits → SeedPair) (h : ∀ b, lat (u b)) :
    ∃ b c, b ≠ c ∧ ∃ k : ℕ, k < 60 ∧
      d2 (direction (u b)) (direction (g^[k] (u c))) ≤ clearance := by
  by_contra! hstrict
  have hp : packed g u := by
    refine ⟨h, ?_⟩
    intro b c hbc
    apply (gap_iff adm sel per (h b) (h c)).mpr
    apply (clearance_iff_angle (div_ne_zero (sig_ne (h c)) (sig_ne (h b)))).mp
    obtain ⟨k, hk, hd⟩ := match_center adm sel per (h b) (h c)
    exact (hstrict b c hbc k hk).le.trans_eq hd
  obtain ⟨b, hb, _, k, hk, _, _, hd⟩ :=
    square_neighbor adm sel per h (best_label adm sel per hp)
  exact (hstrict origin b hb.symm k hk).ne hd.symm

/-- R101. Dla dowolnych czterech startów na zadanych równoleżnikach
pewne dwie historie w niezależnie wybranych chwilach dzieli co najwyżej
cięciwa o kwadracie `clearance`. Dopuszczamy również zbieżne historie. -/
theorem upper_limit (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (u : HistoryBits → SeedPair) (h : ∀ b, lat (u b)) :
    ∃ b c, b ≠ c ∧ ∃ i j : ℕ,
      d2 (direction (g^[i] (u b))) (direction (g^[j] (u c))) ≤ clearance := by
  obtain ⟨b, c, hbc, k, _, hd⟩ := upper_limit_first adm sel per u h
  exact ⟨b, c, hbc, 0, k, hd⟩

/-- R101. Postać granicy górnej dla długości zamiast kwadratu długości. -/
theorem upper_length (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (u : HistoryBits → SeedPair) (h : ∀ b, lat (u b)) :
    ∃ b c, b ≠ c ∧ ∃ i j : ℕ,
      √(d2 (direction (g^[i] (u b))) (direction (g^[j] (u c)))) ≤
        2 * √(2 / 3) * sin (π / 120) := by
  obtain ⟨b, c, hbc, i, j, hd⟩ := upper_limit adm sel per u h
  exact ⟨b, c, hbc, i, j, (sqrt_le_sqrt hd).trans_eq clearance_sqrt⟩

/-! ### R101 · Dwie chwile tej samej historii -/

theorem rot_compose (s t : ℝ) : rot s * rot t = rot (s + t) := by
  rw [rot_as_exp, rot_as_exp, rot_as_exp, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- R101. Wszystkie odległości wewnątrz jednej historii. Pierwszy składnik
rozróżnia parzystość chwil, drugi zależy od różnicy faz tarczy. -/
theorem same_history_formula (adm : Admissible g w) (sel : ReadsF g w)
    (hu : lat u) (i j : ℕ) :
    d2 (direction (g^[i] u)) (direction (g^[j] u)) =
      ((-1 : ℝ) ^ i - (-1) ^ j) ^ 2 / 3 +
        4 / 3 * (1 - cos (2 * ((j : ℝ) - i) * w)) := by
  have hc : blochC (g^[j] u) = rot (2 * ((j : ℝ) - i) * w) * blochC (g^[i] u) := by
    rw [iter_c adm, iter_c adm, phaseStep, ← pow_mul, ← pow_mul, rot_power, rot_power,
      ← mul_assoc, rot_compose]
    push_cast
    ring_nf
  rw [phase_distance (lat_iter adm sel hu i) hc, iter_x sel, iter_x sel, ← sub_mul, mul_pow,
    show blochX u ^ 2 = 1 / 3 by linarith [hu.2]]
  ring

theorem same_clock_iff (adm : Admissible g w) (per : orderOf (phaseStep w) = 60)
    (hu : lat u) (i j : ℕ) :
    blochC (g^[i] u) = blochC (g^[j] u) ↔ i % 60 = j % 60 := by
  have hf := (IsPrimitiveRoot.iff_orderOf.mpr per).isOfFinOrder (by decide)
  have hm : phaseStep w ^ i = phaseStep w ^ j ↔ i % 60 = j % 60 := by
    rw [hf.pow_inj_mod, per]
  rw [iter_c adm, iter_c adm, ← hm]
  exact ⟨fun h => mul_right_cancel₀ (lat_c_ne hu) h, fun h => by rw [h]⟩

/-- R101. Kierunek wraca dokładnie dla równych reszt modulo 60. -/
theorem same_direction_iff (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : lat u) (i j : ℕ) :
    direction (g^[i] u) = direction (g^[j] u) ↔ i % 60 = j % 60 := by
  rw [← same_clock_iff adm per hu]
  constructor
  · intro h
    exact Complex.ext (congrArg (fun p => p.2.2) h) (congrArg (fun p => p.2.1) h)
  · intro hc
    have hs := (signature_iter adm sel per u i).trans (signature_iter adm sel per u j).symm
    rw [hc] at hs
    have hx := Complex.ofReal_injective
      (mul_right_cancel₀ (pow_ne_zero 30 (lat_c_ne (lat_iter adm sel hu j))) hs)
    rw [direction, direction, hc, hx]

/-- R101. Najmniejszy niezerowy kąt pierwiastka stopnia 30 z jedności
wynosi co najmniej 2π/30. Hipoteza z ≠ 1 wyklucza powrót po pełnym okresie. -/
theorem nonzero_turn {z : ℂ} (hz : ‖z‖ = 1) (hp : z ^ 30 = 1) (hne : z ≠ 1) :
    π / 15 ≤ |z.arg| := by
  by_contra! h
  have ha := abs_lt.mp h
  have hc : cos (30 * z.arg) = 1 := by
    rw [power_thirty hz] at hp
    simpa only [rot, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.one_re]
      using congrArg Complex.re hp
  have he := (cos_eq_one_iff_of_lt_of_lt
    (show -(2 * π) < 30 * z.arg by linarith [ha.1])
    (show 30 * z.arg < 2 * π by linarith [ha.2])).mp hc
  have hzero : z.arg = 0 := by linarith
  apply hne
  calc
    z = rot z.arg := (rot_arg_unit hz).symm
    _ = 1 := by simp [hzero, rot]

theorem clearance_lt_internal : clearance < 4 / 3 * (1 - cos (π / 15)) := by
  have h := cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ π / 60 by positivity) (show π / 15 ≤ π by linarith [pi_pos])
    (by linarith [pi_pos])
  unfold clearance
  linarith

/-- R101. Dowolne dwie różne chwile jednej historii w obrębie cyklu
dzieli co najmniej cięciwa dla kąta π/15 na tym samym równoleżniku. -/
theorem same_history_lower (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : lat u) {i j : ℕ} (hne : i % 60 ≠ j % 60) :
    4 / 3 * (1 - cos (π / 15)) ≤ d2 (direction (g^[i] u)) (direction (g^[j] u)) := by
  have hi := lat_iter adm sel hu i
  have hj := lat_iter adm sel hu j
  rcases lat_axis hi hj with he | he
  · have hnot : blochC (g^[j] u) / blochC (g^[i] u) ≠ 1 := by
      intro h
      exact hne ((same_clock_iff adm per hu i j).mp ((div_eq_one_iff_eq (lat_c_ne hi)).mp h).symm)
    have hp : (blochC (g^[j] u) / blochC (g^[i] u)) ^ 30 = 1 := by
      rw [← same_axis_ratio hi he, ratio_iter adm sel per, ratio_self hu]
    have h := nonzero_turn (clock_ratio_unit hi hj) hp hnot
    have hc := cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi _) h
    rw [cos_abs] at hc
    rw [same_axis_distance hi hj he]
    linarith
  · have hc : 0 < cos (π / 15) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    linarith [opposite_axis_lower hi he]

theorem same_history_strict (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : lat u) {i j : ℕ} (hne : i % 60 ≠ j % 60) :
    clearance < d2 (direction (g^[i] u)) (direction (g^[j] u)) :=
  clearance_lt_internal.trans_le (same_history_lower adm sel per hu hne)

/-- R101. Dokładne minimum wewnątrz historii jest większe od optimum
między historiami. Osiąga je przesunięcie o 12° przy zachowaniu znaku X. -/
theorem same_history_minimum (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : lat u) :
    IsLeast {d : ℝ | ∃ i j : ℕ, i % 60 ≠ j % 60 ∧
        d2 (direction (g^[i] u)) (direction (g^[j] u)) = d}
      (4 / 3 * (1 - cos (π / 15))) := by
  have hp : rot (π / 15) ^ 30 = ratio u u := by
    rw [ratio_self hu, rot_power, show ((30 : ℕ) : ℝ) * (π / 15) = 2 * π by push_cast; ring]
    simp [rot]
  obtain ⟨k, hk, hx, hc⟩ := match_phase adm sel per hu hu hp
  have hd : d2 (direction u) (direction (g^[k] u)) = 4 / 3 * (1 - cos (π / 15)) := by
    rw [phase_distance hu hc, hx, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  have hk0 : k ≠ 0 := by
    intro he
    rw [he, Function.iterate_zero_apply] at hd
    simp [d2] at hd
    linarith [clearance_pos, clearance_lt_internal]
  refine ⟨⟨0, k, by rw [Nat.mod_eq_of_lt hk]; exact hk0.symm, hd⟩, ?_⟩
  rintro _ ⟨i, j, hne, rfl⟩
  exact same_history_lower adm sel per hu hne

/-! ### R101 · Odległości i liczba kierunków na obu równoleżnikach -/

/-- R101. Obserwacja w jednej z 60 chwil każdej z czterech historii. -/
def observed (g : SeedPair → SeedPair) (u : HistoryBits → SeedPair)
    (p : Place240) : ℝ × ℝ × ℝ :=
  direction (g^[p.2.val] (u p.1))

theorem observed_separation (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : packed g U) {p q : Place240} (h : p ≠ q) :
    clearance ≤ d2 (observed g U p) (observed g U q) := by
  by_cases hb : p.1 = q.1
  · have ht : p.2.val % 60 ≠ q.2.val % 60 := by
      rw [Nat.mod_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt q.2.isLt]
      exact fun he => h (Prod.ext hb (Fin.ext he))
    rw [observed, observed, hb]
    exact (same_history_strict adm sel per (hu.1 q.1) ht).le
  · exact hu.2 p.1 q.1 hb p.2.val q.2.val

theorem observed_injective (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : packed g U) :
    Function.Injective (observed g U) := by
  intro p q he
  by_contra h
  have hd := clearance_pos.trans_le (observed_separation adm sel per hu h)
  simp [he, d2] at hd

/-- R101. Dołączenie par różnych chwil tej samej historii zachowuje
minimalną długość cięciwy w całym zbiorze 240 kierunków. -/
theorem observed_minimum (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : packed g U) :
    IsLeast {d : ℝ | ∃ p q : Place240, p ≠ q ∧
        √(d2 (observed g U p) (observed g U q)) = d}
      (2 * √(2 / 3) * sin (π / 120)) := by
  obtain ⟨b, hb, _, k, hk, _, _, hd⟩ :=
    square_neighbor adm sel per hu.1 (best_label adm sel per hu)
  rw [← clearance_sqrt]
  refine ⟨⟨(origin, 0), (b, ⟨k, hk⟩), fun he => hb (congrArg Prod.fst he).symm,
    congrArg Real.sqrt hd⟩, ?_⟩
  rintro _ ⟨p, q, h, rfl⟩
  exact sqrt_le_sqrt (observed_separation adm sel per hu h)

theorem reverse_time_axis (sel : ReadsF g w) (u : HistoryBits → SeedPair) (p : Place240) :
    (observed g u (p.1, p.2.rev)).1 = -(observed g u p).1 := by
  have hpow : (-1 : ℝ) ^ p.2.rev.val = -(-1 : ℝ) ^ p.2.val := by
    apply mul_right_cancel₀ (pow_ne_zero p.2.val (by norm_num : (-1 : ℝ) ≠ 0))
    rw [← pow_add, neg_mul, ← mul_pow,
      show p.2.rev.val + p.2.val = 59 by rw [Fin.val_rev]; omega]
    norm_num
  simp only [observed, direction, iter_x sel, hpow, neg_mul]

/-- R101. Na każdym z dwóch równoleżników leży dokładnie 120 różnych
kierunków. Odwrócenie numeracji chwil wymienia znaki X, a odstęp
dodatni zapewnia różnowartościowość odczytu. -/
theorem latitude_counts (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : packed g U) :
    ((Finset.univ.filter fun p => 0 < (observed g U p).1).image (observed g U)).card = 120 ∧
    ((Finset.univ.filter fun p => (observed g U p).1 < 0).image (observed g U)).card = 120 := by
  let pos := Finset.univ.filter fun p => 0 < (observed g U p).1
  let neg := Finset.univ.filter fun p => (observed g U p).1 < 0
  let rev : Place240 → Place240 := fun p => (p.1, p.2.rev)
  have he : pos.card = neg.card := by
    refine Finset.card_nbij' rev rev ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [show rev p = (p.1, p.2.rev) from rfl, reverse_time_axis sel]
        exact neg_neg_of_pos (Finset.mem_filter.mp hp).2⟩
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [show rev p = (p.1, p.2.rev) from rfl, reverse_time_axis sel]
        exact neg_pos.mpr (Finset.mem_filter.mp hp).2⟩
    · intro p _
      simp [rev]
    · intro p _
      simp [rev]
  have hd : Disjoint pos neg := by
    apply Finset.disjoint_left.mpr
    intro p hp hn
    exact (Finset.mem_filter.mp hp).2.asymm (Finset.mem_filter.mp hn).2
  have hall : pos ∪ neg = Finset.univ := by
    ext p
    have hn : (observed g U p).1 ≠ 0 := by
      have hx := lat_x_ne (lat_iter adm sel (hu.1 p.1) p.2.val)
      change blochX (g^[p.2.val] (U p.1)) ≠ 0
      exact_mod_cast hx
    simpa only [pos, neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true] using (lt_or_gt_of_ne hn).symm
  have hs := Finset.card_union_of_disjoint hd
  rw [hall, Finset.card_univ, card_place240] at hs
  rw [Finset.card_image_of_injective _ (observed_injective adm sel per hu),
    Finset.card_image_of_injective _ (observed_injective adm sel per hu)]
  change pos.card = 120 ∧ neg.card = 120
  omega

/-! ### R101 · Swoboda wspólnego obrotu i wyboru początków -/

theorem ratio_rotation (t : ℝ) (u v : SeedPair) : ratio (Q t u) (Q t v) = ratio u v := by
  have hn : rot t ≠ 0 := by rw [rot_as_exp]; exact Complex.exp_ne_zero _
  rw [ratio_split, ratio_split, Q_fixes_blochX, Q_fixes_blochX, Q_advances_blochC,
    Q_advances_blochC, mul_div_mul_left _ _ (pow_ne_zero 2 hn)]

/-- R101. Iloraz równy jeden dokładnie wtedy, gdy po zmianie początku
drugiej historii można uzgodnić oba kierunki. Porównujemy odczyty, bez
założenia o równości samych par zespolonych. -/
theorem ratio_one_iff (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hu : lat u) (hv : lat v) :
    ratio u v = 1 ↔ ∃ k : ℕ, k < 60 ∧ direction u = direction (g^[k] v) := by
  constructor
  · intro h
    obtain ⟨k, hk, hx, hc⟩ :=
      match_phase adm sel per hu hv (z := 1) (by rw [h, one_pow])
    refine ⟨k, hk, ?_⟩
    rw [direction, direction, hx, hc, one_mul]
  · rintro ⟨k, _, hd⟩
    have hx : blochX (g^[k] v) = blochX u := congrArg Prod.fst hd.symm
    have hc : blochC (g^[k] v) = blochC u :=
      Complex.ext (congrArg (fun p => p.2.2) hd.symm) (congrArg (fun p => p.2.1) hd.symm)
    rw [← ratio_iter adm sel per u v 0 k, Function.iterate_zero_apply, ratio, hx, hc]
    exact div_self (sig_ne hu)

end SeedCore.L2_OptimalPackingAndTetraReadout.Packing

end

/-!
## R106. Stopień odczytu czterech stałych wierzchołków

Na 120 fazach przy X = X₀ każdy kanał mierzymy rzeczywistym wielomianem
trygonometrycznym. Odległości wyznaczają rozdzielający rzut afiniczny
także dla czworościanu przesuniętego względem początku układu.
Ograniczenie stopnia dotyczy tej klasy odczytów i danego przypisania słów.
-/

noncomputable section

namespace SeedCore.L2_OptimalPackingAndTetraReadout.Degree

open SeedCore.L2_Memory240 (HistoryBits)
open SeedCore.L1_GeometricExtremaToClock (d2)
open SeedCore.L2_HistoryCoding240.Harmonic

/-- R106. Kolejność współrzędnych odczytu to X, Im C, Re C. -/
abbrev Point := ℝ × ℝ × ℝ

/-- R106. Słowo przy ustalonym znaku X₀. Pierwszy bit to parzystość
numeru pary próbek, drugi to parzystość numeru próbki. -/
def wordAt (k : ℕ) : HistoryBits :=
  (decide (k / 2 % 2 = 1), decide (k % 2 = 1))

open SeedCore.L2_OptimalPackingAndTetraReadout.Packing (label)

/-- R106. Zależność obu bitów od k odpowiada dokładnie potęgowaniu i. -/
theorem label_wordAt (k : ℕ) : label (wordAt k) = Complex.I ^ k := by
  have ha : (-1 : ℂ) ^ (k / 2) = if (wordAt k).1 then -1 else 1 := by
    rw [neg_one_pow_eq_pow_mod_two]
    rcases (show k / 2 % 2 = 0 ∨ k / 2 % 2 = 1 by omega) with h | h <;>
      simp [wordAt, h]
  have hb : Complex.I ^ (k % 2) = if (wordAt k).2 then Complex.I else 1 := by
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;> simp [wordAt, h]
  conv_rhs => rw [show k = 2 * (k / 2) + k % 2 by omega, pow_add, pow_mul,
    Complex.I_sq, ha, hb]
  rfl

/-- R106. Przy X = X₀ odczyt Y to harmoniczna 30, a Y² to harmoniczna 60. -/
theorem phase_label (k : ℕ) :
    (zeta ^ k) ^ 30 = label (wordAt k) ∧ (zeta ^ k) ^ 60 = label (wordAt k) ^ 2 := by
  have h : (zeta ^ k) ^ 30 = label (wordAt k) := by
    rw [pow_right_comm, zeta_thirty, label_wordAt]
  exact ⟨h, by rw [← h, ← pow_mul (zeta ^ k) 30 2]⟩

/-- R106. Sześć równych kwadratów odległości, bez założenia o środku. -/
def regularFour (p : HistoryBits → Point) : Prop :=
  ∀ b c : HistoryBits, b ≠ c → d2 (p b) (p c) = 8 / 3

/-- R106. Rzut skalarny w przestrzeni odczytu. -/
def scalar (w q : Point) : ℝ := w.1 * q.1 + w.2.1 * q.2.1 + w.2.2 * q.2.2

/-- R106. Różnica środków przeciwległych krawędzi (1, -1) i (i, -i). -/
def pairAxis (p : HistoryBits → Point) : Point :=
  (1 / 2 : ℝ) • (p (false, false) + p (true, false) - p (false, true) - p (true, true))

/-- R106. Poprawka na położenie czworościanu względem początku układu. -/
def pairThreshold (p : HistoryBits → Point) : ℝ :=
  (d2 (p (false, false)) 0 + d2 (p (true, false)) 0 -
    d2 (p (false, true)) 0 - d2 (p (true, true)) 0) / 4

/-- R106. Wyrazy kwadratowe w q redukują się w różnicy sum czterech cięciw. -/
theorem pair_contrast (p : HistoryBits → Point) (q : Point) :
    scalar (pairAxis p) q - pairThreshold p =
      (d2 q (p (false, true)) + d2 q (p (true, true)) -
        d2 q (p (false, false)) - d2 q (p (true, false))) / 4 := by
  simp only [pairAxis, pairThreshold, scalar, d2, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
    smul_eq_mul]
  ring

/-- R106. Dokładne wartości rozdzielają dwie pary etykiet według drugiego bitu. -/
theorem pair_values {p : HistoryBits → Point} (t : regularFour p) (b : HistoryBits) :
    scalar (pairAxis p) (p b) - pairThreshold p = if b.2 then -2 / 3 else 2 / 3 := by
  have h (c : HistoryBits) : d2 (p b) (p c) = if b = c then 0 else 8 / 3 := by
    split
    · subst c
      simp [d2]
    · exact t b c (by assumption)
  rw [pair_contrast, h, h, h, h]
  rcases b with ⟨a, c⟩
  cases a <;> cases c <;> norm_num

/-- R106. Dla dowolnego położenia istnieje jeden rzut i jeden stały próg. -/
theorem separate_pairs_affine {p : HistoryBits → Point} (t : regularFour p) :
    ∃ (w : Point) (τ : ℝ), ∀ b : HistoryBits,
      scalar w (p b) - τ = if b.2 then -2 / 3 else 2 / 3 :=
  ⟨pairAxis p, pairThreshold p, pair_values t⟩

/-- R106. Na sferze jednostkowej próg jest zerowy i wystarcza rzut liniowy. -/
theorem separate_pairs {p : HistoryBits → Point} (t : regularFour p)
    (hu : ∀ b, d2 (p b) 0 = 1) :
    ∃ w : Point, ∀ b : HistoryBits, scalar w (p b) = if b.2 then -2 / 3 else 2 / 3 := by
  have h : pairThreshold p = 0 := by simp [pairThreshold, hu]
  exact ⟨pairAxis p, fun b => by simpa only [h, sub_zero] using pair_values t b⟩

/-- R106. Trzy współrzędne tego samego słowa są na całej siatce próbkami
wielomianów rzeczywistych stopnia co najwyżej d w sensie R94. -/
def readsAtMost (d : ℕ) (p : HistoryBits → Point) : Prop :=
  onGrid d (fun k => (p (wordAt k)).1) ∧
  onGrid d (fun k => (p (wordAt k)).2.1) ∧
  onGrid d (fun k => (p (wordAt k)).2.2)

/-- R106. Ta sama definicja stopnia służy dla dolnej i górnej granicy. -/
def belowSixty (p : HistoryBits → Point) : Prop :=
  ∃ d : ℕ, d < 60 ∧ readsAtMost d p

/-- R106. Rzut na dowolną stałą oś nie podnosi stopnia trzech kanałów. -/
theorem scalar_onGrid {p : HistoryBits → Point} {d : ℕ} (h : readsAtMost d p) (w : Point) :
    onGrid d (fun k => scalar w (p (wordAt k))) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  refine ⟨fun m => ↑w.1 * a m + ↑w.2.1 * b m + ↑w.2.2 * c m, fun k hk => ?_⟩
  rw [fourier_add, fourier_add, fourier_scale, fourier_scale, fourier_scale]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ha k hk, hb k hk, hc k hk, scalar]

/-- R106. Parzystość k zmienia znak rzutu na każdej kolejnej próbce. -/
theorem pair_signal (k : ℕ) :
    (-1 : ℝ) ^ k * (if (wordAt k).2 then -2 / 3 else 2 / 3) = 2 / 3 := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;> norm_num [wordAt, h]

/-- R106. Dowolny czworościan o sześciu kwadratach cięciw 8/3 wymaga
stopnia co najmniej 60, bez hipotezy o położeniu ani orientacji. -/
theorem tetra_degree {p : HistoryBits → Point} (t : regularFour p) : ¬ belowSixty p := by
  rintro ⟨d, hd, h⟩
  obtain ⟨w, τ, hw⟩ := separate_pairs_affine t
  apply threshold_impossible hd (scalar_onGrid h w) τ 1
  intro k _
  rw [hw, pair_signal]
  norm_num

/-- R106. Rzut z harmonicznych Y² i Y w kolejności współrzędnych SEED. -/
def project (x r : ℝ) (Y : ℂ) : Point := (x * (Y ^ 2).re, r * Y.im, r * Y.re)

/-- R106. Jedna historia zachowuje jeden wierzchołek we wszystkich chwilach. -/
def vertex (x r : ℝ) (b : HistoryBits) : Point := project x r (label b)

/-- R106. Dla X = X₀ i C = ζᵏ C₀ znormalizowane XC³⁰ odtwarza słowo
dwubitowe i jego stały wierzchołek. Oba mianowniki są niezerowe. -/
theorem at_one_sign (x r : ℝ) (k : ℕ) {X X₀ : ℝ} {C C₀ : ℂ}
    (hX₀ : X₀ ≠ 0) (hC₀ : C₀ ≠ 0) (hx : X = X₀) (hc : C = zeta ^ k * C₀) :
    let Y := (X : ℂ) * C ^ 30 / ((X₀ : ℂ) * C₀ ^ 30)
    Y = label (wordAt k) ∧ Y ^ 2 = (zeta ^ k) ^ 60 ∧
      project x r Y = vertex x r (wordAt k) := by
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hX₀) (pow_ne_zero 30 hC₀)
  have hy : (X : ℂ) * C ^ 30 / ((X₀ : ℂ) * C₀ ^ 30) = (zeta ^ k) ^ 30 := by
    rw [div_eq_iff hn, hx, hc, mul_pow]
    ring
  dsimp only
  rw [hy, (phase_label k).1]
  exact ⟨rfl, (phase_label k).2.symm, rfl⟩

/-- R106. Drugi bit wybiera znak pierwszej współrzędnej i płaszczyznę
pary, pierwszy wybiera zwrot składowej pochodzącej od Y. -/
theorem vertex_coordinates (x r : ℝ) (b : HistoryBits) :
    vertex x r b =
      if b.2 then (-x, if b.1 then -r else r, 0) else (x, 0, if b.1 then -r else r) := by
  rcases b with ⟨a, c⟩
  cases a <;> cases c <;> simp [vertex, project, label, Complex.I_sq]

/-- R106. Wagi kwadratowe zapewniają jednostkową długość niezależnie od znaków. -/
theorem vertex_unit {x r : ℝ} (hx : x ^ 2 = 1 / 3) (hr : r ^ 2 = 2 / 3)
    (b : HistoryBits) : d2 (vertex x r b) 0 = 1 := by
  rw [vertex_coordinates]
  rcases b with ⟨a, c⟩
  cases a <;> cases c <;> norm_num [d2, hx, hr]

/-- R106. Standardowy rzut spełnia hipotezę o wszystkich sześciu cięciwach. -/
theorem vertex_regular {x r : ℝ} (hx : x ^ 2 = 1 / 3) (hr : r ^ 2 = 2 / 3) :
    regularFour (vertex x r) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  rw [vertex_coordinates, vertex_coordinates]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [d2] at h ⊢ <;> nlinarith

/-- R106. Dla standardowej projekcji nie wystarczają stopnie 0,…,59. -/
theorem vertex_degree {x r : ℝ} (hx : x ^ 2 = 1 / 3) (hr : r ^ 2 = 2 / 3) :
    ¬ belowSixty (vertex x r) :=
  tetra_degree (vertex_regular hx hr)

/-- R106. Jawne współczynniki trzech wielomianów. W pierwszym kanale
używamy x·Y², w pozostałych części rzeczywistych -ir·Y i r·Y. -/
theorem vertex_attained (x r : ℝ) : readsAtMost 60 (vertex x r) := by
  refine ⟨⟨tone 60 x, fun k _ => ?_⟩, ⟨tone 30 (↑r * -Complex.I), fun k _ => ?_⟩,
    ⟨tone 30 r, fun k _ => ?_⟩⟩
  · rw [fourier_tone (le_refl 60), (phase_label k).2]
    simp [vertex, project, Complex.mul_re]
  · rw [fourier_tone (by decide : 30 ≤ 60), (phase_label k).1, mul_assoc]
    simp [vertex, project, Complex.mul_re, Complex.mul_im]
  · rw [fourier_tone (by decide : 30 ≤ 60), (phase_label k).1]
    simp [vertex, project, Complex.mul_re]

/-- R106. Minimum w tej samej klasie trzech odczytów wynosi dokładnie 60. -/
theorem vertex_minimum {x r : ℝ} (hx : x ^ 2 = 1 / 3) (hr : r ^ 2 = 2 / 3) :
    IsLeast {d : ℕ | readsAtMost d (vertex x r)} 60 := by
  refine ⟨vertex_attained x r, ?_⟩
  intro d hd
  exact le_of_not_gt fun h => vertex_degree hx hr ⟨d, h, hd⟩

end SeedCore.L2_OptimalPackingAndTetraReadout.Degree

end

noncomputable section
namespace SeedCore.L2_OptimalPackingAndTetraReadout.Geometry

open SeedCore.L0_Seed
open SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60
open SeedCore.L1_PhaseSplitAndPeriodSignature
open SeedCore.L1_GeometricExtremaToClock
open SeedCore.L2_Memory240
open SeedCore.L2_OddAxisObstructionAndSheets
open scoped ComplexConjugate Real
open SeedCore.L2_OptimalPackingAndTetraReadout.Degree (project vertex vertex_unit vertex_regular)

open SeedCore.L2_OptimalPackingAndTetraReadout.Packing (lat label lat_iter spaced_injective label_spaced)

/-- R104. Promień poprzeczny i obie nieosobliwości na ustalonych równoleżnikach. -/
theorem transverse {u : SeedPair} (hu : lat u) :
    Complex.normSq (blochC u) = 2/3 ∧ blochX u ≠ 0 ∧ blochC u ≠ 0 := by
  have x := Packing.lat_x_ne hu
  exact ⟨by rw [Complex.normSq_eq_norm_sq, Packing.lat_radius hu],
    Complex.ofReal_ne_zero.mp x, Packing.lat_c_ne hu⟩

/-- R104. Równe niezerowe promienie i prostopadłość wymuszają przeciwne kwadraty. -/
theorem perpendicular_square {z w : ℂ} (hz : Complex.normSq z = 2/3)
    (hw : Complex.normSq w = 2/3) (hd : z.re * w.re + z.im * w.im = 0) :
    w ^ 2 = -(z ^ 2) := by
  have h : w * conj z + z * conj w = 0 := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im] <;> linarith
  have t : (2/3 : ℂ) * (w^2 + z^2) = 0 := by
    calc
      _ = (z * conj z) * w^2 + (w * conj w) * z^2 := by
          rw [Complex.mul_conj, Complex.mul_conj, hz, hw]
          push_cast
          ring
      _ = (w * conj z + z * conj w) * (w*z) := by ring
      _ = 0 := by rw [h, zero_mul]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp t).resolve_left (by norm_num))

/-- R104. Odległość chwilowa 8/3 rozdziela dwa przypadki zależnie od znaku X. -/
theorem edge_split {u v : SeedPair} (hu : lat u) (hv : lat v)
    (h : d2 (direction u) (direction v) = 8/3) :
    (blochX v = blochX u ∧ blochC v = -blochC u) ∨
    (blochX v = -blochX u ∧ blochC v ^ 2 = -(blochC u ^ 2)) := by
  have ru := (transverse hu).1
  have rv := (transverse hv).1
  rw [Complex.normSq_apply] at ru rv
  simp only [direction, d2] at h
  have xs : blochX v ^ 2 = blochX u ^ 2 := by linarith [hu.2, hv.2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp xs with e | e <;> rw [e] at h
  · left
    have a : ((blochC v).re + (blochC u).re)^2 + ((blochC v).im + (blochC u).im)^2 = 0 := by
      linarith
    have b := sq_nonneg ((blochC v).im + (blochC u).im)
    have c := sq_nonneg ((blochC v).re + (blochC u).re)
    refine ⟨e, Complex.ext ?_ ?_⟩
    · exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (by linarith))
    · exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (by linarith))
  · exact Or.inr ⟨e, perpendicular_square (transverse hu).1 (transverse hv).1 (by linarith [hu.2])⟩

/-- R104. Dla dowolnego nieparzystego m zachowane jest XC^(2m). -/
theorem edge_signature {u v : SeedPair} (hu : lat u) (hv : lat v)
    (h : d2 (direction u) (direction v) = 8/3) {m : ℕ} (hm : Odd m) :
    signature (2*m) v = signature (2*m) u := by
  unfold signature
  rw [pow_mul, pow_mul]
  rcases edge_split hu hv h with ⟨e, f⟩ | ⟨e, f⟩
  · rw [e, f, neg_sq]
  · rw [e, f, hm.neg_pow, Complex.ofReal_neg, neg_mul_neg]

/-- R104. Dla okresu 12d bierzemy m = 3d, także nieparzyste. -/
theorem edge_invariants {u v : SeedPair} (hu : lat u) (hv : lat v)
    (h : d2 (direction u) (direction v) = 8/3) {d : ℕ} (hd : Odd d) :
    signature 2 v = signature 2 u ∧ signature (6*d) v = signature (6*d) u := by
  rw [show 6*d = 2*(3*d) by ring]
  exact ⟨edge_signature hu hv h (m := 1) odd_one,
    edge_signature hu hv h ((by decide : Odd 3).mul hd)⟩

/-- R104. F(π/4) zmienia znak X i mnoży C przez i. -/
theorem quarter_dial (u : SeedPair) : blochC (F (π/4) u) = Complex.I * blochC u := by
  rw [F_advances_blochC]
  have h : rot (π/4) ^ 2 = Complex.I := by
    apply Complex.ext <;> simp only [rot, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [h]

/-- R104. Dla parzystego d pierwsza krawędź z R26 odwraca niezerową
sygnaturę XC^(6d). Hipotezy o parzystości nie można pominąć. -/
theorem edge_even_counterexample {u : SeedPair} (hu : lat u) {d : ℕ} (hd : Even d) :
    let v := F (π/4) u
    lat v ∧ d2 (direction u) (direction v) = 8/3 ∧
    signature (6*d) v = -signature (6*d) u ∧ signature (6*d) v ≠ signature (6*d) u := by
  dsimp only
  have t : Complex.I ^ (6*d) = 1 := by
    obtain ⟨k, rfl⟩ := hd
    rw [show 6*(k+k) = 4*(3*k) by ring, pow_mul, Complex.I_pow_four, one_pow]
  have eq : signature (6*d) (F (π/4) u) = -signature (6*d) u := by
    rw [signature, signature, F_negates_blochX, quarter_dial, mul_pow, t, one_mul, Complex.ofReal_neg, neg_mul]
  have he : signature (6*d) u ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (transverse hu).2.1)
      (pow_ne_zero _ (transverse hu).2.2)
  refine ⟨⟨by rw [F_preserves_normSq, hu.1], by rw [F_negates_blochX, neg_sq, hu.2]⟩,
    (tetrahedron u hu.1 hu.2).1, eq, ?_⟩
  rw [eq]
  exact neg_ne_self.mpr he

/-- R102. Odczytanie słowa nie zależy od chwili startowej ani od znaku X₀. -/
theorem label_inj : Function.Injective label := by
  exact spaced_injective label_spaced

/-- R105. Dokładnie cztery czwarte pierwiastki z jedności, bez dodatkowych etykiet. -/
theorem label_range (z : ℂ) : (∃ b, label b = z) ↔ z^4 = 1 := by
  constructor
  · rintro ⟨⟨a,b⟩, rfl⟩
    cases a <;> cases b <;> norm_num [label, Complex.I_pow_four]
    rw [(by decide : Even 4).neg_pow, Complex.I_pow_four]
  · intro h
    have e : (z^2)^2 = (1:ℂ)^2 := by rw [← pow_mul, one_pow]; exact h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with f | f
    · rw [← one_pow (M := ℂ) 2] at f
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp f with rfl | rfl
      · exact ⟨(false, false), by simp [label]⟩
      · exact ⟨(true, false), by simp [label]⟩
    · rw [← Complex.I_sq] at f
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp f with rfl | rfl
      · exact ⟨(false, true), by simp [label]⟩
      · exact ⟨(true, true), by simp [label]⟩

/-- R105. Wystarczą norma jednego punktu i równość dwóch różnych typów cięciwy.
Warunki wyznaczają kwadraty wag, pozostawiając swobodę znaków. -/
theorem unique_weights (x r : ℝ) (hu : norm3 (project x r (label (false,false))) = 1)
    (he : d2 (project x r (label (false,false))) (project x r (label (true,false))) =
      d2 (project x r (label (false,false))) (project x r (label (false,true)))) :
    3*x^2 = 1 ∧ 3*r^2 = 2 := by
  norm_num [norm3, d2, project, label] at hu he
  constructor <;> linarith

theorem projected_unit {x r : ℝ} (hx : 3*x^2 = 1) (hr : 3*r^2 = 2) (b : HistoryBits) :
    norm3 (project x r (label b)) = 1 := by
  have h := vertex_unit (x:=x) (r:=r) (by linarith) (by linarith) b
  simpa only [norm3, d2, vertex, Prod.fst_zero, Prod.snd_zero, sub_zero] using h

theorem projected_distance {x r : ℝ} (hx : 3*x^2 = 1) (hr : 3*r^2 = 2)
    (b c : HistoryBits) : d2 (project x r (label b)) (project x r (label c)) = 8/3 ↔ b ≠ c := by
  constructor
  · intro h eq
    exact d2_ne h (congrArg (fun u => project x r (label u)) eq)
  · exact vertex_regular (x:=x) (r:=r) (by linarith) (by linarith) b c

/-- R105, R107. Każda gwiazda zawiera wszystkie cztery słowa. -/
theorem stars {x r : ℝ} (hx : 3*x^2 = 1) (hr : 3*r^2 = 2) :
    RegularStars (fun p => project x r (label p.1)) eastPlace northPlace upPlace := by
  refine ⟨fun p => projected_unit hx hr p.1, ?_⟩
  rintro ⟨⟨a,b⟩, j⟩
  simp only [sixEdges, eastPlace, northPlace, upPlace, projected_distance hx hr]
  cases a <;> cases b <;> decide

/-- R105. Przy rzeczywistym odniesieniu wierzchołki zgadzają się z konstrukcją R77
po zamianie kolejności bitów w indeksie. Nie jest to izomorfizm grup ruchów. -/
theorem vertex_layer (u : SeedPair) (h : (blochC u).im = 0) (b : HistoryBits) :
    project (blochX u) (blochC u).re (label b) = layerDirection u (bitIndex (b.2,b.1)) := by
  let f := F (π/4)
  rcases b with ⟨a,b⟩
  cases a <;> cases b
  · change _ = direction u
    simp [project, label, direction, h]
  · change _ = direction (f u)
    simp [project, label, direction, f, F_negates_blochX, quarter_dial, h]
  · change _ = direction (f (f u))
    simp [project, label, direction, f, F_negates_blochX, quarter_dial, h]
  · change _ = direction (f (f (f u)))
    simp [project, label, direction, f, F_negates_blochX, quarter_dial, h]

/-- R104. Warunek R100 służy do identyfikacji kierunku w tej samej historii.
Sygnaturę zachowuje krawędź, a gałąź F i rząd identyfikują orbitę. -/
theorem edge_same_history {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) {d : ℕ} (hd : Odd d) (per : orderOf (phaseStep w) = 12*d)
    {u v : SeedPair} (hu : lat u) (hv : lat v)
    (h : d2 (direction u) (direction v) = 8/3) :
    ∃ k : ℕ, k < 12*d ∧ direction v = direction (g^[k] u) := by
  have hn : 0 < 6*d := by obtain ⟨a, rfl⟩ := hd; omega
  have hp : orderOf (phaseStep w) = 2*(6*d) := by rw [per]; ring
  have hx : blochX v ^ 2 = blochX u ^ 2 := by linarith [hu.2, hv.2]
  rw [show 12*d = 2*(6*d) by ring]
  exact (signature_class adm sel hn hp (transverse hu).2.1 (transverse hu).2.2 hx).mp
    (edge_invariants hu hv h hd).2

/-- R102. Dwie realizacje rzędu 60 z tą samą sygnaturą i wysokością co do
modułu dają tę samą orbitę kierunków, nawet gdy używają innych generatorów. -/
theorem orbit_iff {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) (per : orderOf (phaseStep w) = 60) {u v : SeedPair}
    (hu : lat u) (hv : lat v) :
    (∃ i : Fin 60, direction v = direction (g^[i.val] u)) ↔ signature 30 v = signature 30 u := by
  have xs : blochX v ^ 2 = blochX u ^ 2 := by linarith [hu.2, hv.2]
  have h := signature_class adm sel (by decide : 0 < 30) per (transverse hu).2.1
    (transverse hu).2.2 xs
  rw [h]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨j,hj,t⟩ => ⟨⟨j,hj⟩, t⟩⟩

theorem same_orbits {g f : SeedPair → SeedPair} {w t : ℝ}
    (adm : Admissible g w) (sel : ReadsF g w) (per : orderOf (phaseStep w) = 60)
    (adm' : Admissible f t) (sel' : ReadsF f t) (per' : orderOf (phaseStep t) = 60)
    {u v : SeedPair} (hu : lat u) (hv : lat v) (e : signature 30 u = signature 30 v) :
    Set.range (fun i : Fin 60 => direction (g^[i.val] u)) =
    Set.range (fun i : Fin 60 => direction (f^[i.val] v)) := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j,h⟩ := (orbit_iff adm' sel' per' hv (lat_iter adm sel hu i.val)).mpr
      ((signature_tick adm sel (by decide : 0 < 30) per u i.val).trans e)
    exact ⟨j,h.symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j,h⟩ := (orbit_iff adm sel per hu (lat_iter adm' sel' hv i.val)).mpr
      ((signature_tick adm' sel' (by decide : 0 < 30) per' v i.val).trans e.symm)
    exact ⟨j,h.symm⟩

/-- R105. Surowa sygnatura ma stały niejednostkowy moduł.
Dopiero iloraz względem odniesienia może przyjąć wartości 1, i, −1, −i. -/
theorem raw_amplitude {u : SeedPair} (hu : lat u) :
    Complex.normSq (signature 30 u) = (1/3 : ℝ) * (2/3)^30 ∧
    Complex.normSq (signature 30 u) < 1 := by
  have x : blochX u * blochX u = 1/3 := by linarith [hu.2]
  rw [signature, Complex.normSq_mul, Complex.normSq_ofReal, map_pow, x, (transverse hu).1]
  norm_num

theorem signature_live {u : SeedPair} (hu : lat u) (n : ℕ) : signature n u ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (transverse hu).2.1)
    (pow_ne_zero _ (transverse hu).2.2)

/-- R105. Na ustalonej wysokości co do modułu druga harmoniczna ilorazu
nie zależy od znaku X. Normalizacja korzysta z obu niezerowych składowych. -/
theorem harmonics {r u : SeedPair} (hr : lat r) (hx : blochX u ^ 2 = blochX r ^ 2) :
    signature 30 u / signature 30 r =
      ((blochX u : ℂ) / blochX r) * (blochC u / blochC r)^30 ∧
    (signature 30 u / signature 30 r) ^ 2 = (blochC u / blochC r)^60 := by
  have h : (blochX u : ℂ)^2 = (blochX r : ℂ)^2 := by exact_mod_cast hx
  have hx0 := Complex.ofReal_ne_zero.mpr (transverse hr).2.1
  have e : signature 30 u / signature 30 r =
      ((blochX u : ℂ) / blochX r) * (blochC u / blochC r)^30 := by
    rw [signature, signature, div_pow, div_mul_div_comm]
  refine ⟨e, ?_⟩
  rw [e, mul_pow, div_pow, h, div_self (pow_ne_zero _ hx0), one_mul, ← pow_mul]

end SeedCore.L2_OptimalPackingAndTetraReadout.Geometry
end

noncomputable section
namespace SeedCore.L2_OptimalPackingAndTetraReadout.Selection

open SeedCore.L0_Seed
open SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60
open SeedCore.L1_GeometricExtremaToClock
open scoped ComplexConjugate Real

/-- R102. Reszty generujące pełny obieg o sześćdziesięciu chwilach. -/
def generators : Finset ℕ := (Finset.range 60).filter (fun d => d.Coprime 60)

theorem generator_list :
    generators = {1,7,11,13,17,19,23,29,31,37,41,43,47,49,53,59} := by decide

theorem sixteen : generators.card = 16 := by decide

theorem primitive_step : IsPrimitiveRoot (phaseStep (π/60)) 60 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  exact precise_witness.elim fun _ e => e.2.2.2.2.1

/-- R102. Każdy obrót rzędu 60 pojawia się na liście dokładnie raz.
Liczymy kroki na tarczy, a nie rzeczywiste reprezentanty kątów. -/
theorem generator_iff (z : ℂ) : orderOf z = 60 ↔
    ∃! d : ℕ, d ∈ generators ∧ phaseStep (π/60) ^ d = z := by
  have ht := primitive_step
  constructor
  · intro h
    have hz := IsPrimitiveRoot.iff_orderOf.mpr h
    obtain ⟨i, hi, e⟩ := ht.eq_pow_of_pow_eq_one hz.pow_eq_one
    have hc : i.Coprime 60 := (ht.pow_iff_coprime (by decide) i).mp (e.symm ▸ hz)
    refine ⟨i, ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hc⟩, e⟩, ?_⟩
    rintro j ⟨hj, f⟩
    exact ht.pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hi (f.trans e.symm)
  · rintro ⟨i, ⟨hi, rfl⟩, _⟩
    exact (ht.pow_of_coprime i (Finset.mem_filter.mp hi).2).eq_orderOf.symm

/-- R102. Każda z szesnastu reszt rzeczywiście daje dopuszczalny krok F.
Orientacja zmienia kolejność przejścia przez tę samą orbitę. -/
theorem generator_angle (d : ℕ) (hd : d ∈ generators) :
    Admissible (F (d*(π/60))) (d*(π/60)) ∧ ReadsF (F (d*(π/60))) (d*(π/60)) ∧
    phaseStep (d*(π/60)) = phaseStep (π/60) ^ d ∧ orderOf (phaseStep (d*(π/60))) = 60 := by
  have ex (a : ℝ) : rot a = Complex.exp (a * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    unfold rot
    ring
  have e : phaseStep (d*(π/60)) = phaseStep (π/60) ^ d := by
    have h : rot (d*(π/60)) = rot (π/60)^d := by
      rw [ex, ex, ← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [phaseStep, phaseStep, h, ← pow_mul, mul_comm d 2, pow_mul]
  refine ⟨admissible_F _, fun _ => rfl, e, ?_⟩
  rw [e]
  exact (primitive_step.pow_of_coprime d (Finset.mem_filter.mp hd).2).eq_orderOf.symm

/-- R109. Porównujemy okresy osiągające oba maksima i mające trzy różne
czynniki pierwsze. W definicji nie ustala się z góry wartości okresu. -/
def attainable (n : ℕ) : Prop :=
  n.primeFactors.card = 3 ∧ ∃ (g : SeedPair → SeedPair) (w : ℝ) (u : SeedPair) (p q : ℕ),
    Admissible g w ∧ normSq u = 1 ∧ bestReadings g u p q ∧ orderOf (phaseStep w) = n

def shortestThree (w : ℝ) : Prop := IsLeast {n | attainable n} (orderOf (phaseStep w))

theorem least_attainable : IsLeast {n | attainable n} 60 := by
  constructor
  · obtain ⟨u,hu,_,mx,_,per,primes⟩ := precise_witness
    exact ⟨primes, F (π/60), π/60, u, 20, 15, admissible_F _, hu, mx, per⟩
  · rintro n ⟨hc, g, w, u, p, q, adm, hu, mx, rfl⟩
    exact (free_minimum adm u hu p q mx).2 hc

/-- R109. Wybór najkrótszego okresu spośród realizacji trójczynnikowych
i niezależny wybór gałęzi przez ekstrema z R79–81. -/
theorem selected {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q)
    (short : shortestThree w) :
    orderOf (phaseStep w) = 60 ∧ ReadsF g w ∧ 3 * blochX u ^ 2 = 1 ∧
    (∃! d : ℕ, d ∈ generators ∧ phaseStep (π/60) ^ d = phaseStep w) := by
  have per := IsLeast.unique short least_attainable
  have h := return_forced adm u hu p q mx
  exact ⟨per, h.1, h.2.1, (generator_iff _).mp per⟩

/-- R109. Oba maksima są osiągalne już przy dwunastu taktach, jeśli usunąć
warunek trzech czynników. Nie wyprowadzamy tego warunku z samych figur. -/
theorem shorter_example : ∃ u : SeedPair, normSq u = 1 ∧ bestReadings (F (π/12)) u 4 3 ∧
    orderOf (phaseStep (π/12)) = 12 ∧ ¬ shortestThree (π/12) := by
  obtain ⟨u,hu,mx,_,per,_,_⟩ := precise_witness
  refine ⟨u, hu, mx, per, fun h => ?_⟩
  have e := IsLeast.unique h least_attainable
  rw [per] at e
  contradiction

end SeedCore.L2_OptimalPackingAndTetraReadout.Selection
end

noncomputable section
namespace SeedCore.L2_OptimalPackingAndTetraReadout.Moves

open SeedCore.L0_Seed
open SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60
open SeedCore.L1_GeometricExtremaToClock
open SeedCore.L2_Memory240
open SeedCore.L2_OddAxisObstructionAndSheets
open scoped ComplexConjugate Real

/-- R107. Karta z R72 sprzęga niezależne kroki z przesunięciami i zmianami bitów. -/
theorem chart_moves : Function.Semiconj locate240 stepX eastPlace ∧
    Function.Semiconj locate240 stepY northPlace ∧ Function.Semiconj locate240 stepZ upPlace :=
  ⟨fun i => (locate240_equivariant i).1, fun i => (locate240_equivariant i).2.1,
    fun i => (locate240_equivariant i).2.2⟩

theorem chart_period {f : Box240 → Box240} {g : Place240 → Place240}
    (h : Function.Semiconj locate240 f g) (i : Box240) :
    Function.minimalPeriod g (locate240 i) = Function.minimalPeriod f i := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change g^[n] (locate240 i) = locate240 i ↔ f^[n] i = i
  rw [← h.iterate_right n i, locate240_injective.eq_iff]

/-- R107. Okresy dotyczą działań na miejscach, łącznie z bitami. -/
theorem periods (p : Place240) : Function.minimalPeriod eastPlace p = 6 ∧
    Function.minimalPeriod northPlace p = 4 ∧ Function.minimalPeriod upPlace p = 10 := by
  obtain ⟨i, rfl⟩ := locate240_bijective.2 p
  rw [chart_period chart_moves.1, chart_period chart_moves.2.1, chart_period chart_moves.2.2]
  exact box240_periods i

theorem reverse_by_steps (f : Place240 → Place240) (n : ℕ)
    (h : ∀ i, Function.minimalPeriod f i = n+1) :
    Function.LeftInverse (f^[n]) f ∧ Function.RightInverse (f^[n]) f := by
  have t (i : Place240) : f^[n+1] i = i := by
    rw [← h i]
    exact Function.isPeriodicPt_minimalPeriod f i
  exact ⟨fun i => t i, fun i => (Function.iterate_succ_apply' f n i).symm.trans (t i)⟩

/-- R107. Odwrotności to odpowiednio pięć, trzy i dziewięć ruchów naprzód. -/
theorem reversible : Function.Bijective eastPlace ∧ Function.Bijective northPlace ∧
    Function.Bijective upPlace := by
  have a := reverse_by_steps eastPlace 5 (fun i => (periods i).1)
  have b := reverse_by_steps northPlace 3 (fun i => (periods i).2.1)
  have c := reverse_by_steps upPlace 9 (fun i => (periods i).2.2)
  exact ⟨⟨a.1.injective, a.2.surjective⟩, ⟨b.1.injective, b.2.surjective⟩,
    c.1.injective, c.2.surjective⟩

/-- R107. Na promieniach historia i takt wyznaczają trzy przemienne ruchy. -/
theorem directions_commute : Function.Commute eastPlace northPlace ∧
    Function.Commute eastPlace upPlace ∧ Function.Commute northPlace upPlace := by
  have h (f j : Box240 → Box240) (g k : Place240 → Place240)
      (hf : Function.Semiconj locate240 f g) (hj : Function.Semiconj locate240 j k)
      (hc : Function.Commute f j) : Function.Commute g k := by
    intro p
    obtain ⟨i,rfl⟩ := locate240_bijective.2 p
    rw [← hj i, ← hf (j i), ← hf i, ← hj (f i), hc i]
  exact ⟨h _ _ _ _ chart_moves.1 chart_moves.2.1 (fun _ => rfl),
    h _ _ _ _ chart_moves.1 chart_moves.2.2 (fun _ => rfl),
    h _ _ _ _ chart_moves.2.1 chart_moves.2.2 (fun _ => rfl)⟩

/-- R107. Liczniki przyjmują wartości w przedziałach swoich minimalnych okresów. -/
def route (p : Place240) (a : Box240) : Place240 :=
  eastPlace^[a.1.val] (northPlace^[a.2.1.val] (upPlace^[a.2.2.val] p))

theorem route_difference (i j : Box240) : route (locate240 i) (j - i) = locate240 j := by
  have h₆ : ∀ a b : Fin 6, nextFin^[(b-a).val] a = b := by decide
  have h₄ : ∀ a b : Fin 4, nextFin^[(b-a).val] a = b := by decide
  have h₁₀ : ∀ a b : Fin 10, nextFin^[(b-a).val] a = b := by decide
  unfold route
  rw [← chart_moves.2.2.iterate_right _ i, ← chart_moves.2.1.iterate_right _,
    ← chart_moves.1.iterate_right _, (box240_iterates _ _).2.2, (box240_iterates _ _).2.1,
    (box240_iterates _ _).1]
  change locate240 (nextFin^[(j.1-i.1).val] i.1, nextFin^[(j.2.1-i.2.1).val] i.2.1,
    nextFin^[(j.2.2-i.2.2).val] i.2.2) = locate240 j
  rw [h₆, h₄, h₁₀]

/-- R107. Z dowolnego początku dokładnie jedna trójka reszt trafia w zadane miejsce. -/
theorem all_places (p : Place240) : Function.Bijective (route p) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, card_box240.trans card_place240.symm⟩
  intro q
  obtain ⟨i, rfl⟩ := locate240_bijective.2 p
  obtain ⟨j, rfl⟩ := locate240_bijective.2 q
  exact ⟨j-i, route_difference i j⟩

end SeedCore.L2_OptimalPackingAndTetraReadout.Moves
end

noncomputable section
namespace SeedCore.L2_OptimalPackingAndTetraReadout.Regular

open SeedCore.L0_Seed
open SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60
open SeedCore.L1_GeometricExtremaToClock
open SeedCore.L2_Memory240
open SeedCore.L2_OddAxisObstructionAndSheets
open scoped ComplexConjugate Real

/-- R107. Funkcjonał euklidesowy w kolejności współrzędnych SEED. -/
def scalar (x : Point) : Point →ₗ[ℝ] ℝ where
  toFun y := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c u := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- R107. Na sferze równym cięciwom odpowiadają równe elementy pozadiagonalne
macierzy Grama. Parametr D jest kwadratem wspólnej długości. -/
theorem gram_entry (v : Fin 4 → Point) (hn : ∀ i, norm3 (v i) = 1)
    {D : ℝ} (h : ∀ i j, i ≠ j → d2 (v i) (v j) = D) (i j : Fin 4) :
    scalar (v i) (v j) = 1 - D/2 + if i = j then D/2 else 0 := by
  have a := hn i
  have b := hn j
  unfold norm3 at a b
  change (v i).1*(v j).1 + (v i).2.1*(v j).2.1 + (v i).2.2*(v j).2.2 = _
  split_ifs with e
  · subst j
    linarith
  · have c := h i j e
    unfold d2 at c
    linarith

/-- R107. W ℝ³ cztery punkty jednostkowe o sześciu równych odległościach
albo zlewają się, albo mają D = 8/3. Nie zakładamy położenia środka figury. -/
theorem regular_chord (v : Fin 4 → Point) (hn : ∀ i, norm3 (v i) = 1)
    {D : ℝ} (h : ∀ i j, i ≠ j → d2 (v i) (v j) = D) : D = 0 ∨ D = 8/3 := by
  by_contra! hne
  have li : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have eq (i : Fin 4) : (∑ j, g j) * (1-D/2) + g i * (D/2) = 0 := by
      have t := congrArg (scalar (v i)) hg
      rw [map_sum, map_zero] at t
      simp only [map_smul, smul_eq_mul, gram_entry v hn h, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at t
      exact t
    intro i
    have cg (j : Fin 4) : g j = g i := by
      have z : (g j - g i) * (D/2) = 0 := by linarith [eq i, eq j]
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by exact div_ne_zero hne.1 (by norm_num)))
    have se : (∑ j, g j) = 4 * g i := by
      rw [Finset.sum_congr rfl (fun j _ => cg j)]
      norm_num
    have z := eq i
    rw [se] at z
    have pr : g i * (8 - 3*D) = 0 := by linarith
    exact (mul_eq_zero.mp pr).resolve_right (fun a => hne.2 (by linarith))
  have no := li.fintype_card_le_finrank
  norm_num [Point, Module.finrank_prod] at no

/-- R107. Jedna niezerowa cięciwa różna od 8/3 wyklucza każdy rozmiar
foremnej gwiazdy czterech punktów na sferze. -/
theorem excludes_all_sizes (v : Fin 4 → Point) (hn : ∀ i, norm3 (v i) = 1)
    (hne : v 0 ≠ v 1) (hbad : d2 (v 0) (v 1) ≠ 8/3) :
    ¬ ∃ D, ∀ i j, i ≠ j → d2 (v i) (v j) = D := by
  rintro ⟨D,h⟩
  have t := h 0 1 (by decide)
  rcases regular_chord v hn h with rfl | rfl
  · apply hne
    apply sub_eq_zero.mp
    apply norm3_eq_zero
    exact t
  · exact hbad t

end SeedCore.L2_OptimalPackingAndTetraReadout.Regular
end

noncomputable section

namespace SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost

open Real SeedCore.L0_Seed SeedCore.L1_GeometricExtremaToClock SeedCore.L2_Memory240

/-! ### R108. Kwadrat cięciwy w chwilowych współrzędnych kodu 240

Słowo ustala dodatkowy znak osi oraz półkrok na tarczy. Na obu końcach cięciwy
zachowujemy indeks czasu. W twierdzeniu o optymalności ta sama permutacja słów
obowiązuje we wszystkich chwilach. Faza odniesienia i znak początkowego X są dowolne. -/

/-- R108. Kierunek w kolejności SEED (X, Im C, Re C) po j taktach. -/
def position (x : ℝ) (c : ℂ) (b : HistoryBits) (j : ℕ) : ℝ × ℝ × ℝ :=
  let z := rot (π / 60) ^ (2 * j + b.2.toNat) * c
  ((-1) ^ j * (if b.1 then -1 else 1) * x, z.im, z.re)

/-- R108. Próg zmiany kwadratu długości cięciwy dla przełączenia drugiego bitu. -/
def switchingCost : ℝ := 8 * sin (π / 60) / 3

/-- R108. Jedna funkcja słów i wspólne ograniczenie dla wszystkich par słów i chwil. -/
def tolerance (x : ℝ) (c : ℂ) (f : HistoryBits → HistoryBits) (ε : ℝ) : Prop :=
  ∀ (p q : HistoryBits) (j k : ℕ),
    |d2 (position x c (f p) j) (position x c (f q) k) -
      d2 (position x c p j) (position x c q k)| ≤ ε

/-- R108. Osobna klasa sterowań dopuszcza wybór funkcji słów w zależności od chwili. -/
def timedTolerance (x : ℝ) (c : ℂ) (u : Fin 60 → HistoryBits → HistoryBits) (ε : ℝ) : Prop :=
  ∀ p q : Place240,
    |d2 (position x c (u p.2 p.1) p.2) (position x c (u q.2 q.1) q.2) -
      d2 (position x c p.1 p.2) (position x c q.1 q.2)| ≤ ε

/-- R108. Współrzędne zależą tylko od chwili modulo 60. -/
theorem position_mod_sixty (x : ℝ) (c : ℂ) (b : HistoryBits) (j : ℕ) :
    position x c b (j % 60) = position x c b j := by
  have ho : orderOf (rot (π / 60) ^ 2) = 60 := by
    simpa [SeedCore.L1_Clock12_60.phaseStep] using sampled_order (n := 60) (by decide)
  have hc : (rot (π / 60) ^ 2) ^ (j % 60) = (rot (π / 60) ^ 2) ^ j := by
    rw [← ho, pow_mod_orderOf]
  have hx : (-1 : ℝ) ^ (j % 60) = (-1 : ℝ) ^ j := by
    have h := congrArg (fun n : ℕ => (-1 : ℝ) ^ n) (Nat.mod_add_div j 60)
    simpa only [pow_add, pow_mul, show (-1 : ℝ) ^ 60 = 1 by norm_num, one_pow, mul_one] using h
  simp only [position, hx, pow_add, pow_mul, hc]

/-- R108. Test na wszystkich parach 240 miejsc jest równoważny testowi dla
dowolnych czasów naturalnych, gdy sterowanie jest stałe. -/
theorem tolerance_iff_places (x : ℝ) (c : ℂ) (f : HistoryBits → HistoryBits) (ε : ℝ) :
    tolerance x c f ε ↔ timedTolerance x c (fun _ => f) ε := by
  constructor
  · intro h p q
    exact h p.1 q.1 p.2 q.2
  · intro h p q j k
    simpa only [position_mod_sixty] using
      h (p, ⟨j % 60, Nat.mod_lt _ (by decide)⟩) (q, ⟨k % 60, Nat.mod_lt _ (by decide)⟩)

/-- R108. Rozdzielenie wkładu osi i zespolonej tarczy w metryce 3D. -/
theorem d2_clock (a b : ℝ) (z w : ℂ) :
    d2 (a, z.im, z.re) (b, w.im, w.re) = (a - b) ^ 2 + ‖z - w‖ ^ 2 := by
  simp only [d2, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- R108. Potęga półkroku daje kąt odczytu po uwzględnieniu drugiego bitu. -/
theorem dial_power (j : ℕ) (b : Bool) :
    rot (π / 60) ^ (2 * j + b.toNat) = rot ((2 * (j : ℝ) + b.toNat) * (π / 60)) := by
  have he (a : ℝ) : rot a = Complex.exp (a * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, rot, mul_comm Complex.I]
  rw [he, he, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- R108. Obrót obu końców o tę samą fazę początkową nie wpływa na cięciwę. -/
theorem transverse_chord (c : ℂ) (hc : ‖c‖ ^ 2 = 2 / 3) (a b : ℝ) :
    ‖rot a * c - rot b * c‖ ^ 2 = 4 / 3 * (1 - cos (b - a)) := by
  rw [← sub_mul, norm_mul, mul_pow, hc, Complex.sq_norm, Complex.normSq_apply, cos_sub]
  simp only [rot, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination 2 / 3 * cos_sq_add_sin_sq a + 2 / 3 * cos_sq_add_sin_sq b

/-- R108. Kwadrat cięciwy dla dowolnych słów i dowolnego odstępu czasu. -/
theorem ray_metric (x : ℝ) (c : ℂ) (hc : ‖c‖ ^ 2 = 2 / 3)
    (p q : HistoryBits) (j k : ℕ) :
    d2 (position x c p j) (position x c q k) =
      ((-1) ^ j * (if p.1 then -1 else 1) * x - (-1) ^ k * (if q.1 then -1 else 1) * x) ^ 2 +
      4 / 3 * (1 - cos (2 * ((k : ℝ) - j) * (π / 60) +
        ((q.2.toNat : ℝ) - p.2.toNat) * (π / 60))) := by
  unfold position
  rw [d2_clock, dial_power, dial_power, transverse_chord c hc]
  ring_nf

/-- R108. Składowa poprzeczna przy ćwierćobrocie odczytuje różnicę drugich bitów.
Przy piętnastu taktach znak osi jest odwrócony. -/
theorem quarter_formula (x : ℝ) (c : ℂ) (hx : 3 * x ^ 2 = 1) (hc : ‖c‖ ^ 2 = 2 / 3)
    (p q : HistoryBits) :
    d2 (position x c p 0) (position x c q 15) =
      (if p.1 = q.1 then (4 : ℝ) / 3 else 0) +
        4 / 3 * (1 + ((q.2.toNat : ℝ) - p.2.toNat) * sin (π / 60)) := by
  have hs (a b : Bool) :
      sin (((b.toNat : ℝ) - a.toNat) * (π / 60)) =
        ((b.toNat : ℝ) - a.toNat) * sin (π / 60) := by
    cases a <;> cases b <;> simp
  have ha (a b : Bool) :
      ((-1 : ℝ) ^ 0 * (if a then -1 else 1) * x -
        (-1 : ℝ) ^ 15 * (if b then -1 else 1) * x) ^ 2 =
        (if a = b then (4 : ℝ) / 3 else 0) := by
    cases a <;> cases b <;> norm_num <;> nlinarith
  rw [ray_metric x c hc, ha, show 2 * ((15 : ℕ) - (0 : ℕ) : ℝ) * (π / 60) = π / 2 by
    push_cast
    ring]
  rw [add_comm (π / 2), cos_add_pi_div_two, hs, sub_neg_eq_add]

/-! ### R108. Górna granica na wszystkich cięciwach -/

/-- R108. Półkrok leży ściśle między zerem a kątem π/6. -/
theorem sin_small : 0 < sin (π / 60) ∧ sin (π / 60) < 1 / 2 := by
  constructor
  · exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  · rw [← sin_pi_div_six]
    apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [pi_pos]

/-- R108. Dodatniość progu wyklucza bezbłędną zmianę drugiego bitu. -/
theorem switchingCost_pos : 0 < switchingCost := by
  unfold switchingCost
  exact div_pos (mul_pos (by norm_num) sin_small.1) (by norm_num)

/-- R108. Pierwszy przełącznik odbija oś X i zachowuje wszystkie odległości,
również bez założeń o skali. -/
theorem easy_switch (x : ℝ) (c : ℂ) (p q : HistoryBits) (j k : ℕ) :
    d2 (position x c (flipA p) j) (position x c (flipA q) k) =
      d2 (position x c p j) (position x c q k) := by
  have h (a : Bool) : (if !a then (-1 : ℝ) else 1) = -(if a then -1 else 1) := by
    cases a <;> simp
  unfold flipA
  simp only [position, d2]
  rw [h p.1, h q.1, mul_neg, mul_neg, neg_mul, neg_mul, neg_sub_neg, sub_sq_comm]

/-- R108. Minimalna tolerancja pierwszego przełącznika wynosi dokładnie zero. -/
theorem first_iff (x : ℝ) (c : ℂ) (ε : ℝ) : tolerance x c flipA ε ↔ 0 ≤ ε := by
  constructor
  · intro h
    exact (abs_nonneg _).trans (h (false, false) (false, false) 0 0)
  · intro h p q j k
    rwa [easy_switch, sub_self, abs_zero]

/-- R108. Dokładna zmiana kwadratu cięciwy po przełączeniu drugiego bitu.
Różnica cosinusów daje sinus odstępu czasowego i znak zależny od obu słów. -/
theorem toggle_delta (x : ℝ) (c : ℂ) (hc : ‖c‖ ^ 2 = 2 / 3)
    (p q : HistoryBits) (j k : ℕ) :
    d2 (position x c (flipB p) j) (position x c (flipB q) k) -
      d2 (position x c p j) (position x c q k) =
    switchingCost * sin (2 * ((k : ℝ) - j) * (π / 60)) * ((p.2.toNat : ℝ) - q.2.toNat) := by
  have he (a b : Bool) (t : ℝ) :
      4 / 3 * (1 - cos (t + (((!b).toNat : ℝ) - (!a).toNat) * (π / 60))) -
      4 / 3 * (1 - cos (t + ((b.toNat : ℝ) - a.toNat) * (π / 60))) =
      switchingCost * sin t * ((a.toNat : ℝ) - b.toNat) := by
    cases a <;> cases b <;> simp [cos_add, switchingCost] <;> ring
  unfold flipB
  rw [ray_metric x c hc, ray_metric x c hc, add_sub_add_left_eq_sub]
  exact he p.2 q.2 _

/-- R108. Drugi przełącznik spełnia ograniczenie na wszystkich parach i chwilach. -/
theorem toggle_cost (x : ℝ) (c : ℂ) (hc : ‖c‖ ^ 2 = 2 / 3) :
    tolerance x c flipB switchingCost := by
  intro p q j k
  have hb : |(p.2.toNat : ℝ) - q.2.toNat| ≤ 1 := by
    cases p.2 <;> cases q.2 <;> norm_num
  rw [toggle_delta x c hc, abs_mul, abs_mul, abs_of_nonneg switchingCost_pos.le]
  exact (mul_le_of_le_one_right (mul_nonneg switchingCost_pos.le (abs_nonneg _)) hb).trans
    (mul_le_of_le_one_right switchingCost_pos.le (abs_sin_le_one _))

/-- R108. Dodatkowe odbicie osi X daje ten sam błąd na każdej cięciwie. -/
theorem combined_iff (x : ℝ) (c : ℂ) (ε : ℝ) :
    tolerance x c flipAB ε ↔ tolerance x c flipB ε := by
  have h (b : HistoryBits) : flipAB b = flipA (flipB b) := rfl
  simp only [tolerance, h, easy_switch]

/-- R108. Jawny świadek osiągnięcia progu przez flipB oraz flipAB.
Każdy z dwóch wyborów pierwszego bitu a daje taką parę już w chwilach 0 i 15. -/
theorem attained (x : ℝ) (c : ℂ) (hc : ‖c‖ ^ 2 = 2 / 3) (a : Bool)
    {f : HistoryBits → HistoryBits} (hf : f = flipB ∨ f = flipAB) :
    |d2 (position x c (f (a, false)) 0) (position x c (f (a, true)) 15) -
      d2 (position x c (a, false) 0) (position x c (a, true) 15)| = switchingCost := by
  have he :
      d2 (position x c (f (a, false)) 0) (position x c (f (a, true)) 15) =
        d2 (position x c (flipB (a, false)) 0) (position x c (flipB (a, true)) 15) := by
    rcases hf with rfl | rfl
    · rfl
    · exact easy_switch x c (flipB (a, false)) (flipB (a, true)) 0 15
  rw [he, toggle_delta x c hc,
    show 2 * ((15 : ℕ) - (0 : ℕ) : ℝ) * (π / 60) = π / 2 by push_cast; ring]
  simp [abs_of_pos switchingCost_pos]

/-- R108. Dla obu przełączników zmieniających drugi bit próg jest ostry. -/
theorem toggle_iff (x : ℝ) (c : ℂ) (hc : ‖c‖ ^ 2 = 2 / 3)
    {f : HistoryBits → HistoryBits} (hf : f = flipB ∨ f = flipAB) (ε : ℝ) :
    tolerance x c f ε ↔ switchingCost ≤ ε := by
  constructor
  · intro h
    exact (attained x c hc false hf).symm.le.trans (h (false, false) (false, true) 0 15)
  · intro h
    have hg : tolerance x c flipB ε :=
      fun p q j k => (toggle_cost x c hc p q j k).trans h
    rcases hf with rfl | rfl
    · exact hg
    · exact (combined_iff x c ε).mpr hg

/-! ### R108. Dolna granica dla jednej iniekcji słów -/

/-- R108. Po utracie porządku drugich bitów (false, true) dwa różne słowa
mają po ćwierćobrocie odpowiednio mniejszy kwadrat cięciwy. -/
theorem smaller_pair (x : ℝ) (c : ℂ) (hx : 3 * x ^ 2 = 1) (hc : ‖c‖ ^ 2 = 2 / 3)
    (p q : HistoryBits) (hne : p ≠ q) (changed : p.2 ≠ false ∨ q.2 ≠ true) :
    d2 (position x c p 0) (position x c q 15) ≤ 8 / 3 - 4 / 3 * sin (π / 60) := by
  rw [quarter_formula x c hx hc]
  by_cases ha : p.1 = q.1
  · have hb : p.2 ≠ q.2 := fun h => hne (Prod.ext ha h)
    have hbits : ∀ a b : Bool, a ≠ b → (a ≠ false ∨ b ≠ true) → a = true ∧ b = false := by
      decide
    obtain ⟨hp, hq⟩ := hbits _ _ hb changed
    rw [ite_eq_left ha, hp, hq]
    norm_num
    linarith
  · rw [ite_eq_right ha]
    cases p.2 <;> cases q.2 <;> norm_num <;> linarith [sin_small.2]

/-- R108. Każda iniekcja zmieniająca gdzieś drugi bit ma konkretną parę
świadków w chwilach 0 i 15. Pierwsze bity obu słów są takie same. -/
theorem price_witness (x : ℝ) (c : ℂ) (hx : 3 * x ^ 2 = 1) (hc : ‖c‖ ^ 2 = 2 / 3)
    {f : HistoryBits → HistoryBits} (inj : Function.Injective f)
    (flips : ∃ a : HistoryBits, (f a).2 ≠ a.2) :
    ∃ a : Bool, switchingCost ≤
      |d2 (position x c (f (a, false)) 0) (position x c (f (a, true)) 15) -
       d2 (position x c (a, false) 0) (position x c (a, true) 15)| := by
  obtain ⟨⟨a, b⟩, h⟩ := flips
  have changed : (f (a, false)).2 ≠ false ∨ (f (a, true)).2 ≠ true := by
    cases b
    · exact Or.inl h
    · exact Or.inr h
  have hne : f (a, false) ≠ f (a, true) := inj.ne (by simp)
  have bound := smaller_pair x c hx hc _ _ hne changed
  refine ⟨a, le_trans ?_ (neg_le_abs _)⟩
  rw [quarter_formula x c hx hc (a, false) (a, true), switchingCost]
  norm_num
  linarith

/-- R108. Cena każdej stałej iniekcji zmieniającej drugi bit choć jednego słowa. -/
theorem price (x : ℝ) (c : ℂ) (hx : 3 * x ^ 2 = 1) (hc : ‖c‖ ^ 2 = 2 / 3)
    {f : HistoryBits → HistoryBits} (inj : Function.Injective f)
    (flips : ∃ a : HistoryBits, (f a).2 ≠ a.2) {ε : ℝ} (good : tolerance x c f ε) :
    switchingCost ≤ ε := by
  obtain ⟨a, h⟩ := price_witness x c hx hc inj flips
  exact h.trans (good (a, false) (a, true) 0 15)

/-- R108. Zmiana drugiego bitu jest permutacją słów, stałą we wszystkich chwilach. -/
def togglePerm : Equiv.Perm HistoryBits :=
  Function.Involutive.toPerm flipB (by intro b; simp [flipB])

/-- R108. Wspólna ostra granica dla trzech impulsów. Samo odwrócenie
pierwszego bitu zachowuje metrykę, co dokładniej opisuje `first_iff`. -/
theorem sharp_cost (x : ℝ) (c : ℂ) (hx : 3 * x ^ 2 = 1) (hc : ‖c‖ ^ 2 = 2 / 3) :
    tolerance x c flipA switchingCost ∧
    tolerance x c flipB switchingCost ∧
    tolerance x c flipAB switchingCost ∧
    ∀ f : Equiv.Perm HistoryBits, (∃ a : HistoryBits, (f a).2 ≠ a.2) →
      ∀ ε : ℝ, tolerance x c f ε → switchingCost ≤ ε := by
  exact ⟨(first_iff x c _).mpr switchingCost_pos.le, toggle_cost x c hc,
    (combined_iff x c _).mpr (toggle_cost x c hc),
    fun f flips _ good => price x c hx hc f.injective flips good⟩

/-- R108. Istnienie jednej permutacji słów zmieniającej gdzieś drugi bit przy
zachowaniu chwil jest równoważne osiągnięciu ostrego progu tolerancji.
Nie zakładamy znaku ε ani istnienia dopuszczalnej permutacji. -/
theorem best_switch (x : ℝ) (c : ℂ) (hx : 3 * x ^ 2 = 1) (hc : ‖c‖ ^ 2 = 2 / 3)
    (ε : ℝ) :
    (∃ f : Equiv.Perm HistoryBits, (∃ a : HistoryBits, (f a).2 ≠ a.2) ∧ tolerance x c f ε) ↔
      switchingCost ≤ ε := by
  constructor
  · rintro ⟨f, flips, good⟩
    exact price x c hx hc f.injective flips good
  · intro h
    exact ⟨togglePerm, ⟨(false, false), by decide⟩,
      (toggle_iff x c hc (f := flipB) (Or.inl rfl) ε).mpr h⟩

/-! ### R108. Granica stosowalności przy sterowaniu zależnym od chwili -/

/-- R108. Gdy przełączamy drugi bit na jednym końcu cięciwy, kąt względny
zmienia się tylko o π/60. Wynikające stąd oszacowanie wystarcza do rozdzielenia klas. -/
theorem one_end_cost (x : ℝ) (c : ℂ) (hc : ‖c‖ ^ 2 = 2 / 3)
    (p q : HistoryBits) (j k : ℕ) :
    |d2 (position x c (flipB p) j) (position x c q k) -
      d2 (position x c p j) (position x c q k)| ≤ π / 45 := by
  unfold flipB
  have h : (0 : ℝ) ≤ 4 / 3 := by norm_num
  rw [ray_metric x c hc, ray_metric x c hc, add_sub_add_left_eq_sub,
    ← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_nonneg h]
  refine (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) h).trans ?_
  rw [add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_left, abs_mul,
    abs_of_pos (by positivity : 0 < π / 60)]
  cases p.2 <;> norm_num <;> linarith

/-- R108. Sterowanie zmieniające drugi bit tylko w chwili 30 mieści się
poniżej progu dla jednej permutacji. Nie wyznaczamy optimum klasy zależnej od czasu. -/
theorem timed_counterexample (x : ℝ) (c : ℂ) (hc : ‖c‖ ^ 2 = 2 / 3) :
    π / 45 < switchingCost ∧
    ∃ u : Fin 60 → Equiv.Perm HistoryBits,
      (∀ j : Fin 60, j ≠ 30 → u j = Equiv.refl HistoryBits) ∧
      (∀ a : HistoryBits, (u 30 a).2 ≠ a.2) ∧
      (¬ ∃ f : Equiv.Perm HistoryBits, ∀ j : Fin 60, u j = f) ∧
      timedTolerance x c (fun j => u j) (π / 45) := by
  constructor
  · have hs := lt_sin_mul (x := 1 / 30) (by norm_num) (by norm_num)
    rw [show π / 2 * (1 / 30) = π / 60 by ring] at hs
    unfold switchingCost
    linarith [pi_lt_four]
  let u : Fin 60 → Equiv.Perm HistoryBits :=
    fun j => if j = 30 then togglePerm else Equiv.refl _
  refine ⟨u, fun j hj => ite_eq_right hj, ?_, ?_, ?_⟩
  · intro a
    change (!a.2) ≠ a.2
    cases a.2 <;> decide
  · rintro ⟨f, hf⟩
    have h := congrArg (fun g : Equiv.Perm HistoryBits => (g (false, false)).2)
      ((hf 0).trans (hf 30).symm)
    exact Bool.false_ne_true h
  · have hsymm (v w : ℝ × ℝ × ℝ) : d2 v w = d2 w v := by
      unfold d2
      ring
    rintro ⟨p, j⟩ ⟨q, k⟩
    dsimp only [u]
    by_cases hj : j = 30 <;> by_cases hk : k = 30
    · subst j k
      change |d2 (position x c (flipB p) 30) (position x c (flipB q) 30) -
        d2 (position x c p 30) (position x c q 30)| ≤ π / 45
      rw [toggle_delta x c hc, sub_self, mul_zero, zero_mul, sin_zero, mul_zero, zero_mul, abs_zero]
      positivity
    · rw [ite_eq_left hj, ite_eq_right hk]
      exact one_end_cost x c hc p q j k
    · rw [ite_eq_right hj, ite_eq_left hk, hsymm, hsymm (position x c p j)]
      exact one_end_cost x c hc q p k j
    · rw [ite_eq_right hj, ite_eq_right hk]
      simp only [Equiv.refl_apply, sub_self, abs_zero]
      positivity

end SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost

end

noncomputable section
namespace SeedCore.L2_OptimalPackingAndTetraReadout.Readout

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60 SeedCore.L1_GeometricExtremaToClock
open SeedCore.L1_PhaseSplitAndPeriodSignature
open SeedCore.L2_Memory240 SeedCore.L2_OddAxisObstructionAndSheets
open SeedCore.L2_HistoryCoding240 SeedCore.L2_HistoryCoding240.Code
open SeedCore.L2_OptimalPackingAndTetraReadout.Packing
open scoped Real

variable {g : SeedPair → SeedPair} {w : ℝ} {r : Reference} {z : HistoryBits → SeedPair}

/-! ### R101, R102, R104 i R105. Stan, słowo i dwa rodzaje krawędzi -/

theorem reference_lat (r : Reference) : lat r.u := ⟨r.norm_one, r.tilt⟩

theorem start_lat {u : SeedPair} {b : HistoryBits} (h : spec r b u) : lat u :=
  ⟨h.1, start_tilt r b u h⟩

theorem reference_weights (r : Reference) :
    blochX r.u ^ 2 = 1/3 ∧ (blochC r.u).re ^ 2 = 2/3 := by
  have t := (Geometry.transverse (reference_lat r)).1
  rw [Complex.normSq_apply, r.im_zero] at t
  constructor <;> linarith [r.tilt]

/-- R105. Mianownik nie znika dzięki warunkom jednostkowej referencji. -/
def history (r : Reference) (u : SeedPair) : ℂ := signature 30 u / signature 30 r.u

/-- R102. Półkrok π/60 w C daje dokładnie ćwierćobrót w Y. -/
theorem history_start (r : Reference) (b : HistoryBits) {u : SeedPair} (hu : spec r b u) :
    history r u = label b := by
  have hp : Code.zeta ^ 30 = Complex.I := Harmonic.zeta_thirty
  rw [history, div_eq_iff (Geometry.signature_live (reference_lat r) 30), signature, signature,
    hu.2.1, hu.2.2, startX, startC, mul_pow, Complex.ofReal_mul]
  rcases b with ⟨a,d⟩
  cases a <;> cases d <;> simp [label, hp] <;> ring

/-- R102, R105. Ten sam dekoder słowa dla dowolnej gałęzi odczytującej F
o rzędzie 60. Nie trzeba znać numeru taktu. -/
theorem history_code (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (r : Reference) (b : HistoryBits)
    {u : SeedPair} (hu : spec r b u) (k : ℕ) :
    history r (g^[k] u) = label b := by
  rw [history, signature_tick adm sel (by decide : 0 < 30) per]
  exact history_start r b hu

/-- R104. Zwykła krawędź kierunków łączy wyłącznie miejsca tego samego słowa.
Obie chwile mogą być różne i nie muszą leżeć w pierwszym obiegu. -/
theorem edge_same_word (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (r : Reference) (b c : HistoryBits)
    {u v : SeedPair} (hu : spec r b u) (hv : spec r c v) (j k : ℕ)
    (h : d2 (direction (g^[j] u)) (direction (g^[k] v)) = 8/3) : b = c := by
  have t := Geometry.edge_signature (lat_iter adm sel (start_lat hu) j)
    (lat_iter adm sel (start_lat hv) k) h (by decide : Odd 15)
  apply Geometry.label_inj
  rw [← history_code adm sel per r b hu j, ← history_code adm sel per r c hv k,
    history, history]
  exact congrArg (fun y => y / signature 30 r.u) t.symm

/-- R105. Współrzędne obrazu odczytu. Chwila jest tracona. -/
def image (r : Reference) (u : SeedPair) : Point :=
  Degree.project (blochX r.u) (blochC r.u).re (history r u)

/-- R105. Wierzchołek przypisany słowu, z wagami z rzeczywistej referencji. -/
def vertex (r : Reference) : HistoryBits → Point := Degree.vertex (blochX r.u) (blochC r.u).re

theorem image_eq (adm : Admissible g w) (sel : ReadsF g w) (per : orderOf (phaseStep w) = 60)
    {b : HistoryBits} {u : SeedPair} (hu : spec r b u) (k : ℕ) :
    image r (g^[k] u) = vertex r b := by
  rw [image, history_code adm sel per r b hu k]
  rfl

/-- R105. Krawędź w obrazie historii ma kwadrat 8/3 dokładnie przy różnych
słowach. Porównanie z R104 dotyczy innych współrzędnych tych samych stanów. -/
theorem image_edge (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (r : Reference) (b c : HistoryBits)
    {u v : SeedPair} (hu : spec r b u) (hv : spec r c v) (j k : ℕ) :
    d2 (image r (g^[j] u)) (image r (g^[k] v)) = 8/3 ↔ b ≠ c := by
  rw [image_eq adm sel per hu j, image_eq adm sel per hv k]
  exact Geometry.projected_distance r.tilt (r := (blochC r.u).re)
    (by linarith [(reference_weights r).2]) b c

/-- R105. Następna etykieta w porządku 1, i, −1, −i. -/
def around (b : HistoryBits) : HistoryBits := (if b.2 then !b.1 else b.1, !b.2)

/-- R105. Obrót w rzucie jest krokiem o ćwierć obrotu z odwróceniem pierwszej osi. -/
theorem project_turn (r : Reference) (b : HistoryBits) :
    let v := vertex r b
    (-v.1, v.2.2, -v.2.1) = vertex r (around b) := by
  rcases b with ⟨a,d⟩
  cases a <;> cases d <;> simp [vertex, Degree.vertex_coordinates, around]

/-- R106. Dla rzeczywistych wag odczytu stopień 60 jest zarazem konieczny
i osiągalny w klasie trzech projekcji na 120 równych próbkach przy X = X₀. -/
theorem degree_of_readout (r : Reference) :
    IsLeast {d : ℕ | Degree.readsAtMost d (vertex r)} 60 :=
  Degree.vertex_minimum (reference_weights r).1 (reference_weights r).2

/-- R101. Dowolny wybór reprezentantów czterech przygotowań realizuje kwadrat. -/
theorem start_square (hz : ∀ b, spec r b (z b)) (b : HistoryBits) :
    ratio (z origin) (z b) = label b := by
  have one : ratio r.u (z origin) = 1 :=
    (history_start r origin (hz origin)).trans (by simp [label, origin])
  rw [← ratio_rebase (reference_lat r), one, div_one]
  exact history_start r b (hz b)

/-- R101. Cięciwy są porównywane przy wszystkich niezależnych wyborach chwil. -/
theorem code_packed (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hz : ∀ b, spec r b (z b)) : packed g z :=
  packed_of_square adm sel per (fun b => start_lat (hz b)) ⟨Equiv.refl _, start_square hz⟩

/-- R101. Istnieją rzeczywiste pary amplitud realizujące optimum przy każdym
z szesnastu generatorów. Zbiór ma 240 różnych kierunków. -/
theorem pack_exists (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (r : Reference) :
    ∃ z : HistoryBits → SeedPair, (∀ b, spec r b (z b)) ∧ packed g z ∧
      Function.Injective (observed g z) ∧ IsLeast (between g z) clearance ∧
      IsLeast {d : ℝ | ∃ p q : Place240, p ≠ q ∧
        √(d2 (observed g z p) (observed g z q)) = d}
      (2 * √(2 / 3) * Real.sin (π / 120)) := by
  choose z hz using starts r
  have hp := code_packed adm sel per hz
  exact ⟨z,hz,hp, observed_injective adm sel per hp,
    square_attains adm sel per hp.1 ⟨Equiv.refl _, start_square hz⟩,
    observed_minimum adm sel per hp⟩

/-! ### R107. Te same stany, dwie geometrie i ruchy między odczytami -/

/-- R107. Stan w wybranym takcie. Nie zakładamy powrotu amplitud po obiegu. -/
def state (g : SeedPair → SeedPair) (z : HistoryBits → SeedPair) (p : Place240) : SeedPair :=
  g^[p.2.val] (z p.1)

def represents (g : SeedPair → SeedPair) (z : HistoryBits → SeedPair) (p : Place240)
    (u : SeedPair) : Prop := direction u = observed g z p

/-- R107. Wspólny dekoder w chwili wybranej z pierwszego obiegu. -/
theorem state_read (adm : Admissible g w) (sel : ReadsF g w)
    {d : ℕ} (hd : d.Coprime 60) (step : phaseStep target ^ d = phaseStep w)
    (hz : ∀ b, spec r b (z b)) (p : Place240) :
    calibrated r d (observed g z p) = p := by
  rw [observed, calibrated_read adm sel hd step r _ _ (hz p.1)]
  exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt p.2.isLt))

/-- R107. Wierzchołki z ilorazu sygnatur dają gwiazdy ze starszego twierdzenia
o czterech arkuszach, przy odpowiednim przypisaniu indeksów. -/
theorem state_stars (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hz : ∀ b, spec r b (z b)) :
    RegularStars (fun p => image r (state g z p)) eastPlace northPlace upPlace ∧
    ∀ p : Place240, image r (state g z p) = layerDirection r.u (bitIndex (p.1.2, p.1.1)) := by
  have h (p : Place240) : image r (state g z p) = vertex r p.1 :=
    image_eq adm sel per (hz p.1) p.2.val
  constructor
  · rw [funext h]
    exact Geometry.stars r.tilt (r := (blochC r.u).re) (by linarith [(reference_weights r).2])
  · intro p
    exact (h p).trans (Geometry.vertex_layer r.u r.im_zero p.1)

/-- R107. W odczycie chwilowym już krawędź wschodnia nie ma D = 8/3.
W obrazie każdej historii wszystkie sześć par sąsiadów ma D = 8/3. -/
theorem compare_readouts (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (r : Reference) (z : HistoryBits → SeedPair)
    (hz : ∀ b, spec r b (z b)) :
    Function.Injective (observed g z) ∧
    RegularStars (fun p => image r (state g z p)) eastPlace northPlace upPlace ∧
    ∀ p, d2 (observed g z p) (observed g z (eastPlace p)) ≠ 8/3 := by
  refine ⟨observed_injective adm sel per (code_packed adm sel per hz),
    (state_stars adm sel per hz).1, ?_⟩
  intro p h
  have e := edge_same_word adm sel per r p.1 (flipA p.1) (hz p.1) (hz _) p.2
    (eastPlace p).2 h
  have ne : ∀ b : HistoryBits, b ≠ flipA b := by decide
  exact ne _ e

/-- R107. Pełna czwórka chwilowa w każdym miejscu. -/
def localStar (g : SeedPair → SeedPair) (z : HistoryBits → SeedPair) (p : Place240) :
    Fin 4 → Point :=
  observed g z ∘ ![p, eastPlace p, northPlace p, upPlace p]

/-- R107. Wykluczone jest także sześć równych odległości innego rozmiaru. -/
theorem no_instant_star (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hz : ∀ b, spec r b (z b)) (p : Place240) :
    ¬ ∃ D, ∀ i j, i ≠ j → d2 (localStar g z p i) (localStar g z p j) = D := by
  obtain ⟨inj,_,bad⟩ := compare_readouts adm sel per r z hz
  have hn (q : Place240) : norm3 (observed g z q) = 1 := by
    rw [observed, norm3_direction, (iter_read adm sel _ _).2.2, (hz _).1, one_pow]
  apply Regular.excludes_all_sizes (localStar g z p) (fun i => hn _) _ (bad p)
  intro h
  have e : p = eastPlace p := inj h
  have ne : ∀ b : HistoryBits, b ≠ flipA b := by decide
  exact ne p.1 (congrArg Prod.fst e)

/-- R107. Przesunięcie środka obserwacji o j taktów działa na każdym
reprezentancie tego samego kierunku. -/
theorem advance (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hz : ∀ b, spec r b (z b))
    (p : Place240) (u : SeedPair) (hu : represents g z p u) (j : ℕ) :
    represents g z (p.1, shiftMod60 j p.2) (g^[j] u) := by
  obtain ⟨d,_,co,step⟩ := cycle_generator per
  have t : direction (g^[j] u) = direction (g^[p.2.val+j] (z p.1)) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
    obtain ⟨e,f⟩ := direction_eq_iff.mp (show direction u = direction (g^[p.2.val] (z p.1)) from hu)
    apply direction_eq_iff.mpr
    rw [(iter_read adm sel _ u).1, (iter_read adm sel _ u).2.1, e, f,
      (iter_read adm sel _ (g^[p.2.val] _)).1, (iter_read adm sel _ (g^[p.2.val] _)).2.1]
    exact ⟨rfl,rfl⟩
  change direction (g^[j] u) = direction (g^[(p.2.val+j)%60] (z p.1))
  rw [t, arbitrary_tick adm sel co step, arbitrary_tick adm sel co step,
    at_tick r _ _ (hz p.1), at_tick r _ _ (hz p.1)]
  rw [← reduce_tick r _ (d*(p.2.val+j)), ← reduce_tick r _ (d*((p.2.val+j)%60))]
  rw [Nat.mul_mod_mod]

theorem write_first (adm : Admissible g w) (hz : ∀ b, spec r b (z b))
    (p : Place240) (u : SeedPair) (hu : represents g z p u) :
    represents g z (flipA p.1, p.2) (first u) :=
  (pulse_descends (show direction u = direction (state g z p) from hu)).1.trans
    (first_transport adm r p.1 _ (hz _) _ (hz _) p.2.val)

theorem write_feedback (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hz : ∀ b, spec r b (z b))
    (p : Place240) (u : SeedPair) (hu : represents g z p u) :
    represents g z (flipB p.1, p.2) (feedback u) := by
  obtain ⟨d,_,co,step⟩ := cycle_generator per
  have h := hu
  unfold represents observed at h
  rw [arbitrary_tick adm sel co step, at_tick r _ _ (hz _)] at h
  change direction (feedback u) = direction (g^[p.2.val] (z (flipB p.1)))
  rw [feedback_position _ _ _ _ h, arbitrary_tick adm sel co step, at_tick r _ _ (hz _)]

/-- R107. Realizacja trzech ruchów na stanach. Kierunki północny i górny
wykorzystują pomiar fazy do zmiany drugiego bitu. To nie jest para stałych
izometrii wykonywanych w dowolnej chwili. -/
theorem actual_moves (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (r : Reference) (z : HistoryBits → SeedPair)
    (hz : ∀ b, spec r b (z b)) (p : Place240) (u : SeedPair) (hu : represents g z p u) :
    represents g z (eastPlace p) (first (g^[20] u)) ∧
    represents g z (northPlace p) (feedback (g^[15] u)) ∧
    represents g z (upPlace p) (first (feedback (g^[12] u))) :=
  ⟨write_first adm hz (p.1, shiftMod60 20 p.2) (g^[20] u) (advance adm sel per hz p u hu 20),
    write_feedback adm sel per hz (p.1, shiftMod60 15 p.2) (g^[15] u)
      (advance adm sel per hz p u hu 15),
    write_first adm hz (flipB p.1, shiftMod60 12 p.2) (feedback (g^[12] u))
      (write_feedback adm sel per hz (p.1, shiftMod60 12 p.2) (g^[12] u)
        (advance adm sel per hz p u hu 12))⟩

end SeedCore.L2_OptimalPackingAndTetraReadout.Readout
end

noncomputable section
namespace SeedCore.L2_OptimalPackingAndTetraReadout.Readout

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60 SeedCore.L1_GeometricExtremaToClock
open SeedCore.L1_PhaseSplitAndPeriodSignature
open SeedCore.L2_Memory240 SeedCore.L2_OddAxisObstructionAndSheets
open SeedCore.L2_HistoryCoding240 SeedCore.L2_HistoryCoding240.Code
open SeedCore.L2_OptimalPackingAndTetraReadout.Packing
open scoped Real

variable {g : SeedPair → SeedPair} {w : ℝ} {r : Reference} {z : HistoryBits → SeedPair}

/-! ### R101 i R102. Jednoznaczność po wspólnym obrocie i wyborze początków -/

theorem rotated_lat (t : ℝ) {u : SeedPair} (hu : lat u) : lat (Q t u) :=
  ⟨(Q_preserves_normSq _ _).trans hu.1, by rw [Q_fixes_blochX, hu.2]⟩

/-- R101. Ustawiamy jedną dodatnią rzeczywistą wskazówkę. Każdy obrót
stosujemy do wszystkich czterech początków jednocześnie. -/
theorem align_reference {u : SeedPair} (hu : lat u) :
    ∃ r : Reference, r.u = Q (-(blochC u).arg / 2) u := by
  let t := -(blochC u).arg / 2
  have hc : blochC (Q t u) = (‖blochC u‖ : ℂ) :=
    (Q_advances_blochC t u).trans (reference_angle (blochC u))
  have a := rotated_lat t hu
  refine ⟨⟨Q t u, a.1, a.2, ?_, ?_⟩, rfl⟩
  · rw [hc, Complex.ofReal_im]
  · rw [hc, Complex.ofReal_re]
    exact norm_pos_iff.mpr (lat_c_ne hu)

/-- R101. Warunek ostrego odstępu wymusza cztery fazy sygnatury.
R100 zamienia zgodność sygnatur przy wspólnym obrocie w rzeczywiste
przesunięcie początku na każdej z czterech orbit. -/
theorem all_optima (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) {y : HistoryBits → SeedPair} (hy : packed g y) :
    ∃ (e : Equiv.Perm HistoryBits) (r : Reference) (t : ℝ) (z : HistoryBits → SeedPair),
      r.u = Q t (y origin) ∧ (∀ b, spec r b (z b)) ∧
      ∀ b, ∃ k : ℕ, k < 60 ∧ direction (Q t (y b)) = direction (g^[k] (z (e b))) := by
  obtain ⟨e,he⟩ := best_label adm sel per hy
  obtain ⟨r,hr⟩ := align_reference (hy.1 origin)
  let t := -(blochC (y origin)).arg / 2
  choose z hz using starts r
  refine ⟨e,r,t,z,hr,hz,fun b => ?_⟩
  have h : history r (Q t (y b)) = history r (z (e b)) := by
    rw [history_start r _ (hz _)]
    change ratio r.u (Q t (y b)) = _
    rw [show r.u = Q t (y origin) from hr, ratio_rotation, he]
  have eq : signature 30 (Q t (y b)) = signature 30 (z (e b)) :=
    (div_left_inj₀ (Geometry.signature_live (reference_lat r) 30)).mp h
  obtain ⟨k,hk⟩ := (Geometry.orbit_iff adm sel per (start_lat (hz (e b)))
    (rotated_lat t (hy.1 b))).mpr eq
  exact ⟨k.val,k.isLt,hk⟩

/-- R102. Przenumerowanie chwil po jednorazowej kalibracji nie zmienia obrazu. -/
theorem code_range (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hz : ∀ b, spec r b (z b)) :
    Set.range (observed g z) = Set.range (encode r) := by
  obtain ⟨d,_,co,step⟩ := cycle_generator per
  have e (b : HistoryBits) (i : Fin 60) :
      observed g z (b,i) = encode r (b,tickMap d i) := by
    change direction (g^[i.val] (z b)) = position r b (d*i.val%60)
    rw [arbitrary_tick adm sel co step, at_tick r b _ (hz _), reduce_tick]
  ext v
  constructor
  · rintro ⟨⟨b,i⟩,rfl⟩
    exact ⟨(b,tickMap d i),(e b i).symm⟩
  · rintro ⟨⟨b,i⟩,rfl⟩
    obtain ⟨j,rfl⟩ := (tick_permutation co).1.2 i
    exact ⟨(b,j),e b j⟩

/-- R102. Po ustawieniu fazy dwie referencje różnią się co najwyżej
znakiem X. Zmiana tego znaku zamienia etykiety pierwszego bitu. -/
theorem reference_range (r s : Reference) : Set.range (encode r) = Set.range (encode s) := by
  have c : blochC r.u = blochC s.u := by
    apply Complex.ext
    · nlinarith [r.re_pos, s.re_pos, (reference_weights r).2, (reference_weights s).2]
    · rw [r.im_zero, s.im_zero]
  rcases lat_axis (reference_lat s) (reference_lat r) with e | e
  · have eq : encode r = encode s := by
      funext p
      simp only [encode, position, startX, startC, e, c]
    rw [eq]
  · have eq (b : HistoryBits) (i : Fin 60) : encode r (b,i) = encode s (flipA b,i) := by
      rcases b with ⟨a,d⟩
      cases a <;> simp [encode, position, startX, startC, flipA, e, c]
    ext v
    constructor
    · rintro ⟨⟨b,i⟩,rfl⟩
      exact ⟨(flipA b,i),(eq b i).symm⟩
    · rintro ⟨⟨b,i⟩,rfl⟩
      exact ⟨(flipA b,i),by simpa [flipA] using eq (flipA b) i⟩

theorem rotated_observation (adm : Admissible g w) (sel : ReadsF g w)
    (t : ℝ) (y : HistoryBits → SeedPair) (p : Place240) :
    direction (Q t (state g y p)) = observed g (fun b => Q t (y b)) p := by
  unfold state observed
  apply direction_eq_iff.mpr
  rw [Q_fixes_blochX, Q_advances_blochC, (iter_read adm sel _ _).1,
    (iter_read adm sel _ _).2.1, (iter_read adm sel _ _).1, (iter_read adm sel _ _).2.1,
    Q_fixes_blochX, Q_advances_blochC]
  exact ⟨rfl, mul_left_comm _ _ _⟩

/-- R102. Dla dowolnej referencji po jednym obrocie wszystkich 240 kierunków
otrzymujemy dokładnie zbiór zakodowany w R91. Nie wymaga to wspólnej chwili
początkowej czterech historii ani znajomości orientacji generatora. -/
theorem optimal_range (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) {y : HistoryBits → SeedPair} (hy : packed g y)
    (s : Reference) : ∃ t : ℝ,
      Set.range (fun p => direction (Q t (state g y p))) = Set.range (encode s) := by
  obtain ⟨e,r,t,z,_,hz,matchStart⟩ := all_optima adm sel per hy
  have each (b : HistoryBits) :
      Set.range (fun i : Fin 60 => direction (g^[i.val] (Q t (y b)))) =
      Set.range (fun i : Fin 60 => direction (g^[i.val] (z (e b)))) := by
    obtain ⟨k,_,hk⟩ := matchStart b
    exact Geometry.same_orbits adm sel per adm sel per
      (rotated_lat t (hy.1 b)) (start_lat (hz _)) ((signature_ray 30 hk).trans
        (signature_tick adm sel (by decide : 0 < 30) per _ k))
  refine ⟨t, ?_⟩
  rw [funext (rotated_observation adm sel t y), ← reference_range r s, ← code_range adm sel per hz]
  ext q
  constructor
  · rintro ⟨⟨b,i⟩,rfl⟩
    obtain ⟨j,hj⟩ := (Set.ext_iff.mp (each b) _).mp ⟨i,rfl⟩
    exact ⟨(e b,j),hj⟩
  · rintro ⟨⟨b,i⟩,rfl⟩
    obtain ⟨b,rfl⟩ := e.surjective b
    obtain ⟨j,hj⟩ := (Set.ext_iff.mp (each b) _).mpr ⟨i,rfl⟩
    exact ⟨(b,j),hj⟩

end SeedCore.L2_OptimalPackingAndTetraReadout.Readout
end

noncomputable section
namespace SeedCore.L2_OptimalPackingAndTetraReadout.Readout

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60 SeedCore.L1_GeometricExtremaToClock
open SeedCore.L1_PhaseSplitAndPeriodSignature
open SeedCore.L2_Memory240 SeedCore.L2_OddAxisObstructionAndSheets
open SeedCore.L2_HistoryCoding240 SeedCore.L2_HistoryCoding240.Code
open SeedCore.L2_OptimalPackingAndTetraReadout.Packing
open scoped Real

variable {g : SeedPair → SeedPair} {w : ℝ} {r : Reference} {z : HistoryBits → SeedPair}

/-! ### R107. Drogi stanów i drogi etykiet -/

/-- R107. Realizacja ruchu jest warunkiem na kierunkach, nie na wybranej
wspólnej fazie amplitud. Oba końce trasy mają reprezentować podane adresy. -/
def carries (g : SeedPair → SeedPair) (z : HistoryBits → SeedPair)
    (a : Place240 → Place240) (f : SeedPair → SeedPair) : Prop :=
  ∀ p u, represents g z p u → represents g z (a p) (f u)

theorem carries_iterate {a : Place240 → Place240} {f : SeedPair → SeedPair}
    (h : carries g z a f) (n : ℕ) : carries g z (a^[n]) (f^[n]) := by
  intro p u hu
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

theorem commute_at {a b : Place240 → Place240} {f j : SeedPair → SeedPair}
    (h : carries g z a f) (k : carries g z b j) (c : Function.Commute a b)
    {p : Place240} {u : SeedPair} (hu : represents g z p u) :
    direction (f (j u)) = direction (j (f u)) := by
  have t := h _ _ (k p u hu)
  rw [c p] at t
  exact Eq.trans t (Eq.symm (k _ _ (h p u hu)))

def east (g : SeedPair → SeedPair) (u : SeedPair) : SeedPair := first (g^[20] u)
def north (g : SeedPair → SeedPair) (u : SeedPair) : SeedPair := feedback (g^[15] u)
def up (g : SeedPair → SeedPair) (u : SeedPair) : SeedPair := first (feedback (g^[12] u))

/-- R107. Droga o trzech licznikach resztowych, od prawej do lewej. -/
def travel (g : SeedPair → SeedPair) (u : SeedPair) (a : Box240) : SeedPair :=
  (east g)^[a.1.val] ((north g)^[a.2.1.val] ((up g)^[a.2.2.val] u))

/-- R107. Z każdego dopuszczalnego stanu istnieje dokładnie jedna trójka
z zakresu 6 × 4 × 10 prowadząca do zadanego kierunku docelowego.
Przemienność dotyczy kierunków na kodzie. -/
theorem reachable_states (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hz : ∀ b, spec r b (z b))
    (p : Place240) (u : SeedPair) (hu : represents g z p u) :
    direction (east g (north g u)) = direction (north g (east g u)) ∧
    direction (east g (up g u)) = direction (up g (east g u)) ∧
    direction (north g (up g u)) = direction (up g (north g u)) ∧
    ∀ q : Place240, ∃! a : Box240, represents g z q (travel g u a) := by
  have a : carries g z eastPlace (east g) := fun i v h =>
    (actual_moves adm sel per r z hz i v h).1
  have b : carries g z northPlace (north g) := fun i v h =>
    (actual_moves adm sel per r z hz i v h).2.1
  have c : carries g z upPlace (up g) := fun i v h =>
    (actual_moves adm sel per r z hz i v h).2.2
  obtain ⟨ab,ac,bc⟩ := Moves.directions_commute
  refine ⟨commute_at a b ab hu, commute_at a c ac hu, commute_at b c bc hu, fun q => ?_⟩
  have route (i : Box240) : represents g z (Moves.route p i) (travel g u i) :=
    carries_iterate a i.1.val _ _ (carries_iterate b i.2.1.val _ _
      (carries_iterate c i.2.2.val p u hu))
  have inj := (compare_readouts adm sel per r z hz).1
  obtain ⟨i,rfl⟩ := (Moves.all_places p).2 q
  exact ⟨i,route i,fun j hj => (Moves.all_places p).1 (inj (Eq.trans (Eq.symm (route j)) hj))⟩

/-! ### R108. Koszt w faktycznych kierunkach dowolnej dopuszczalnej numeracji -/

/-- R108. Stała funkcja na słowach działa przy zachowaniu tego samego taktu.
Porównujemy wszystkie pary 240 kierunków, również przy różnych taktach. -/
def costAtMost (g : SeedPair → SeedPair) (z : HistoryBits → SeedPair)
    (f : HistoryBits → HistoryBits) (ε : ℝ) : Prop :=
  ∀ p q : Place240, |d2 (observed g z (f p.1,p.2)) (observed g z (f q.1,q.2)) -
    d2 (observed g z p) (observed g z q)| ≤ ε

theorem calibrated_metric (adm : Admissible g w) (sel : ReadsF g w)
    {d : ℕ} (co : d.Coprime 60) (step : phaseStep target ^ d = phaseStep w)
    (hz : ∀ b, spec r b (z b)) (b : HistoryBits) (i : Fin 60) :
    observed g z (b,i) =
      SwitchCost.position (blochX r.u) (blochC r.u) b (tickMap d i).val := by
  change direction (g^[i.val] (z b)) = _
  rw [arbitrary_tick adm sel co step, at_tick r b _ (hz b), ← reduce_tick, position_formula]
  rfl

theorem metric_iff (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hz : ∀ b, spec r b (z b))
    (f : HistoryBits → HistoryBits) (ε : ℝ) :
    costAtMost g z f ε ↔ SwitchCost.tolerance (blochX r.u) (blochC r.u) f ε := by
  obtain ⟨d,_,co,step⟩ := cycle_generator per
  have e := calibrated_metric adm sel co step hz
  rw [SwitchCost.tolerance_iff_places]
  constructor
  · rintro h ⟨a,i⟩ ⟨b,j⟩
    obtain ⟨i,rfl⟩ := (tick_permutation co).1.2 i
    obtain ⟨j,rfl⟩ := (tick_permutation co).1.2 j
    have t := h (a,i) (b,j)
    simp only [e] at t
    exact t
  · rintro h ⟨a,i⟩ ⟨b,j⟩
    simp only [e]
    exact h (a,tickMap d i) (b,tickMap d j)

/-- R108. Rzeczywista cena zmiany drugiego bitu jest niezależna od orientacji
zegara. Tylko pierwszy bit można tutaj przełączyć z zerowym kosztem. -/
theorem calibrated_cost (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) (hz : ∀ b, spec r b (z b)) (ε : ℝ) :
    (costAtMost g z flipA ε ↔ 0 ≤ ε) ∧
    (costAtMost g z flipB ε ↔ SwitchCost.switchingCost ≤ ε) ∧
    (costAtMost g z flipAB ε ↔ SwitchCost.switchingCost ≤ ε) ∧
    ((∃ f : Equiv.Perm HistoryBits, (∃ a : HistoryBits, (f a).2 ≠ a.2) ∧
      costAtMost g z f ε) ↔ SwitchCost.switchingCost ≤ ε) := by
  have hc := lat_radius (reference_lat r)
  simp only [metric_iff adm sel per hz]
  exact ⟨SwitchCost.first_iff _ _ _, SwitchCost.toggle_iff _ _ hc (.inl rfl) _,
    SwitchCost.toggle_iff _ _ hc (.inr rfl) _, SwitchCost.best_switch _ _ r.tilt hc _⟩

/-! ### R109. Synteza od obu ekstremów do świadków odczytu -/

/-- R109. Dane realizacji obejmują cztery wybrane początki, jednorazową
kalibrację, odległość optymalną, obie geometrie, ruchy i ograniczenie zapisu.
To konstrukcja możliwości jednego stanu, bez modelu jednoczesnych pól. -/
def realizes (g : SeedPair → SeedPair) (r : Reference) (z : HistoryBits → SeedPair)
    (p q : ℕ) : Prop :=
  (∀ b, spec r b (z b) ∧ bestReadings g (z b) p q) ∧
  (∃ d ∈ Selection.generators, Function.LeftInverse (calibrated r d) (observed g z)) ∧
  packed g z ∧ IsLeast (between g z) clearance ∧
  Function.Injective (observed g z) ∧
  (∀ b k, history r (g^[k] (z b)) = label b) ∧
  IsLeast {d : ℕ | Degree.readsAtMost d (vertex r)} 60 ∧
  RegularStars (fun i => image r (state g z i)) eastPlace northPlace upPlace ∧
  (∀ i, ¬ ∃ D, ∀ j k, j ≠ k → d2 (localStar g z i j) (localStar g z i k) = D) ∧
  (∀ i j, ∃! a : Box240, represents g z j (travel g (state g z i) a)) ∧
  (∀ k : ℕ, 0 < k → k < 60 →
    ((∃ a b, Switch.writes g z k a flipA ∧ Switch.writes g z k b flipB) ↔ k = 30)) ∧
  (∀ ε : ℝ, costAtMost g z flipB ε ↔ SwitchCost.switchingCost ≤ ε)

theorem realize_code (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) {p q : ℕ}
    (h : ∀ b, spec r b (z b) ∧ bestReadings g (z b) p q) : realizes g r z p q := by
  obtain ⟨d,lt,co,step⟩ := cycle_generator per
  have hz : ∀ b, spec r b (z b) := fun b => (h b).1
  have hp := code_packed adm sel per hz
  obtain ⟨inj,stars,_⟩ := compare_readouts adm sel per r z hz
  have start (i : Place240) : represents g z i (state g z i) := rfl
  exact ⟨h, ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,co⟩,
      state_read adm sel co step hz⟩,hp,
    square_attains adm sel per hp.1 ⟨Equiv.refl _, start_square hz⟩,inj,
    fun b k => history_code adm sel per r b (hz b) k,degree_of_readout r,stars,
    no_instant_star adm sel per hz,
    fun i => (reachable_states adm sel per hz i _ (start i)).2.2.2,
    write_iff adm sel per r z hz,
    fun ε => (calibrated_cost adm sel per hz ε).2.1⟩

/-- R109. Od dwóch globalnych ekstremów i najkrótszego okresu o trzech
różnych czynnikach pierwszych do realizacji. Rząd, gałąź i nachylenie
są wnioskami. Założenie o czynnikach pozostaje jawne. Wybór przesunięć,
sterowania zwrotnego i wielomianu odczytu jest częścią konstrukcji. -/
theorem seed_to_histories (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q)
    (short : Selection.shortestThree w) :
    orderOf (phaseStep w) = 60 ∧ ReadsF g w ∧ 3 * blochX u ^ 2 = 1 ∧
    (∃ (r : Reference) (z : HistoryBits → SeedPair), blochX r.u = blochX u ∧
      realizes g r z p q) ∧
    (∀ y : HistoryBits → SeedPair, (∀ a, lat (y a)) →
      ∃ b c, b ≠ c ∧ ∃ i j : ℕ, d2 (direction (g^[i] (y b))) (direction (g^[j] (y c))) ≤ clearance) ∧
    (∀ y : HistoryBits → SeedPair, packed g y →
      ∃ (e : Equiv.Perm HistoryBits) (r : Reference) (t : ℝ) (z : HistoryBits → SeedPair),
        r.u = Q t (y origin) ∧ (∀ b, spec r b (z b)) ∧
        ∀ b, ∃ k : ℕ, k < 60 ∧ direction (Q t (y b)) = direction (g^[k] (z (e b)))) := by
  obtain ⟨per,sel,tilt,_⟩ := Selection.selected adm u hu p q mx short
  obtain ⟨r,_,z,_,e,_,_,_,hz,_⟩ := code_from_maxima adm u hu p q mx per
  exact ⟨per,sel,tilt,⟨r,z,e,realize_code adm sel per hz⟩,upper_limit adm sel per,
    fun _ h => all_optima adm sel per h⟩

/-- R109. Przesłanki syntezy są spełnialne w rdzeniu. Zachowujemy te same
dwa odstępy 20 i 15 dla wszystkich czterech przygotowań. -/
theorem seed_witness :
    ∃ (u : SeedPair) (r : Reference) (z : HistoryBits → SeedPair), normSq u = 1 ∧
      bestReadings evolve u 20 15 ∧ Selection.shortestThree target ∧
      blochX r.u = blochX u ∧ realizes evolve r z 20 15 := by
  obtain ⟨u,hu,_,mx,_,_,_⟩ := precise_witness
  have hs : Selection.shortestThree target := by
    rw [Selection.shortestThree, target_order]
    exact Selection.least_attainable
  obtain ⟨r,z,e,t⟩ := (seed_to_histories (admissible_F target) u hu 20 15 mx hs).2.2.2.1
  exact ⟨u,r,z,hu,mx,hs,e,t⟩

end SeedCore.L2_OptimalPackingAndTetraReadout.Readout
end

/-! ## Kontrola aksjomatów -/

#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.packed
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.origin
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.label
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_radius
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_x_ne
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_c_ne
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.sig_ne
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_axis
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clock_ratio_unit
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_split
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_unit
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_rebase
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_self
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.half_period
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.iter_x
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.iter_c
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_iter
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.signature_iter
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_iter
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.match_phase
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.direction_chord
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.rot_as_exp
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.rot_power
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.rot_arg_unit
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.principal_rot
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.power_thirty
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.root_angle_le
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.phase_distance
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_axis_ratio
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_axis_distance
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.opposite_axis_lower
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.center_lower
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.match_center_phase
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.match_center
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.orbit_minimum
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_iff_angle
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.gap_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.length_pos
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_sq
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_pos
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_sqrt
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.label_unit
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.label_separated
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.label_spaced
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_injective
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_left
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_dot
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_im
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.three_signs
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_coords
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_antipode
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_is_label
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.force_square
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.best_label
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.packed_of_square
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.packed_iff_square
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.label_successor
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.square_neighbor_at
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.square_neighbor
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.between
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.square_attains
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.optimum_iff_square
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.packed_length
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.upper_limit_first
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.upper_limit
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.upper_length
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.rot_compose
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_history_formula
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_clock_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_direction_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.nonzero_turn
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_lt_internal
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_history_lower
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_history_strict
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_history_minimum
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.observed
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.observed_separation
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.observed_injective
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.observed_minimum
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.reverse_time_axis
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.latitude_counts
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_rotation
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_one_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.Point
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.wordAt
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.label_wordAt
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.phase_label
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.regularFour
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.scalar
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.pairAxis
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.pairThreshold
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.pair_contrast
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.pair_values
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.separate_pairs_affine
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.separate_pairs
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.readsAtMost
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.belowSixty
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.scalar_onGrid
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.pair_signal
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.tetra_degree
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.project
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.at_one_sign
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_coordinates
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_unit
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_regular
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_degree
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_attained
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_minimum
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.transverse
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.perpendicular_square
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_split
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_signature
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_invariants
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.quarter_dial
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_even_counterexample
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.label_inj
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.label_range
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.unique_weights
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.projected_unit
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.projected_distance
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.stars
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.vertex_layer
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_same_history
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.orbit_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.same_orbits
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.raw_amplitude
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.signature_live
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.harmonics
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generators
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generator_list
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.sixteen
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.primitive_step
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generator_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generator_angle
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.attainable
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.shortestThree
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.least_attainable
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.selected
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Selection.shorter_example
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Moves.chart_moves
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Moves.chart_period
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Moves.periods
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Moves.reverse_by_steps
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Moves.reversible
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Moves.directions_commute
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Moves.route
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Moves.route_difference
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Moves.all_places
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Regular.scalar
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Regular.gram_entry
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Regular.regular_chord
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Regular.excludes_all_sizes
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.position
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.switchingCost
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.tolerance
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.timedTolerance
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.position_mod_sixty
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.tolerance_iff_places
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.d2_clock
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.dial_power
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.transverse_chord
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.ray_metric
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.quarter_formula
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.sin_small
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.switchingCost_pos
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.easy_switch
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.first_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.toggle_delta
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.toggle_cost
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.combined_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.attained
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.toggle_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.smaller_pair
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.price_witness
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.price
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.togglePerm
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.sharp_cost
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.best_switch
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.one_end_cost
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.timed_counterexample
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.reference_lat
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.start_lat
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.reference_weights
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.history
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.history_start
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.history_code
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.edge_same_word
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.image
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.vertex
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.image_eq
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.image_edge
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.around
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.project_turn
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.degree_of_readout
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.start_square
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.code_packed
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.pack_exists
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.state
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.represents
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.state_read
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.state_stars
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.compare_readouts
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.localStar
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.no_instant_star
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.advance
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.write_first
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.write_feedback
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.actual_moves
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.rotated_lat
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.align_reference
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.all_optima
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.code_range
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.reference_range
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.rotated_observation
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.optimal_range
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.carries
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.carries_iterate
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.commute_at
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.east
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.north
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.up
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.travel
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.reachable_states
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.costAtMost
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.calibrated_metric
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.metric_iff
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.calibrated_cost
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.realizes
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.realize_code
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.seed_to_histories
#print axioms SeedCore.L2_OptimalPackingAndTetraReadout.Readout.seed_witness
