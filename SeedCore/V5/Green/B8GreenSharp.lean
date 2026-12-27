import SeedCore.V5.Green.B8GreenContinuum
import Mathlib.Analysis.Analytic.Uniqueness

/-! # B8.1. Ostra granica maksimum po wszystkich węzłach

Dla każdego niezerowego neutralnego wielomianu granica błędu
maksymalnego podzielonego przez h² jest ściśle dodatnia. Obliczamy
ją jako maksimum poprawki na torusie, z jawną resztą rzędu h⁴.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.L0_Seed
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq)
open Filter MeasureTheory Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι]

theorem bias_even (l : Wave) : bias (-l) = bias l := by
  have neg_four (x : ℝ) : (-x) ^ 4 = x ^ 4 := by ring
  simp [bias, eigen, quartic, radiusSq, momentum, neg_four]

theorem bias_abs (l : Wave) : |bias l| ≤ 1 / 12 := by
  by_cases h : l = 0
  · rw [h, bias, eigen_zero]
    norm_num
  have hb := bias_bounds h
  rw [abs_of_nonneg (le_trans (by norm_num) hb.1)]
  exact hb.2

/-- Norma wiodącej poprawki ma również dolne ograniczenie dla danych
neutralnych. Dowód działa w obecności wielokrotnych i przeciwnych modów. -/
theorem correction_l2 (k : ι → Wave) (c : ι → ℂ) (hf : mean (source k c) = 0) :
    1 / 36 * torusL2 (source k c) ≤ torusL2 (correction k c) ∧
    torusL2 (correction k c) ≤ 1 / 12 * torusL2 (source k c) := by
  refine ⟨?_, torus_multiplier k c bias bias_even (by norm_num) (fun i => bias_abs (k i))⟩
  let d (i : ι) := (bias (k i) : ℂ) * c i
  have hd : source k d = correction k c := by
    funext y
    simp only [source, correction, packet, d, tone, one_mul, mul_assoc, Complex.re_ofReal_mul]
  have hw (l : Wave) : |(bias l)⁻¹| ≤ 36 := by
    by_cases h : l = 0
    · norm_num [h, bias, eigen_zero]
    have hb := (bias_bounds h).1
    have hp : 0 < bias l := lt_of_lt_of_le (by norm_num) hb
    rw [abs_of_pos (inv_pos.mpr hp), inv_le_iff_one_le_mul₀ hp]
    linarith
  have he : packet k d (fun l => (bias l)⁻¹) = source k c := by
    funext y
    rw [← sub_zero (source k c y), ← hf, source_mean, packet, source, packet,
      zeroPart, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : k i = 0
    · simp [h, bias, eigen_zero, tone_const]
    have hb : 0 < bias (k i) := lt_of_lt_of_le (by norm_num) (bias_bounds h).1
    simp only [d, tone, mul_assoc, Complex.re_ofReal_mul, inv_mul_cancel_left₀ hb.ne',
      ite_eq_right h, one_mul, sub_zero]
  have h := torus_multiplier k d (fun l => (bias l)⁻¹)
    (fun l => by rw [bias_even]) (by norm_num : (0 : ℝ) ≤ 36) (fun i => hw (k i))
  rw [hd, he] at h
  linarith

/-- Na wielomianach znikanie normy całkowej oznacza znikanie wszędzie.
Po przejściu od równości prawie wszędzie na komórce do równości we
wnętrzu stosujemy zasadę identyczności dla funkcji analitycznych. -/
theorem packet_l2_pos (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ)
    (hn : packet k c w ≠ 0) : 0 < torusL2 (packet k c w) := by
  let f := packet k c w
  have ha : ContDiff ℝ ω f := packet_analytic _ _ _
  have hnn : 0 ≤ mean (fun y => f y ^ 2) := integral_nonneg fun _ => sq_nonneg _
  apply Real.sqrt_pos_of_pos
  refine hnn.lt_of_ne (fun he => hn ?_)
  have hz : (fun y => f y ^ 2) =ᵐ[volume.restrict (Set.Icc (0 : Coord) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (ha.continuous.pow 2).integrableOn_Icc).mp he.symm
  have hp : (fun _ : Fin 3 => (1 : ℝ) / 2) ∈ interior (Set.Icc (0 : Coord) 1) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply pi_Icc_mem_nhds <;> intro a <;> norm_num
  have ho : Set.EqOn (fun y => f y ^ 2) 0 (interior (Set.Icc (0 : Coord) 1)) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset hz)
      isOpen_interior (ha.continuous.pow 2).continuousOn continuous_const.continuousOn
  have h₀ : AnalyticOnNhd ℝ (0 : Coord → ℝ) Set.univ := analyticOnNhd_const
  refine ha.analyticOnNhd.eq_of_eventuallyEq h₀ (z₀ := fun _ => 1 / 2) ?_
  filter_upwards [isOpen_interior.mem_nhds hp] with y hy
  exact sq_eq_zero_iff.mp (ho hy)

/-- Supremum na całej przestrzeni jest maksimum na jednej komórce. -/
def peak (f : Coord → ℝ) := sSup (Set.range fun y => |f y|)

def reduce (y : Coord) : Coord := fun a => Int.fract (y a)

theorem phase_reduce (l : Wave) (y : Coord) : phase l (reduce y) = phase l y := by
  let z : Coord := fun a => (⌊y a⌋ : ℝ)
  have he : z + reduce y = y := funext fun a => Int.floor_add_fract _
  have h (a) : rot (momentum l a * z a) = 1 := by
    convert momentum_period (fun b => l b * ⌊y b⌋) a using 2
    simp only [momentum, z, Int.cast_mul, mul_assoc]
  have hz : phase l z = 1 := by simp only [phase, Fin.sum_univ_three, rot_add, h, one_mul]
  simpa only [phase_add, hz, one_mul] using congrArg (phase l) he

theorem packet_reduce (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) (y : Coord) :
    packet k c w (reduce y) = packet k c w y := by
  simp only [packet, tone, phase_reduce]

theorem packet_peak (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) :
    (∃ y, |packet k c w y| = peak (packet k c w)) ∧
    ∀ z, |packet k c w z| ≤ peak (packet k c w) := by
  let u := packet k c w
  have hs : (Set.Icc (0 : Coord) 1).Nonempty := ⟨0, le_rfl, fun _ => zero_le_one⟩
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn hs
    (packet_analytic k c w).continuous.abs.continuousOn
  have h (z : Coord) : |u z| ≤ |u y| := by
    have hz : reduce z ∈ Set.Icc (0 : Coord) 1 :=
      ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
    rw [show u z = u (reduce z) from (packet_reduce _ _ _ _).symm]
    exact hy hz
  have hg : IsGreatest (Set.range fun z => |u z|) |u y| :=
    ⟨⟨y, rfl⟩, by rintro _ ⟨z, rfl⟩; exact h z⟩
  have he : peak u = |u y| := hg.csSup_eq
  exact ⟨⟨y, he.symm⟩, fun z => (h z).trans_eq he.symm⟩

theorem packet_l2_le_peak (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) :
    torusL2 (packet k c w) ≤ peak (packet k c w) := by
  let f := packet k c w
  have hp := (packet_peak k c w).2
  have hn : 0 ≤ peak f := (abs_nonneg _).trans (hp 0)
  have he : mean (fun y => f y ^ 2) ≤ mean (fun _ => peak f ^ 2) := by
    apply integral_mono ((packet_analytic _ _ _).continuous.pow 2).integrableOn_Icc
      continuous_const.integrableOn_Icc
    intro y
    change packet k c w y ^ 2 ≤ peak (packet k c w) ^ 2
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hp y) 2)
  rw [mean_constant] at he
  exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq hn)

theorem correction_peak_pos (k : ι → Wave) (c : ι → ℂ)
    (hf : mean (source k c) = 0) (hn : source k c ≠ 0) :
    0 < peak (correction k c) := by
  have hs : 0 < torusL2 (source k c) := packet_l2_pos k c _ hn
  exact lt_of_lt_of_le (mul_pos (by norm_num) hs)
    ((correction_l2 k c hf).1.trans (packet_l2_le_peak k c bias))

/-- Zaokrąglenie do najbliższego węzła na torusie. Dobieramy równoważny
okresowo punkt z, aby każda odległość była co najwyżej h/2. -/
theorem nearest_packet_node (N : ℕ) (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) (y : Coord) :
    ∃ (z : Coord) (x : Grid N), packet k c w z = packet k c w y ∧
      ∀ a, |node N x a - z a| ≤ spacing N / 2 := by
  let d : Coord := fun _ => spacing N / 2
  let t := reduce (y + d)
  let q (a : Fin 3) := t a / spacing N
  have hh := spacing_pos N
  have hq (a : Fin 3) : 0 ≤ q a := div_nonneg (Int.fract_nonneg _) hh.le
  have hlt (a : Fin 3) : ⌊q a⌋₊ < N + 1 := by
    rw [Nat.floor_lt (hq a), Nat.cast_add, Nat.cast_one, show q a = t a / spacing N from rfl,
      div_lt_iff₀ hh, spacing, mul_one_div, div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
    exact Int.fract_lt_one _
  let x : Grid N := fun a => ⟨⌊q a⌋₊, hlt a⟩
  refine ⟨-d + t, x, ?_, ?_⟩
  · have he := packet_reduce k (translateAmp k c (-d)) w (y + d)
    rw [packet_translate, packet_translate, show -d + (y + d) = y by abel] at he
    exact he
  · intro a
    have hu : (⌊q a⌋₊ : ℝ) * spacing N ≤ t a := (le_div_iff₀ hh).mp (Nat.floor_le (hq a))
    have hl : t a < ((⌊q a⌋₊ : ℝ) + 1) * spacing N :=
      (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (q a))
    change |(⌊q a⌋₊ : ℝ) * spacing N - (-(spacing N / 2) + t a)| ≤ spacing N / 2
    rw [abs_le]
    constructor <;> linarith

theorem tone_symmetric (l : Wave) (b : ℂ) (y r : Coord) :
    2 * tone l b y - tone l b (y + r) - tone l b (y - r) =
      (2 - 2 * Real.cos (∑ a, momentum l a * r a)) * tone l b y := by
  simp only [tone, sub_eq_add_neg, phase_add, ← mul_assoc]
  have h : phase l (-r) = rot (-(∑ a, momentum l a * r a)) := by
    simp [phase, Finset.sum_neg_distrib]
  rw [h, show phase l r = rot (∑ a, momentum l a * r a) from rfl]
  simp only [rot, Real.cos_neg, Real.sin_neg, Complex.mul_re, Complex.add_re,
    Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem angle_sq_le (l : Wave) (r : Coord) {h : ℝ} (hr : ∀ a, |r a| ≤ h / 2) :
    (∑ a, momentum l a * r a) ^ 2 ≤ eigen l * (3 * (h / 2) ^ 2) := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (momentum l) r).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _ : Fin 3, (h / 2) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hr a) 2
    _ = _ := by simp

def roundingRate (k : ι → Wave) (c : ι → ℂ) : ℝ :=
  (∑ i, eigen (k i) * ‖c i‖) / 16

/-- Symetryczna różnica poprawki. Zniesienie wyrazu liniowego pozwala
zachować rząd czwarty także po przejściu do maksimum na kratce. -/
theorem correction_symmetric (k : ι → Wave) (c : ι → ℂ) (y r : Coord)
    {h : ℝ} (hr : ∀ a, |r a| ≤ h / 2) :
    |2 * correction k c y - correction k c (y + r) - correction k c (y - r)| ≤
      roundingRate k c * h ^ 2 := by
  simp only [correction, packet, Finset.mul_sum, ← Finset.sum_sub_distrib,
    roundingRate, Finset.sum_div, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_left_comm, ← mul_sub, ← mul_sub, tone_symmetric, abs_mul, abs_mul]
  let a := ∑ j, momentum (k i) j * r j
  have ha : |2 - 2 * Real.cos a| ≤ eigen (k i) * (3 * (h / 2) ^ 2) := by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one a] : 0 ≤ 2 - 2 * Real.cos a)]
    exact le_trans (by linarith [Real.one_sub_sq_div_two_le_cos (x := a)] :
      2 - 2 * Real.cos a ≤ a ^ 2) (angle_sq_le _ _ hr)
  refine (mul_le_mul (bias_abs (k i)) (mul_le_mul ha (tone_bound _ _ _) (abs_nonneg _)
    ((abs_nonneg _).trans ha)) (by positivity) (by norm_num)).trans_eq ?_
  ring

theorem correction_near_peak (N : ℕ) (k : ι → Wave) (c : ι → ℂ) :
    ∃ x : Grid N, peak (correction k c) ≤
      |correction k c (node N x)| + roundingRate k c * spacing N ^ 2 := by
  obtain ⟨⟨y, hy⟩, hb⟩ := packet_peak k c bias
  obtain ⟨z, x, hz, hx⟩ := nearest_packet_node N k c bias y
  let r := node N x - z
  let u := correction k c
  have he : |u z| = peak u := by rw [show u z = u y from hz]; exact hy
  have hsym : |2 * u z - u (node N x) - u (z - r)| ≤ roundingRate k c * spacing N ^ 2 := by
    have h := correction_symmetric k c z r (h := spacing N) hx
    rw [show z + r = node N x by unfold r; abel] at h
    exact h
  have ha : |2 * u z| ≤ |u (node N x)| + |u (z - r)| + roundingRate k c * spacing N ^ 2 := by
    calc
      _ = |u (node N x) + u (z - r) + (2 * u z - u (node N x) - u (z - r))| :=
        congrArg abs (by ring)
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hsym)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), he] at ha
  refine ⟨x, ?_⟩
  change peak u ≤ |u (node N x)| + roundingRate k c * spacing N ^ 2
  have hh : |u (z - r)| ≤ peak u := hb _
  linarith

def peakError (N : ℕ) (k : ι → Wave) (c : ι → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : Grid N =>
    |spacing N ^ 2 * lapGreen (sample N k c) x - inverse k c (node N x)|

/-- Błąd maksimum na węzłach oraz maksymalna wartość na torusie.
Mamy resztę rzędu h⁴ także wtedy, gdy maksimum wypada między węzłami. -/
theorem lapGreen_peak_rate {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (hs : 2 * bandwidth k ≤ N + 1) (hf : mean (source k c) = 0) :
    |peakError N k c - spacing N ^ 2 * peak (correction k c)| ≤
      (remainderRate k c + roundingRate k c) * spacing N ^ 4 := by
  let e (x : Grid N) := spacing N ^ 2 * lapGreen (sample N k c) x - inverse k c (node N x)
  let u := correction k c
  have h (x : Grid N) : |e x - spacing N ^ 2 * u (node N x)| ≤
      remainderRate k c * spacing N ^ 4 := (lapGreen_rates k c hs hf x).2
  rw [abs_le]
  constructor
  · obtain ⟨x, hx⟩ := correction_near_peak N k c
    have hm : |e x| ≤ peakError N k c := Finset.le_sup' (fun y => |e y|) (Finset.mem_univ _)
    have ht := (abs_sub_abs_le_abs_sub (spacing N ^ 2 * u (node N x)) (e x)).trans
      ((abs_sub_comm _ _).trans_le (h x))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (spacing N))] at ht
    have hp : spacing N ^ 2 * peak u ≤
        spacing N ^ 2 * (|u (node N x)| + roundingRate k c * spacing N ^ 2) :=
      mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    change -((remainderRate k c + roundingRate k c) * spacing N ^ 4) ≤
      peakError N k c - spacing N ^ 2 * peak u
    linarith
  · rw [sub_le_iff_le_add, peakError]
    apply Finset.sup'_le
    intro x _
    have ht := (abs_sub_abs_le_abs_sub _ _).trans (h x)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (spacing N))] at ht
    have hp : spacing N ^ 2 * |u (node N x)| ≤ spacing N ^ 2 * peak u :=
      mul_le_mul_of_nonneg_left ((packet_peak k c bias).2 _) (sq_nonneg _)
    have hr : 0 ≤ roundingRate k c * spacing N ^ 4 := by
      have hb (i : ι) : 0 ≤ eigen (k i) := by
        unfold eigen radiusSq
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hb i) (norm_nonneg _)) (by norm_num)) (by positivity)
    change |e x| ≤ (remainderRate k c + roundingRate k c) * spacing N ^ 4 +
      spacing N ^ 2 * peak u
    linarith

/-- Dokładny współczynnik rzędu h² w normie maksimum na zmiennych siatkach. -/
theorem lapGreen_peak_limit (k : ι → Wave) (c : ι → ℂ) (hf : mean (source k c) = 0) :
    Tendsto (fun N => peakError N k c / spacing N ^ 2) atTop (𝓝 (peak (correction k c))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (2 * bandwidth k),
    (spacing_sq_limit (remainderRate k c + roundingRate k c)).eventually
      (gt_mem_nhds hε)] with N hN hrate
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (normalized_remainder (spacing_pos N)
    (lapGreen_peak_rate k c (hN.trans (Nat.le_succ N)) hf)) hrate

/-- Każdy ustalony, niezerowy, neutralny wielomian ma dokładnie drugi rząd
zbieżności. Nie ma wymogu niezależności lub rozłączności modów. -/
theorem lapGreen_order_exact (k : ι → Wave) (c : ι → ℂ)
    (hf : mean (source k c) = 0) (hn : source k c ≠ 0) :
    0 < peak (correction k c) ∧
    Tendsto (fun N => peakError N k c / spacing N ^ 2) atTop (𝓝 (peak (correction k c))) :=
  ⟨correction_peak_pos k c hf hn, lapGreen_peak_limit k c hf⟩

end SeedCore.V5.B8Green

end
