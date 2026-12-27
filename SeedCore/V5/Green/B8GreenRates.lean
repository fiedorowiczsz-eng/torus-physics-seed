import SeedCore.V5.Green.B8GreenDispersion
import SeedCore.V5.Green.B8GreenMean

/-! # B8.1. Błąd odwrotności, poprawka główna i granica jednostajna -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open Filter Topology

variable {ι : Type} [Fintype ι]

def rate (c : ι → ℂ) : ℝ := nyquistConstant * ∑ i, ‖c i‖

def remainderRate (k : ι → Wave) (c : ι → ℂ) : ℝ :=
  Real.pi ^ 2 / 576 * ∑ i, eigen (k i) * ‖c i‖

def correction (k : ι → Wave) (c : ι → ℂ) : Coord → ℝ := packet k c bias

theorem aliasMean_eq {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (h : ∀ i, Resolved N (k i)) : aliasMean N k c = mean (source k c) := by
  rw [source_mean, aliasMean, zeroPart]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [resolved_iff_zero (h i)]

theorem sample_neutral {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (h : ∀ i, Resolved N (k i)) (hf : mean (source k c) = 0) :
    ∑ x, sample N k c x = 0 :=
  (sample_neutral_iff N k c).mpr ((aliasMean_eq k c h).trans hf)

theorem interpolant_bound {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (h : ∀ i, Resolved N (k i)) (y : Coord) :
    |interpolant N k c y - inverse k c y| ≤ rate c * spacing N ^ 2 := by
  rw [interpolant, inverse, packet, packet, ← Finset.sum_sub_distrib, rate,
    mul_right_comm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul (inverse_symbol_optimal (h i)) (tone_bound _ _ _) (abs_nonneg _)
    (mul_nonneg nyquistConstant_pos.le (sq_nonneg _))

theorem interpolant_remainder {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (h : ∀ i, Resolved N (k i)) (y : Coord) :
    |interpolant N k c y - inverse k c y - spacing N ^ 2 * correction k c y| ≤
      remainderRate k c * spacing N ^ 4 := by
  rw [interpolant, inverse, correction, packet, packet, packet, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, remainderRate,
    mul_right_comm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, ← mul_assoc, ← sub_mul, abs_mul]
  have hb := (inverse_symbol (h i)).2.2
  rw [← pow_mul] at hb
  rw [← mul_assoc]
  exact mul_le_mul hb (tone_bound _ _ _) (abs_nonneg _) ((abs_nonneg _).trans hb)

/-- Wersja z rzutem na dane neutralne obowiązuje bez warunku na średnią źródła. -/
theorem centred_rates {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (h : ∀ i, Resolved N (k i)) (x : Grid N) :
    let err := scaledGreen (spacing N) (centre (sample N k c)) x - inverse k c (node N x)
    |err| ≤ rate c * spacing N ^ 2 ∧
    |err - spacing N ^ 2 * correction k c (node N x)| ≤ remainderRate k c * spacing N ^ 4 := by
  dsimp only
  rw [scaledGreen_sample_centre]
  exact ⟨interpolant_bound k c h _, interpolant_remainder k c h _⟩

/-- Oszacowanie w każdym węźle oryginalnego operatora L5 dla dowolnego
skończonego rzeczywistego wielomianu Fouriera o średniej zero. -/
theorem lapGreen_rates {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (hs : 2 * bandwidth k ≤ N + 1) (hf : mean (source k c) = 0) (x : Grid N) :
    let err := spacing N ^ 2 * lapGreen (sample N k c) x - inverse k c (node N x)
    |err| ≤ rate c * spacing N ^ 2 ∧
    |err - spacing N ^ 2 * correction k c (node N x)| ≤ remainderRate k c * spacing N ^ 4 := by
  have h := resolved_of_bandwidth k N hs
  have he := centred_rates k c h x
  rw [centre_eq _ (sample_neutral k c h hf)] at he
  exact he

theorem spacing_sq_limit (d : ℝ) :
    Tendsto (fun N => d * spacing N ^ 2) atTop (𝓝 0) := by
  simpa using (spacing_limit.pow 2).const_mul d

theorem interpolant_limit (k : ι → Wave) (c : ι → ℂ) :
    TendstoUniformly (fun N => interpolant N k c) (inverse k c) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_resolved k, (spacing_sq_limit (rate c)).eventually
    (gt_mem_nhds hε)] with N hN hrate y
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (interpolant_bound k c hN y) hrate

theorem normalized_remainder {h e b d : ℝ} (hh : 0 < h)
    (he : |e - h ^ 2 * b| ≤ d * h ^ 4) :
    |e / h ^ 2 - b| ≤ d * h ^ 2 := by
  rw [show e / h ^ 2 - b = (e - h ^ 2 * b) / h ^ 2 by field_simp, abs_div,
    abs_of_pos (pow_pos hh 2), div_le_iff₀ (pow_pos hh 2)]
  exact he.trans_eq (by ring)

theorem interpolant_sharp_limit (k : ι → Wave) (c : ι → ℂ) :
    TendstoUniformly
      (fun N y => (interpolant N k c y - inverse k c y) / spacing N ^ 2)
      (correction k c) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_resolved k, (spacing_sq_limit (remainderRate k c)).eventually
    (gt_mem_nhds hε)] with N hN hrate y
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (normalized_remainder (spacing_pos N) (interpolant_remainder k c hN y))
    hrate

/-- Jednostajna zbieżność na zmieniającej się siatce, łącznie z profilem
błędu po podzieleniu przez h². -/
theorem lapGreen_uniform (k : ι → Wave) (c : ι → ℂ) (hf : mean (source k c) = 0) :
    ∀ ε > (0 : ℝ), ∀ᶠ N in atTop, ∀ x : Grid N,
      let err := spacing N ^ 2 * lapGreen (sample N k c) x - inverse k c (node N x)
      |err| < ε ∧ |err / spacing N ^ 2 - correction k c (node N x)| < ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (2 * bandwidth k),
    (spacing_sq_limit (rate c)).eventually (gt_mem_nhds hε),
    (spacing_sq_limit (remainderRate k c)).eventually (gt_mem_nhds hε)] with N hN h₁ h₂ x
  have hb := lapGreen_rates k c (hN.trans (Nat.le_succ N)) hf x
  exact ⟨lt_of_le_of_lt hb.1 h₁,
    lt_of_le_of_lt (normalized_remainder (spacing_pos N) hb.2) h₂⟩

section Translations

open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)

/-- Operator L5 na kolejnych przesunięciach siatki. W punkcie y rozwiązujemy
na węzłach y + hx i czytamy potencjał w węźle zerowym. -/
def translatedGreen (N : ℕ) (f : Coord → ℝ) (y : Coord) : ℝ :=
  scaledGreen (n := cube (N + 1)) (spacing N) (fun x => f (y + node N x)) 0

def translateAmp (k : ι → Wave) (c : ι → ℂ) (y : Coord) (i : ι) : ℂ :=
  c i * phase (k i) y

theorem node_zero (N : ℕ) : node N 0 = 0 := by
  funext a
  simp [node]

theorem phase_add (k : Wave) (y z : Coord) :
    phase k (y + z) = phase k y * phase k z := by
  simp only [phase, Pi.add_apply, mul_add, Finset.sum_add_distrib, rot_add]

theorem packet_translate (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) (y z : Coord) :
    packet k (translateAmp k c y) w z = packet k c w (y + z) := by
  simp only [packet, translateAmp, tone, phase_add, mul_assoc]

theorem translate_mean (k : ι → Wave) (c : ι → ℂ) (y : Coord) :
    mean (source k (translateAmp k c y)) = mean (source k c) := by
  rw [source_mean, source_mean, zeroPart, zeroPart]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k i = 0
  · rw [ite_eq_left h, ite_eq_left h, translateAmp, h]
    exact tone_const _ _
  · rw [ite_eq_right h, ite_eq_right h]

/-- W paśmie obliczenia rzeczywistego L5 na przesuniętych kratach dają
dokładnie ten sam wielomian co odwrotność z mnożnikiem kratowym. -/
theorem translatedGreen_eq {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (h : ∀ i, Resolved N (k i)) (hf : mean (source k c) = 0) :
    translatedGreen N (source k c) = interpolant N k c := by
  funext y
  have he : (fun x => source k c (y + node N x)) = sample N k (translateAmp k c y) := by
    funext x
    exact (packet_translate _ _ _ _ _).symm
  have hn := (aliasMean_eq k (translateAmp k c y) h).trans ((translate_mean k c y).trans hf)
  rw [translatedGreen, he, scaledGreen_sample, ite_eq_left hn, node_zero,
    interpolant, packet_translate, add_zero, interpolant]

/-- Jednostajna granica na całym torusie uzyskana bez stosowania interpolacji
między węzłami. Oba twierdzenia dotyczą tej samej funkcji wejściowej. -/
theorem translatedGreen_limits (k : ι → Wave) (c : ι → ℂ) (hf : mean (source k c) = 0) :
    TendstoUniformly (fun N => translatedGreen N (source k c)) (inverse k c) atTop ∧
    TendstoUniformly
      (fun N y => (translatedGreen N (source k c) y - inverse k c y) / spacing N ^ 2)
      (correction k c) atTop := by
  constructor
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_resolved k,
      Metric.tendstoUniformly_iff.mp (interpolant_limit k c) ε hε] with N hN hlim
    rw [translatedGreen_eq k c hN hf]
    exact hlim
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_resolved k,
      Metric.tendstoUniformly_iff.mp (interpolant_sharp_limit k c) ε hε] with N hN hlim
    rw [translatedGreen_eq k c hN hf]
    exact hlim

end Translations

section Richardson

/-- Ten sam punkt fizyczny na siatce o dwukrotnie mniejszym kroku. -/
def twice (N : ℕ) (x : Grid N) : Grid (2 * N + 1) :=
  fun a => ⟨2 * (x a).val, by
    have h : (x a).val < N + 1 := (x a).isLt
    change 2 * (x a).val < 2 * N + 1 + 1
    omega⟩

theorem half_spacing (N : ℕ) : spacing (2 * N + 1) = spacing N / 2 := by
  simp only [spacing, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

theorem node_twice (N : ℕ) (x : Grid N) :
    node (2 * N + 1) (twice N x) = node N x := by
  funext a
  simp only [node, twice, Nat.cast_mul, Nat.cast_ofNat, half_spacing]
  ring

/-- Bezpośredni wniosek z jawnej reszty, w tym samym węźle fizycznym.
Dwa wywołania L5 wystarczają do zniesienia całego wyrazu h². -/
theorem lapGreen_richardson {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (hs : 2 * bandwidth k ≤ N + 1) (hf : mean (source k c) = 0) (x : Grid N) :
    let coarse := scaledGreen (spacing N) (sample N k c) x
    let fine := scaledGreen (spacing (2 * N + 1)) (sample (2 * N + 1) k c) (twice N x)
    |(4 * fine - coarse) / 3 - inverse k c (node N x)| ≤
      5 / 12 * remainderRate k c * spacing N ^ 4 := by
  have hl := (lapGreen_rates k c hs hf x).2
  have hr := (lapGreen_rates k c (by omega : 2 * bandwidth k ≤ 2 * N + 1 + 1) hf
    (twice N x)).2
  dsimp only [scaledGreen]
  rw [node_twice, half_spacing] at hr
  rw [half_spacing]
  rw [abs_le] at hl hr ⊢
  constructor <;> linarith

end Richardson

end SeedCore.V5.B8Green

end

/-! # B8.1. Ostrość rzędu, błąd skali i kontrprzykłady z aliasingiem -/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open Filter Topology

def axial (j : ℕ) : Wave := ![(j : ℤ), 0, 0]
def monoIndex (j : ℕ) (_ : Unit) : Wave := axial j
def amp (_ : Unit) : ℂ := 1

theorem axial_ne {j : ℕ} (hj : 0 < j) : axial j ≠ 0 := by
  intro h
  have he := congrFun h 0
  simp [axial] at he
  exact hj.ne' he

theorem axial_eigen (j : ℕ) : eigen (axial j) = (2 * Real.pi * j) ^ 2 := by
  simp [eigen, radiusSq, momentum, Fin.sum_univ_three, axial]

theorem axial_bias {j : ℕ} (hj : 0 < j) : bias (axial j) = 1 / 12 := by
  have hp := Real.pi_pos
  rw [bias, axial_eigen]
  simp [quartic, momentum, Fin.sum_univ_three, axial]
  field_simp

theorem axial_mean {j : ℕ} (hj : 0 < j) : mean (source (monoIndex j) amp) = 0 := by
  rw [source_mean]
  simp [zeroPart, monoIndex, axial_ne hj]

theorem axial_inverse (j : ℕ) :
    inverse (monoIndex j) amp 0 = ((2 * Real.pi * j) ^ 2)⁻¹ := by
  simp [inverse, packet, monoIndex, amp, tone_origin, axial_eigen]

theorem axial_resolved {N : ℕ} (hN : 1 ≤ N) : Resolved N (axial 1) := by
  intro a
  fin_cases a <;> simp [axial]; omega

theorem axial_sample_neutral {N : ℕ} (hN : 1 ≤ N) :
    ∑ x, sample N (monoIndex 1) amp x = 0 :=
  sample_neutral _ _ (fun _ => axial_resolved hN) (axial_mean (by decide))

theorem axial_scaled {N : ℕ} (hN : 1 ≤ N) :
    scaledGreen (spacing N) (sample N (monoIndex 1) amp) 0 = (gridEigen N (axial 1))⁻¹ := by
  have he := (sample_neutral_iff _ _ _).mp (axial_sample_neutral hN)
  rw [scaledGreen_sample, ite_eq_left he, node_zero]
  simp [interpolant, packet, monoIndex, amp, tone_origin]

/-- W węźle zerowym dla f(x) = cos(2πx₁) granica błędu podzielonego przez
h² jest dokładnie 1/12. W szczególności nie można podnieść rzędu. -/
theorem order_two_sharp :
    Tendsto (fun N =>
      (spacing N ^ 2 * lapGreen (sample N (monoIndex 1) amp) 0 - ((2 * Real.pi) ^ 2)⁻¹) /
        spacing N ^ 2) atTop (𝓝 (1 / 12)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [lapGreen_uniform (monoIndex 1) amp (axial_mean (by decide)) ε hε] with N hN
  have he := (hN 0).2
  rw [node_zero, axial_inverse, Nat.cast_one, mul_one] at he
  have hb : correction (monoIndex 1) amp 0 = 1 / 12 := by
    simp [correction, packet, monoIndex, amp, tone_origin, axial_bias (by decide : 0 < 1)]
  rw [hb] at he
  rw [Real.dist_eq]
  exact he

/-- Przed zastosowaniem h² potencjał L5 na tych samych gładkich danych
rośnie bez ograniczenia. -/
theorem unscaled_diverges :
    Tendsto (fun N => lapGreen (sample N (monoIndex 1) amp) 0) atTop atTop := by
  have he := eigen_pos (axial_ne (by decide : 0 < 1))
  have hr : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ 2 * (eigen (axial 1))⁻¹) atTop atTop :=
    ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_pow₀
      (by decide : (2 : ℕ) ≠ 0)).atTop_mul_const (inv_pos.mpr he)
  refine tendsto_atTop_mono' atTop ?_ hr
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hb := sub_nonneg.mp (inverse_symbol (axial_resolved hN)).1
  rw [← axial_scaled hN, scaledGreen, spacing] at hb
  calc
    _ ≤ ((N : ℝ) + 1) ^ 2 * ((1 / ((N : ℝ) + 1)) ^ 2 *
          lapGreen (sample N (monoIndex 1) amp) 0) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by field_simp

theorem alias_dc (N : ℕ) : residue N (axial (N + 1)) = 0 := by
  funext a
  fin_cases a <;> simp [residue, modeOf, axial, cube]

theorem alias_low (N : ℕ) : residue N (axial (N + 2)) = residue N (axial 1) := by
  have he : axial (N + 2) = axial (N + 1) + axial 1 := by
    funext a
    fin_cases a <;> simp [axial]; omega
  rw [he]
  have hadd (k l : Wave) : residue N (k + l) = residue N k + residue N l := by
    funext a
    simp [residue, modeOf]
  rw [hadd, alias_dc, zero_add]

/-- Źródło o średniej zero w kontinuum może próbkować się do stałej 1. -/
theorem alias_dc_obstruction (N : ℕ) :
    mean (source (monoIndex (N + 1)) amp) = 0 ∧
    sample N (monoIndex (N + 1)) amp = (fun _ => 1) ∧
    (∑ x, sample N (monoIndex (N + 1)) amp x) ≠ 0 ∧
    lapGreen (sample N (monoIndex (N + 1)) amp) = 0 := by
  have hn : (∑ x, sample N (monoIndex (N + 1)) amp x) ≠ 0 := by
    rw [Ne, sample_neutral_iff]
    simp [aliasMean, monoIndex, alias_dc, amp]
  refine ⟨axial_mean (Nat.succ_pos _), ?_, hn, green_off_domain _ hn⟩
  funext x
  simp [sample, source, packet, monoIndex, amp, tone_alias_zero N _ _ (alias_dc N)]

theorem alias_low_sample (N : ℕ) :
    sample N (monoIndex (N + 2)) amp = sample N (monoIndex 1) amp := by
  funext x
  simp only [sample, source, packet, monoIndex, tone, phase_alias _ _ _ (alias_low N)]

/-- Nawet przy obu średnich równych zero jeden nierozdzielony mod
o amplitudzie jeden może powodować błąd ograniczony od dołu przez
dodatnią stałą niezależną od rozmiaru siatki. -/
theorem moving_mode_obstruction {N : ℕ} (hN : 1 ≤ N) :
    mean (source (monoIndex (N + 2)) amp) = 0 ∧
    (∑ x, sample N (monoIndex (N + 2)) amp x) = 0 ∧
    1 / (8 * Real.pi ^ 2) ≤ scaledGreen (spacing N) (sample N (monoIndex (N + 2)) amp) 0 -
      inverse (monoIndex (N + 2)) amp (node N 0) := by
  rw [alias_low_sample, axial_scaled hN, node_zero, axial_inverse]
  refine ⟨axial_mean (by omega), axial_sample_neutral hN, ?_⟩
  have hh := sub_nonneg.mp (inverse_symbol (axial_resolved hN)).1
  rw [axial_eigen, Nat.cast_one, mul_one] at hh
  have hp := Real.pi_pos
  have hhigh : ((2 * Real.pi * ((N + 2 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ ((2 * Real.pi * 2) ^ 2)⁻¹ := by
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (by simp) (by positivity)
  refine le_trans ?_ (sub_le_sub hh hhigh)
  field_simp
  norm_num

/-- Na siatce o 2(j+1) węzłach na oś częstotliwość j+1 leży dokładnie
na brzegu domkniętego pasma Nyquista. -/
theorem edge_resolved (j : ℕ) : Resolved (2 * j + 1) (axial (j + 1)) := by
  intro a
  fin_cases a <;> simp [axial]; omega

theorem edge_angle (j : ℕ) :
    waveNum (n := cube (2 * j + 1 + 1)) (axial (j + 1)) 0 = Real.pi := by
  rw [waveNum_eq]
  simp [momentum, axial, spacing]
  field_simp
  ring

theorem edge_symbol (j : ℕ) :
    (gridEigen (2 * j + 1) (axial (j + 1)))⁻¹ - (eigen (axial (j + 1)))⁻¹ =
      nyquistConstant * spacing (2 * j + 1) ^ 2 := by
  have he : symbolSq (residue (2 * j + 1) (axial (j + 1))) = 4 := by
    rw [residue, symbolSq_modeOf, SeedCore.L5_DiracMaxwellPhysics.waveDispersionSq3D,
      Fin.sum_univ_three, edge_angle]
    norm_num [waveNum, axial, Real.sin_pi_div_two]
  have hr : spacing (2 * j + 1) ^ 2 * eigen (axial (j + 1)) = Real.pi ^ 2 := by
    rw [← angle_radius, radiusSq, Fin.sum_univ_three, edge_angle]
    simp [waveNum, axial]
  have hi : eigen (axial (j + 1)) = Real.pi ^ 2 / spacing (2 * j + 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero _ (spacing_pos _).ne'), mul_comm, hr]
  rw [gridEigen, scaledSymbol, he, hi, inv_div, inv_div, nyquistConstant]
  ring

/-- Równość w oszacowaniu jednostajnym dla wszystkich parzystych okresów.
Suma modułów amplitud wynosi dokładnie jeden. -/
theorem nyquist_attained (j : ℕ) :
    let N := 2 * j + 1
    let k := monoIndex (j + 1)
    mean (source k amp) = 0 ∧ (∑ x, sample N k amp x) = 0 ∧
    scaledGreen (spacing N) (sample N k amp) 0 - inverse k amp (node N 0) =
      nyquistConstant * spacing N ^ 2 := by
  have hm := axial_mean (Nat.succ_pos j)
  have hn := sample_neutral (N := 2 * j + 1) (monoIndex (j + 1)) amp
    (fun _ => edge_resolved j) hm
  refine ⟨hm, hn, ?_⟩
  rw [scaledGreen_sample, ite_eq_left ((sample_neutral_iff _ _ _).mp hn), node_zero]
  simpa only [interpolant, inverse, packet, monoIndex, amp, tone_origin, Complex.one_re,
    Fintype.sum_unique, mul_one] using edge_symbol j

end SeedCore.V5.B8Green

end
