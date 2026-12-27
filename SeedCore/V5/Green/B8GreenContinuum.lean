import SeedCore.V5.Green.B8GreenL2
import SeedCore.V5.Green.B8GreenUnique

/-! # B8.1. Operator L5 na przesuniętych kratach i rzeczywista norma L² torusa

Całkowanie odbywa się na [0,1]³. Lista częstotliwości nie musi być
różnowartościowa ani zamknięta na zmianę znaku.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open SeedCore.L5_DiracMaxwellPhysics
open MeasureTheory Filter Topology

def torusL2 (f : Coord → ℝ) : ℝ := Real.sqrt (mean (fun y => f y ^ 2))

theorem phase_frequency_add (k l : Wave) (y : Coord) :
    phase (k + l) y = phase k y * phase l y := by
  simp only [phase, momentum, Pi.add_apply, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib,
    rot_add]

theorem tone_product_mean (k l : Wave) (c d : ℂ) :
    2 * mean (fun y => tone k c y * tone l d y) =
      (if k + l = 0 then (c * d).re else 0) +
      (if k - l = 0 then (c * star d).re else 0) := by
  have he (y : Coord) : 2 * (tone k c y * tone l d y) =
      tone (k + l) (c * d) y + tone (k - l) (c * star d) y := by
    rw [tone, tone, tone, tone, phase_frequency_add, phase_sub]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hi (j : Wave) (b : ℂ) : IntegrableOn (tone j b) (Set.Icc (0 : Coord) 1) :=
    (tone_analytic j b).continuous.integrableOn_Icc
  rw [mean, ← integral_const_mul]
  simp_rw [he]
  rw [integral_add (hi _ _) (hi _ _), ← mean, ← mean, tone_mean, tone_mean]

variable {ι : Type} [Fintype ι]

theorem packet_energy (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) :
    mean (fun y => packet k c w y ^ 2) =
      ∑ i, ∑ j, w (k i) * w (k j) *
        mean (fun y => tone (k i) (c i) y * tone (k j) (c j) y) := by
  let F (i j : ι) (y : Coord) :=
    w (k i) * w (k j) * (tone (k i) (c i) y * tone (k j) (c j) y)
  have he (y : Coord) : packet k c w y ^ 2 = ∑ i, ∑ j, F i j y := by
    rw [packet, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by unfold F; ring
  have hc (i j : ι) : Continuous (F i j) :=
    continuous_const.mul ((tone_analytic _ _).continuous.mul (tone_analytic _ _).continuous)
  have hc' (i : ι) : Continuous (fun y => ∑ j, F i j y) :=
    continuous_finsetSum _ fun j _ => hc i j
  unfold mean
  simp_rw [he]
  rw [integral_finsetSum (f := fun i y => ∑ j, F i j y) Finset.univ
    (fun i _ => (hc' i).integrableOn_Icc)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum (f := F i) Finset.univ (fun j _ => (hc i j).integrableOn_Icc)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_const_mul _ _

/-- Szacujemy mnożnik parzysty bez rozłączania par ±k i bez założenia,
że amplitudy w danej klasie mają ustalony znak. -/
theorem torus_multiplier (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ)
    (hw : ∀ l, w (-l) = w l) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i, |w (k i)| ≤ C) :
    torusL2 (packet k c w) ≤ C * torusL2 (source k c) := by
  let v (l : Wave) := Real.sqrt (C ^ 2 - w l ^ 2)
  have hsq (i) : w (k i) ^ 2 + v (k i) ^ 2 = C ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
    rw [sq_abs] at h
    unfold v
    rw [Real.sq_sqrt (sub_nonneg.mpr h)]
    ring
  have he : mean (fun y => packet k c w y ^ 2) + mean (fun y => packet k c v y ^ 2) =
      C ^ 2 * mean (fun y => source k c y ^ 2) := by
    rw [source, packet_energy, packet_energy, packet_energy, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : w (k i) = w (k j)
    · have h' : v (k i) = v (k j) := by simp only [v, h]
      rw [h, h', ← add_mul, ← sq, ← sq, hsq, one_mul, one_mul]
    · have h₁ : k i + k j ≠ 0 := by
        intro he
        have hneg : k i = -k j := by
          rw [← sub_eq_zero, sub_neg_eq_add, he]
        exact h (by rw [hneg, hw])
      have h₂ : k i - k j ≠ 0 := fun he => h (congrArg w (sub_eq_zero.mp he))
      have hprod := tone_product_mean (k i) (k j) (c i) (c j)
      rw [ite_eq_right h₁, ite_eq_right h₂, zero_add] at hprod
      rw [(mul_eq_zero.mp hprod).resolve_left two_ne_zero, mul_zero, mul_zero, mul_zero, mul_zero,
        add_zero]
  have hnn : 0 ≤ mean (fun y => packet k c v y ^ 2) := integral_nonneg fun _ => sq_nonneg _
  unfold torusL2
  refine (Real.sqrt_le_sqrt ((le_add_of_nonneg_right hnn).trans_eq he)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

def gap (N : ℕ) (k : Wave) := (gridEigen N k)⁻¹ - (eigen k)⁻¹

theorem gap_even (N : ℕ) (k : Wave) : gap N (-k) = gap N k := by
  have he : eigen (-k) = eigen k := by
    simp [eigen, radiusSq, momentum]
  have hs : gridEigen N (-k) = gridEigen N k := by
    simp [gridEigen, scaledSymbol, residue, symbolSq_modeOf, waveDispersionSq3D, waveNum,
      neg_div]
  rw [gap, gap, he, hs]

theorem translated_error {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (hs : 2 * bandwidth k ≤ N + 1) (hf : mean (source k c) = 0) :
    translatedGreen N (source k c) - inverse k c = packet k c (gap N) := by
  rw [translatedGreen_eq k c (resolved_of_bandwidth _ _ hs) hf]
  funext y
  simp only [interpolant, inverse, packet, gap, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]

/-- Właściwa norma L² torusa dla operatora zdefiniowanego przez L5
na rodzinie przesuniętych siatek. -/
theorem lapGreen_torus_l2 {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (hs : 2 * bandwidth k ≤ N + 1) (hf : mean (source k c) = 0) :
    torusL2 (translatedGreen N (source k c) - inverse k c) ≤
      nyquistConstant * spacing N ^ 2 * torusL2 (source k c) := by
  rw [translated_error k c hs hf]
  exact torus_multiplier k c (gap N) (gap_even N)
    (mul_nonneg nyquistConstant_pos.le (sq_nonneg _))
    (fun i => inverse_symbol_optimal (resolved_of_bandwidth _ _ hs i))

theorem torus_axial_norm {j : ℕ} (hj : 0 < j) :
    torusL2 (source (monoIndex j) amp) = Real.sqrt (1 / 2) := by
  have h : axial j + axial j ≠ 0 := by
    intro he
    have hz := congrFun he 0
    simp [axial] at hz
    omega
  have hm := tone_product_mean (axial j) (axial j) 1 1
  rw [ite_eq_right h, sub_self, ite_eq_left rfl, star_one, mul_one, Complex.one_re, zero_add] at hm
  simp only [torusL2, source, packet, Fintype.sum_unique, one_mul, monoIndex, amp, sq]
  exact congrArg Real.sqrt (by linarith)

theorem torusL2_scale (f : Coord → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    torusL2 (fun y => a * f y) = a * torusL2 f := by
  simp only [torusL2, mean, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

/-- Równość dla modulacji brzegowej na każdej siatce o parzystym boku. -/
theorem lapGreen_torus_l2_optimal (j : ℕ) :
    let N := 2 * j + 1
    let k := monoIndex (j + 1)
    torusL2 (translatedGreen N (source k amp) - inverse k amp) =
      nyquistConstant * spacing N ^ 2 * Real.sqrt (1 / 2) := by
  let C := nyquistConstant * spacing (2 * j + 1) ^ 2
  have hc : 0 ≤ C := mul_nonneg nyquistConstant_pos.le (sq_nonneg _)
  have he : translatedGreen (2 * j + 1) (source (monoIndex (j + 1)) amp) -
      inverse (monoIndex (j + 1)) amp = fun y => C * source (monoIndex (j + 1)) amp y := by
    rw [translatedGreen_eq (monoIndex (j + 1)) amp (fun _ => edge_resolved j)
      (axial_mean (Nat.succ_pos j))]
    funext y
    simp only [interpolant, inverse, source, packet, Pi.sub_apply, Fintype.sum_unique, monoIndex,
      one_mul, ← sub_mul, edge_symbol, C]
  change torusL2 _ = C * Real.sqrt (1 / 2)
  rw [he, torusL2_scale _ hc, torus_axial_norm (Nat.succ_pos j)]

/-- Punkt wejścia. Rozwiązanie z L5 w węźle zerowym siatki przesuniętej
o y zbiega jednostajnie do jedynego znormalizowanego rozwiązania C²
na torusie. Kontrolujemy również cały profil błędu głównego. -/
theorem periodic_inverse_limit (k : ι → Wave) (c : ι → ℂ) (hf : mean (source k c) = 0) :
    (∃! u : Coord → ℝ, ContDiff ℝ 2 u ∧ UnitPeriodic u ∧ mean u = 0 ∧
      minusDelta u = source k c) ∧
    (ContDiff ℝ 2 (inverse k c) ∧ UnitPeriodic (inverse k c) ∧ mean (inverse k c) = 0 ∧
      minusDelta (inverse k c) = source k c) ∧
    TendstoUniformly (fun N => translatedGreen N (source k c)) (inverse k c) atTop ∧
    TendstoUniformly (fun N y =>
      (translatedGreen N (source k c) y - inverse k c y) / spacing N ^ 2) (correction k c) atTop := by
  obtain ⟨hu, hp, hm, he⟩ := inverse_poisson k c hf
  exact ⟨(periodic_poisson_iff k c).mpr hf, ⟨hu.of_le le_top, hp, hm, he⟩,
    translatedGreen_limits k c hf⟩

end SeedCore.V5.B8Green

end
