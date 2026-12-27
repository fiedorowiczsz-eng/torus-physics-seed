import SeedCore.V5.Optics.B5ShapiroLowPhase
import SeedCore.V5.Optics.B5ShapiroCompact
import SeedCore.V5.Optics.B5ShapiroJet

/-!
Jednostajny rachunek małej częstości dla jednej komórki izotropowej.
Dla wszystkich współczynników z ustalonego przedziału amplituda odbita
w macierzy przenoszenia jest rzędu w², a błąd pochodnej rzędu |w|.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Set ComplexConjugate Filter Topology

def cellA (z : ℝ × ℝ) : ℂ := lowAlpha [(z.1, z.1)] z.2

def cellB (z : ℝ × ℝ) : ℂ :=
  (lowRun z.2 [(z.1, z.1)] (1, lowFlux z.2)).1 - cellA z

def cellJet (z : ℝ × ℝ) : Jet := ⟨cellA z, cellB z, freqD cellA z, freqD cellB z⟩

private theorem lowFlux_band {z : ℝ × ℝ} (hw : |z.2| ≤ 1) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => lowFlux p.2) z ∧
      lowFlux z.2 - conj (lowFlux z.2) ≠ 0 := by
  have hb : |1 * z.2 / 2| < 1 := by
    rw [one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hp := clockCos_pos hb
  have hn : 1 - (1 * z.2 / 2) ^ 2 ≠ 0 := by
    rw [clockCos_eq] at hp
    exact (Real.sqrt_pos.mp hp).ne'
  constructor
  · have hc : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => clockCos 1 p.2) z := by
      simp_rw [clockCos_eq]
      exact ContDiffAt.sqrt (by fun_prop) hn
    have hu : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (p.2 : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_snd
    have h := Complex.ofRealCLM.contDiff.contDiffAt.comp z hc
    exact (hu.div_const 2).add (contDiffAt_const.mul h)
  · have he : lowFlux z.2 - conj (lowFlux z.2) =
        2 * Complex.I * (clockCos 1 z.2 : ℂ) := by
      simp only [lowFlux, map_add, map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hp.ne')

theorem cell_smooth {z : ℝ × ℝ} (hw : |z.2| ≤ 1) :
    ContDiffAt ℝ 2 cellA z ∧ ContDiffAt ℝ 2 cellB z := by
  obtain ⟨hy, hn⟩ := lowFlux_band hw
  have h1 : ContDiffAt ℝ 2 (fun _ : ℝ × ℝ => (1 : ℂ)) z := contDiffAt_const
  have hc := Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z hy
  have hx : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (p.1 : ℂ) * (p.2 : ℂ)) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_fst).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_snd)
  have hq := hy.sub (hx.mul h1)
  have hv := h1.add (hx.mul hq)
  have ha : ContDiffAt ℝ 2 cellA z := by
    unfold cellA lowAlpha
    simp only [div_eq_mul_inv]
    exact (hq.sub (hc.mul hv)).mul ((hy.sub hc).inv hn)
  exact ⟨ha, hv.sub ha⟩

theorem cellB_eq {w : ℝ} (hw : w ≠ 0) (n : ℝ) : (scatter w [(n, n)]).2 = cellB (n, w) := by
  have hu : ((1 : ℂ), unitFlux w) = restoreFlux w (1, lowFlux w) := by
    rw [lowFlux_restored]
    rfl
  change (run w [(n, n)] (1, unitFlux w)).1 - (scatter w [(n, n)]).1 = _
  rw [lowAlpha_eq hw, hu, lowRun_restored]
  rfl

theorem cellJet_represents {w : ℝ} (hw : w ≠ 0) (hb : |w| ≤ 1) (n : ℝ) :
    (cellJet (n, w)).Represents w [(n, n)] := by
  obtain ⟨ha, hc⟩ := cell_smooth (z := (n, w)) hb
  refine ⟨Prod.ext (lowAlpha_eq hw _) (cellB_eq hw n),
    (freqD_at (ha.differentiableAt two_ne_zero)).congr_of_eventuallyEq ?_,
    (freqD_at (hc.differentiableAt two_ne_zero)).congr_of_eventuallyEq ?_⟩
  · filter_upwards [eventually_ne_nhds hw] with u hu
    exact lowAlpha_eq hu _
  · filter_upwards [eventually_ne_nhds hw] with u hu
    exact cellB_eq hu n

theorem cellJet_zero (n : ℝ) : cellJet (n, 0) = ⟨1, 0, Complex.I * n, 0⟩ := by
  obtain ⟨ha, hb⟩ := cell_smooth (z := (n, 0)) (by simp)
  have h₁ := lowAlpha_derivative [(n, n)]
  have he : lowLength [(n, n)] = n := by simp [lowLength]
  rw [he] at h₁
  have h₂ : HasDerivAt (fun w => cellB (n, w)) 0 0 := by
    have hu := (lowRun_derivative [(n, n)] (fun _ => 1) lowFlux (hasDerivAt_const 0 (1 : ℂ))
      (lowFlux_smooth.differentiableAt two_ne_zero).hasDerivAt).1
    refine (hu.sub h₁).congr_deriv ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, lowFlux_zero]
    ring
  have hu := (freqD_at (ha.differentiableAt two_ne_zero)).unique h₁
  have hv := (freqD_at (hb.differentiableAt two_ne_zero)).unique h₂
  rw [cellJet, hu, hv]
  simp [cellB, cellA, lowAlpha_zero, lowRun_zero]

theorem cell_defects_smooth {z : ℝ × ℝ} (hw : |z.2| ≤ 1) :
    ContDiffAt ℝ 1 (fun p => (cellJet p).ra p.1) z ∧
    ContDiffAt ℝ 1 (fun p => (cellJet p).rb p.1) z := by
  obtain ⟨ha, hb⟩ := cell_smooth hw
  have hx : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Complex.I * (p.1 : ℂ)) z :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_fst)
  exact ⟨(freqD_smooth ha).sub (hx.mul (ha.of_le (by norm_num))),
    (freqD_smooth hb).add (hx.mul (hb.of_le (by norm_num)))⟩

/-- Jedna stała zależna tylko od ograniczenia materiału. -/
theorem cell_uniform (K : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n ∈ Icc 0 K, ∀ w : ℝ, |w| ≤ 1 →
      ‖(cellJet (n, w)).b‖ ≤ M * w ^ 2 ∧ (cellJet (n, w)).defect n ≤ M * |w| := by
  obtain ⟨A, hA, ha⟩ := rectangle_linear K (fun p => (cellJet p).ra p.1)
    (fun z hz => (cell_defects_smooth (z := z) (abs_le.mpr hz.2)).1)
  obtain ⟨B, hB, hb⟩ := rectangle_linear K (fun p => (cellJet p).rb p.1)
    (fun z hz => (cell_defects_smooth (z := z) (abs_le.mpr hz.2)).2)
  have hz (n : ℝ) (_ : n ∈ Icc 0 K) : cellB (n, 0) = 0 ∧ freqD cellB (n, 0) = 0 := by
    exact ⟨congrArg Jet.b (cellJet_zero n), congrArg Jet.db (cellJet_zero n)⟩
  obtain ⟨C, hC, hc⟩ := rectangle_quadratic K cellB
    (fun z h => (cell_smooth (z := z) (abs_le.mpr h.2)).2) hz
  refine ⟨A + B + C, by positivity, ?_⟩
  intro n hn w hw
  constructor
  · exact (hc n hn w hw).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · have he := add_le_add (ha n hn w hw) (hb n hn w hw)
    simp only [cellJet_zero, Jet.ra, Jet.rb, mul_one, mul_zero, sub_self, zero_add, sub_zero] at he
    unfold Jet.defect Jet.ra Jet.rb
    linarith [mul_nonneg hC (abs_nonneg w)]

end SeedCore.V5.B5Shapiro
