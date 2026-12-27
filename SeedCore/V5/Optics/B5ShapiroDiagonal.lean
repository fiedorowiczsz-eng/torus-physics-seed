import SeedCore.V5.Optics.B5ShapiroCell

/-!
Składowa transmitowana jednej izotropowej komórki zgadza się z obrotem
ciągłym do drugiego rzędu. Resztę wydzielamy algebraicznie. Jej pochodna
i sama reszta są ograniczone na prostokącie parametrów.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Set ComplexConjugate Filter Topology

def cellR (z : ℝ × ℝ) : ℂ :=
  let c := clockCos 1 z.2
  Complex.I * ((z.1 * (1 - z.1 * (1 + c)) / (4 * c * (1 + c)) : ℝ) : ℂ)

private theorem local_cos {w : ℝ} (hw : |1 * w / 2| < 1) :
    0 < clockCos 1 w ∧ clockCos 1 w ^ 2 = 1 - (w / 2) ^ 2 := by
  refine ⟨clockCos_pos hw, ?_⟩
  rw [clockCos, cos_sq', angle_dispersion hw.le, mul_one]

private theorem ordinary_band {w : ℝ} (hw : |w| ≤ 1) : |1 * w / 2| < 1 := by
  rw [one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem cellR_smooth {z : ℝ × ℝ} (hw : |z.2| ≤ 1) : ContDiffAt ℝ 1 cellR z := by
  have hp := (local_cos (ordinary_band hw)).1
  have hn : 1 - (1 * z.2 / 2) ^ 2 ≠ 0 := by
    rw [clockCos_eq] at hp
    exact (Real.sqrt_pos.mp hp).ne'
  have hc : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => clockCos 1 p.2) z := by
    simp_rw [clockCos_eq]
    exact ContDiffAt.sqrt (by fun_prop) hn
  have hu : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      p.1 * (1 - p.1 * (1 + clockCos 1 p.2)) / (4 * clockCos 1 p.2 * (1 + clockCos 1 p.2))) z :=
    (contDiffAt_fst.mul (contDiffAt_const.sub (contDiffAt_fst.mul (contDiffAt_const.add hc)))).div
      ((contDiffAt_const.mul hc).mul (contDiffAt_const.add hc)) (by positivity)
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hu)

theorem cellA_exact {w : ℝ} (hw : |1 * w / 2| < 1) (n : ℝ) :
    cellA (n, w) = 1 - (n : ℂ) ^ 2 * (w : ℂ) ^ 2 / 2 +
      Complex.I * w * ((n : ℂ) - (n : ℂ) ^ 2 * (w : ℂ) ^ 2 / 4) / (clockCos 1 w : ℂ) := by
  obtain ⟨hp, ht⟩ := local_cos hw
  have hc := Complex.ofReal_ne_zero.mpr hp.ne'
  have hz : (clockCos 1 w : ℂ) ^ 2 = 1 - ((w : ℂ) / 2) ^ 2 := by exact_mod_cast ht
  have hy : lowFlux w * conj (lowFlux w) = 1 := by
    simp only [lowFlux, map_add, map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    linear_combination hz - (clockCos 1 w : ℂ) ^ 2 * Complex.I_sq
  have hgap : lowFlux w - conj (lowFlux w) = 2 * Complex.I * (clockCos 1 w : ℂ) := by
    simp only [lowFlux, map_add, map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hu : lowFlux w - (n : ℂ) * w - conj (lowFlux w) *
      (1 + (n : ℂ) * w * (lowFlux w - (n : ℂ) * w)) =
      (lowFlux w - conj (lowFlux w)) - 2 * (n : ℂ) * w +
        (n : ℂ) ^ 2 * (w : ℂ) ^ 2 * conj (lowFlux w) := by
    linear_combination -(n : ℂ) * w * hy
  simp only [cellA, lowAlpha, lowRun, mul_one, hu, hgap]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hc)]
  simp only [lowFlux, map_add, map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cellA_expansion {w : ℝ} (hw : |1 * w / 2| < 1) (n : ℝ) :
    cellA (n, w) = 1 + Complex.I * n * (w : ℂ) - (n : ℂ) ^ 2 * (w : ℂ) ^ 2 / 2 +
      (w : ℂ) ^ 3 * cellR (n, w) := by
  obtain ⟨hp, ht⟩ := local_cos hw
  have hu : (n - n ^ 2 * w ^ 2 / 4) / clockCos 1 w =
      n + w ^ 2 * (n * (1 - n * (1 + clockCos 1 w)) /
        (4 * clockCos 1 w * (1 + clockCos 1 w))) := by
    have hc : 0 < 1 + clockCos 1 w := by positivity
    field_simp
    linear_combination -4 * n * ht
  have hv := congrArg Complex.ofReal hu
  push_cast at hv
  rw [cellA_exact hw, mul_div_assoc (Complex.I * (w : ℂ)), hv]
  simp only [cellR]
  push_cast
  ring

def diagRest (z : ℝ × ℝ) : ℂ :=
  3 * cellR z + (z.2 : ℂ) * freqD cellR z + Complex.I * (z.1 : ℂ) ^ 3 / 2 -
    Complex.I * z.1 * (z.2 : ℂ) * cellR z

theorem diagRest_continuous {z : ℝ × ℝ} (hw : |z.2| ≤ 1) : ContinuousAt diagRest z := by
  have hr := cellR_smooth hw
  have hd : ContinuousAt (freqD cellR) z :=
    (hr.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hc := hr.continuousAt
  unfold diagRest
  fun_prop

theorem cell_ra_eq {w : ℝ} (hw : |w| ≤ 1) (n : ℝ) :
    (cellJet (n, w)).ra n = (w : ℂ) ^ 2 * diagRest (n, w) := by
  have hb : ∀ᶠ u in 𝓝 w, |1 * u / 2| < 1 :=
    (show ContinuousAt (fun u : ℝ => |1 * u / 2|) w by fun_prop).eventually_lt
      continuousAt_const (ordinary_band hw)
  have he : (fun u => cellA (n, u)) =ᶠ[𝓝 w] (fun u : ℝ =>
      1 + Complex.I * n * (u : ℂ) - (n : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2 + (u : ℂ) ^ 3 * cellR (n, u)) :=
    hb.mono (fun _ hu => cellA_expansion hu n)
  have hz : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 w := by
    simpa using (hasDerivAt_id' w).ofReal_comp
  have hr := freqD_at ((cellR_smooth (z := (n, w)) hw).differentiableAt one_ne_zero)
  have hd := (((hz.const_mul (Complex.I * n)).const_add 1).sub
    (((hz.pow 2).const_mul ((n : ℂ) ^ 2)).div_const 2)).add ((hz.pow 3).mul hr)
  have ha := freqD_at ((cell_smooth (z := (n, w)) hw).1.differentiableAt two_ne_zero)
  have hx := ha.unique (hd.congr_of_eventuallyEq he)
  simp only [cellJet, Jet.ra, hx, Pi.pow_apply, diagRest, cellA_expansion (ordinary_band hw) n]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem diagonal_uniform (K : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n ∈ Icc 0 K, ∀ w : ℝ, |w| ≤ 1 →
      ‖(cellJet (n, w)).ra n‖ ≤ M * w ^ 2 := by
  have hc : ContinuousOn diagRest (rectangle K) :=
    fun z hz => (diagRest_continuous (z := z) (abs_le.mpr hz.2)).continuousWithinAt
  have hrect : IsCompact (rectangle K) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hrect.exists_bound_of_continuousOn hc
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro n hn w hw
  rw [cell_ra_eq hw, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC (n, w) ⟨hn, abs_le.mp hw⟩).trans (le_abs_self C))
    (sq_nonneg _)

end SeedCore.V5.B5Shapiro
