import SeedCore.V5.Green.B8DeltaTwoGridOperator

/-!
Projecting a volume L² kernel onto the mean-zero hyperplane cannot
increase the response error. The exact gain is the squared norm of
the discarded constant.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real InnerProductSpace

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {g : R3 → ℝ}

theorem memLp_periodNormalized (hg : MemLp g 2 (volume.restrict (periodCell L))) :
    MemLp (periodNormalized L g) 2 (volume.restrict (periodCell L)) := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  exact hg.sub (memLp_const (periodMean L g))

theorem integral_periodNormalized_zero (hL : 0 < L)
    (hi : IntegrableOn g (periodCell L) volume) :
    (∫ x in periodCell L, periodNormalized L g x) = 0 := by
  have hfin : volume (periodCell L) ≠ ⊤ := by rw [volume_periodCell]; finiteness
  simp only [periodNormalized, Pi.sub_apply]
  rw [integral_sub hi (integrableOn_const (C := periodMean L g) hfin),
    setIntegral_const, measureReal_def, volume_periodCell, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hL.le, smul_eq_mul, periodMean, mul_div_cancel₀ _ (by positivity),
    sub_self]

theorem periodPair_inner {f : R3 → ℝ} (hg : MemLp g 2 (volume.restrict (periodCell L)))
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    inner ℝ (hg.toLp g) (hf.toLp f) = ∫ y in periodCell L, g y * f y :=
  (periodPair_integral hg hf).2

theorem periodNormalized_dist_sq (hL : 0 < L)
    (hg : MemLp g 2 (volume.restrict (periodCell L))) :
    dist (hg.toLp g) ((memLp_torusGreen_two hL).toLp (torusGreen L)) ^ 2 =
      dist ((memLp_periodNormalized hg).toLp (periodNormalized L g))
        ((memLp_torusGreen_two hL).toLp (torusGreen L)) ^ 2 + L ^ 3 * periodMean L g ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  let c := periodMean L g
  let f := fun _ : R3 ↦ c
  have hc : MemLp f 2 (volume.restrict (periodCell L)) := memLp_const c
  have ht := memLp_torusGreen_two hL
  have he : (memLp_periodNormalized hg).toLp (periodNormalized L g) - ht.toLp (torusGreen L) =
      (hg.toLp g - ht.toLp (torusGreen L)) - hc.toLp f := by
    change hg.toLp g - hc.toLp f - ht.toLp (torusGreen L) = _
    abel
  have hi : inner ℝ (hg.toLp g - ht.toLp (torusGreen L)) (hc.toLp f) = L ^ 3 * c ^ 2 := by
    rw [inner_sub_left, periodPair_inner hg hc, periodPair_inner ht hc]
    unfold f
    rw [integral_mul_const, integral_mul_const, torusGreen_zero_mean hL, zero_mul, sub_zero]
    have hm : L ^ 3 * c = ∫ y in periodCell L, g y := mul_div_cancel₀ _ (by positivity)
    rw [← hm]
    ring
  have hn : ‖hc.toLp f‖ ^ 2 = L ^ 3 * c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, periodPair_inner hc hc]
    unfold f
    rw [setIntegral_const, measureReal_def, volume_periodCell, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hL.le, smul_eq_mul, sq]
  rw [dist_eq_norm, dist_eq_norm, he, norm_sub_sq_real _ (hc.toLp f), hi, hn]
  unfold c
  ring

theorem periodResponse_projection (hL : 0 < L)
    (hg : MemLp g 2 (volume.restrict (periodCell L))) :
    ‖periodResponse hL (periodPair hg) - torusInverseL2 hL‖ ^ 2 =
      ‖periodResponse hL (periodPair (memLp_periodNormalized hg)) - torusInverseL2 hL‖ ^ 2 +
        L ^ 3 * periodMean L g ^ 2 := by
  exact (congrArg (fun z : ℝ ↦ z ^ 2)
    (periodResponse_kernel_error hL hg (memLp_torusGreen_two hL))).trans
      ((periodNormalized_dist_sq hL hg).trans
        (congrArg (fun z : ℝ ↦ z ^ 2 + L ^ 3 * periodMean L g ^ 2)
          (periodResponse_kernel_error hL (memLp_periodNormalized hg)
            (memLp_torusGreen_two hL)).symm))

end SeedCore.V5.B8Delta
