import SeedCore.V5.Fock.B6FockTail

/-!
# B6.3. Rozwiązanie mierzalne prawie wszędzie jest istotnie ograniczone

Całkowalność pojedynczego wiersza implikuje L¹. Po obcięciu jądra część
ograniczona daje jednostajne oszacowanie, a reszta ma małą normę w L¹.
Dodatnia część przekroczenia otrzymanego oszacowania musi zniknąć.
Wynika stąd całkowalność wszystkich wierszy, włącznie z biegunem.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℝ} {Φ : S → E}

/-- Odwrócenie osobliwego czynnika w jednym wierszu jest mnożeniem
przez funkcję ograniczoną. Punkt na przekątnej ma miarę zero. -/
theorem integrable_of_row {u : S} (h : Integrable (sphereRow Φ u) surface) :
    Integrable Φ surface := by
  let d : S → ℝ := fun v => ‖u.val - v.val‖ ^ 2
  have hd : Continuous d := by unfold d; fun_prop
  have hb : ∀ᵐ v ∂surface, ‖d v‖ ≤ 4 := by
    filter_upwards with v
    have hl := norm_sub_le u.val v.val
    rw [norm_one, norm_one] at hl
    rw [Real.norm_of_nonneg (show 0 ≤ d v from sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (by norm_num)
  refine (h.bdd_smul 4 hd.aestronglyMeasurable hb).congr ?_
  filter_upwards [ae_ne u] with v hv
  have hv' : u.val ≠ v.val := fun e => hv (Subtype.ext e.symm)
  have he : d v ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv'))
  exact smul_inv_smul₀ he (Φ v)

theorem FockAE.integrable (h : FockAE k Φ) : Integrable Φ surface := by
  let _ : Nonempty S := ⟨pole⟩
  obtain ⟨_, hu⟩ := h.exists
  exact integrable_of_row hu.1

def excess (Φ : S → E) (M : ℝ) (v : S) : ℝ := max (‖Φ v‖ - M) 0

omit [NormedSpace ℝ E] in
theorem excess_nonneg (Φ : S → E) (M : ℝ) : 0 ≤ excess Φ M := fun _ => le_max_right _ _

omit [NormedSpace ℝ E] in
theorem integrable_excess (h : Integrable Φ surface) (M : ℝ) :
    Integrable (excess Φ M) surface :=
  (h.norm.sub (integrable_const M)).sup (integrable_const 0)

theorem split_kernel_bound (n : ℕ) (M : ℝ) (Φ : S → E) (u v : S) :
    ‖sphereRow Φ u v‖ ≤
      (n * ‖Φ v‖ + M * high n u v) + high n u v * excess Φ M v := by
  have h₁ : chord u v - n ≤ high n u v := le_max_left _ _
  have h₂ : ‖Φ v‖ - M ≤ excess Φ M v := le_max_left _ _
  rw [sphereRow, norm_smul, Real.norm_of_nonneg (chord_nonneg _ _)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (Φ v)),
    mul_le_mul_of_nonneg_left h₂ (high_nonneg n u v)]

theorem split_row_bound {u : S} (n : ℕ) (M : ℝ) (hf : Integrable Φ surface)
    (hu : Integrable (sphereRow Φ u) surface)
    (he : Integrable (fun v => high n u v * excess Φ M v) surface) :
    ‖sphereIntegral Φ u‖ ≤
      (n * (∫ v, ‖Φ v‖ ∂surface) + M * highMass n) + highOp n (excess Φ M) u := by
  have h₁ := hf.norm.const_mul (n : ℝ)
  have h₂ := (high_integrable n u).const_mul M
  have h₁₂ : Integrable (fun v => n * ‖Φ v‖ + M * high n u v) surface := h₁.add h₂
  calc
    _ ≤ ∫ v, ‖sphereRow Φ u v‖ ∂surface := norm_integral_le_integral_norm _
    _ ≤ ∫ v, (n * ‖Φ v‖ + M * high n u v) + high n u v * excess Φ M v ∂surface :=
      integral_mono hu.norm ((h₁.add h₂).add he) (split_kernel_bound n M Φ u)
    _ = _ := by
      rw [integral_add h₁₂ he, integral_add h₁ h₂, integral_const_mul,
        integral_const_mul, high_uniform, highOp]

/-- Nie zakładamy ani mierzalności, ani ograniczoności samej amplitudy.
Odzyskujemy obie z równania i jego warunku całkowalności. -/
theorem FockAE.bounded (h : FockAE k Φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ u ∂surface, ‖Φ u‖ ≤ M := by
  obtain ⟨n, hn⟩ := exists_small_high k
  let M := 2 * |k| * (n : ℝ) * (∫ v, ‖Φ v‖ ∂surface)
  have hM : 0 ≤ M :=
    mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _))
  have hf := h.integrable
  have he := integrable_excess hf M
  have hb : ∀ᵐ u ∂surface, excess Φ M u ≤ |k| * highOp n (excess Φ M) u := by
    filter_upwards [h, (high_joint n he).prod_right_ae] with u hu hi
    have heq := congrArg norm hu.2
    rw [norm_smul, Real.norm_eq_abs] at heq
    have hbound := mul_le_mul_of_nonneg_left (split_row_bound n M hf hu.1 hi) (abs_nonneg k)
    apply max_le
    · have hsize : M = 2 * |k| * (n : ℝ) * (∫ v, ‖Φ v‖ ∂surface) := rfl
      linarith only [heq, hbound, mul_le_mul_of_nonneg_right hn.le hM, hsize]
    · exact mul_nonneg (abs_nonneg k) (integral_nonneg (fun v =>
        mul_nonneg (high_nonneg n u v) (excess_nonneg Φ M v)))
  refine ⟨M, hM, ?_⟩
  filter_upwards [high_vanish he (excess_nonneg Φ M) hn hb] with u hu
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hu)

theorem FockAE.all_rows (h : FockAE k Φ) (u : S) : Integrable (sphereRow Φ u) surface := by
  obtain ⟨_, _, hb⟩ := h.bounded
  exact row_of_bound u h.integrable.aestronglyMeasurable hb

theorem CoulombAE.integrable {a g : ℝ} (ha : 0 < a) {ψ : P → E} (h : CoulombAE a g ψ) :
    Integrable ψ volume := by
  have hf := (coulomb_iff_fock_ae ha g ψ 0).mp h
  exact (pole_integrable_iff ha ψ 0).mp (hf.all_rows pole)

theorem CoulombEquation.integrable {a g : ℝ} (ha : 0 < a) {ψ : P → E}
    (h : CoulombEquation a g ψ) : Integrable ψ volume :=
  CoulombAE.integrable ha (g := g) (ae_of_all _ h)

end SeedCore.V5.B6Fock
