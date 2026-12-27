import SeedCore.V5.Green.B8DeltaInfiniteGreen
import SeedCore.V5.Green.B8DeltaLocalSlope

/-!
A local estimate for discrete harmonic functions on the integer lattice.
Restriction to a sufficiently large cube turns the interior equation
into the SEED stencil exactly. The radius is decreased by N/16 per
forward difference, where N is the size of the auxiliary cube.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

def integerStep (a : Fin 3) (f : Z3 → ℝ) (m : Z3) := f (m + integerAxis a) - f m

def integerCurvature (a : Fin 3) (f : Z3 → ℝ) (m : Z3) :=
  f (m + integerAxis a) + f (m - integerAxis a) - 2 * f m

def integerHarmonicBound (f : Z3 → ℝ) (R A : ℝ) : Prop :=
  ∀ m : Z3, ‖integerPoint m‖ < R → |f m| ≤ A ∧ integerLap f m = 0

variable {k : ℕ} {m : Z3} {R A : ℝ}

theorem integerPoint_add (m n : Z3) :
    integerPoint (m + n) = integerPoint m + integerPoint n := by ext a; simp

theorem integerLap_integerStep (a : Fin 3) (f : Z3 → ℝ) (m : Z3) :
    integerLap (integerStep a f) m = integerLap f (m + integerAxis a) - integerLap f m := by
  rw [integerLap, integerLap, integerLap, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [integerStep, integerStep, integerStep, add_right_comm m (integerAxis b),
      sub_add_eq_add_sub]
    ring

theorem integerCurvature_eq (a : Fin 3) (f : Z3 → ℝ) (m : Z3) :
    integerCurvature a f m = integerStep a (integerStep a f) (m - integerAxis a) := by
  simp only [integerCurvature, integerStep, sub_add_cancel]
  ring

theorem integerLap_translate (f : Z3 → ℝ) (m n : Z3) :
    integerLap (fun i ↦ f (m + i)) n = integerLap f (m + n) := by
  simp only [integerLap, add_assoc, add_sub_assoc]

theorem integerLap_restrict (f : Z3 → ℝ) (i : Cube k)
    (hi : ‖grid 1 i‖ + 1 < width k / 2) :
    lap (n := side k) (f ∘ integerOffset) i = integerLap f (integerOffset i) := by
  have he := integerLap_pullback k (f ∘ integerOffset) (integerOffset i)
  rw [integerNode_offset] at he
  rw [← he]
  refine integerLap_congr fun n hn ↦ ?_
  rw [integerPoint_offset] at hn
  simp only [Function.comp_apply, integerOffset_node (hn.trans_lt hi)]

theorem integerHarmonicBound_step :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 4096 ≤ width k → ∀ R A : ℝ, 0 < A → ∀ f : Z3 → ℝ,
      integerHarmonicBound f R A → ∀ a,
      integerHarmonicBound (integerStep a f) (R - width k / 16) (B * A / width k) := by
  obtain ⟨B, hb, hB⟩ := local_slope_center
  refine ⟨128 * (B + 1), by positivity, ?_⟩
  intro k hk R A ha f hf a m hm
  let h := 128 / width k
  have hp := width_pos k
  have hh : 0 < h := by unfold h; positivity
  have hs : h ≤ 1 / 32 := (div_le_iff₀ hp).mpr (by linarith)
  have hc : 4 ≤ (↑(k / 2) : ℝ) * h := by
    have hu : width k ≤ 2 * (↑(k / 2) : ℝ) + 2 := by unfold width; exact_mod_cast
      (show k + 1 ≤ 2 * (k / 2) + 2 by omega)
    rw [show h = 128 / width k from rfl, ← mul_div_assoc, le_div_iff₀ hp]
    linarith
  let g := fun n ↦ f (m + n)
  have hu (i : Cube k) (hi : ‖grid h i‖ < 5) :
      |(g ∘ integerOffset) i| ≤ A ∧ |lap (n := side k) (g ∘ integerOffset) i| ≤ A * h ^ 2 := by
    rw [norm_grid_rescale, abs_of_pos hh, show h = 128 / width k from rfl,
      div_mul_eq_mul_div, div_lt_iff₀ hp] at hi
    have hq : ‖integerPoint (m + integerOffset i)‖ < R := by
      rw [integerPoint_add, integerPoint_offset]
      exact (norm_add_le _ _).trans_lt (by linarith)
    obtain ⟨hu, hz⟩ := hf _ hq
    refine ⟨hu, ?_⟩
    rw [integerLap_restrict g i (by linarith), integerLap_translate, hz, abs_zero]
    positivity
  have he := hB k h hh hs hc A ha (g ∘ integerOffset) hu a
  have hx : integerOffset (after (n := side k) a (center k)) = integerAxis a := by
    rw [← integerNode_zero k, ← integerNode_after, integerOffset_node, zero_add]
    rw [integerPoint_add_axis, integerPoint_zero, zero_add, axes.orthonormal.norm_eq_one]
    change 1 < width k / 2
    linarith
  simp only [electro, Function.comp_apply, hx, integerOffset_center, g, add_zero, abs_neg] at he
  constructor
  · refine he.trans ?_
    rw [show h = 128 / width k from rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hp.le
  · have hm' : ‖integerPoint (m + integerAxis a)‖ < R := by
      rw [integerPoint_add_axis]
      exact (norm_add_le _ _).trans_lt (by rw [axes.orthonormal.norm_eq_one]; linarith)
    rw [integerLap_integerStep, (hf _ hm').2, (hf m (by linarith)).2, sub_zero]

theorem integerHarmonicBound_curvature :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 4096 ≤ width k → ∀ R A : ℝ, 0 < A → ∀ f : Z3 → ℝ,
      integerHarmonicBound f R A → ∀ a,
      integerHarmonicBound (integerCurvature a f) (R - 3 * width k / 16) (D * A / width k ^ 2) := by
  obtain ⟨B, hb, hB⟩ := integerHarmonicBound_step
  refine ⟨B ^ 2, by positivity, ?_⟩
  intro k hk R A ha f hf a m hm
  have hp := width_pos k
  have he := hB k hk _ _ (by positivity) _ (hB k hk R A ha f hf a) a
  have ht := he (m - integerAxis a) (by
    rw [integerPoint_sub_axis]
    exact (norm_sub_le _ _).trans_lt (by rw [axes.orthonormal.norm_eq_one]; linarith))
  have hu : integerCurvature a f = fun j ↦ integerStep a (integerStep a f) (-integerAxis a + j) := by
    funext j
    rw [integerCurvature_eq, sub_eq_neg_add]
  constructor
  · rw [integerCurvature_eq]
    exact ht.1.trans_eq (by ring)
  · rw [hu, integerLap_translate, neg_add_eq_sub]
    exact ht.2

end SeedCore.V5.B8Delta
