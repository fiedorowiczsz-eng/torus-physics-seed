import SeedCore.V5.Green.B8DeltaElectric
import SeedCore.V5.Green.B8DeltaDipoleVolume
import SeedCore.V5.Green.B8DeltaElectricImage

/-!
The SEED link directed along axis a starts at the observer q. Express
its cyclic displacement relative to the source p, and use the physical
midpoint of this oriented edge to compare with the continuum field.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ}

def integerMid (m : Z3) (a : Fin 3) := integerPoint m + (1 / 2 : ℝ) • axes a

def edgeMid (h : ℝ) (p q : Cube k) (a : Fin 3) := grid h (displacement p q) + (h / 2) • axes a

def electricLink (h : ℝ) (p q : Cube k) (a : Fin 3) :=
  electro (n := side k) (lapGreen (neutralPoint p)) a q / h ^ 2

theorem integerMid_apply (m : Z3) (a : Fin 3) :
    integerMid m a a = integerPoint m a + 1 / 2 := by
  simp [integerMid, axes]

theorem integerMid_lower (m : Z3) (a : Fin 3) : 1 / 2 ≤ ‖integerMid m a‖ := by
  refine le_trans ?_ (PiLp.norm_apply_le (integerMid m a) a)
  rw [Real.norm_eq_abs, integerMid_apply, integerPoint_apply]
  by_cases hm : 0 ≤ m a
  · have hu : (0 : ℝ) ≤ (m a : ℝ) := by exact_mod_cast hm
    exact (by linarith : 1 / 2 ≤ (m a : ℝ) + 1 / 2).trans (le_abs_self _)
  · have hu : (m a : ℝ) ≤ -1 := by exact_mod_cast (show m a ≤ -1 by omega)
    exact (by linarith : 1 / 2 ≤ -((m a : ℝ) + 1 / 2)).trans (neg_le_abs _)

theorem integerMid_compare (m : Z3) (a : Fin 3) :
    ‖integerPoint m‖ + 1 ≤ 4 * ‖integerMid m a‖ ∧ ‖integerMid m a‖ ≤ ‖integerPoint m‖ + 1 := by
  have hn : ‖(1 / 2 : ℝ) • axes a‖ = 1 / 2 := by
    rw [norm_smul, axes.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have he := norm_sub_le (integerMid m a) ((1 / 2 : ℝ) • axes a)
  rw [show integerMid m a - (1 / 2 : ℝ) • axes a = integerPoint m from add_sub_cancel_right _ _, hn] at he
  refine ⟨by linarith [integerMid_lower m a], ?_⟩
  exact (norm_add_le _ _).trans (by rw [hn]; linarith)

theorem integerMid_endpoints (m : Z3) (a : Fin 3) :
    integerMid m a - (1 / 2 : ℝ) • axes a = integerPoint m ∧
    integerMid m a + (1 / 2 : ℝ) • axes a = integerPoint m + axes a := by
  unfold integerMid
  rw [add_sub_cancel_right, add_assoc, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  exact ⟨rfl, rfl⟩

theorem edgeMid_eq (h : ℝ) (p q : Cube k) (a : Fin 3) :
    edgeMid h p q a = h • integerMid (dipoleOffset p q) a := by
  have he : grid h (displacement p q) = h • grid 1 (displacement p q) := by
    ext b
    rw [PiLp.smul_apply, smul_eq_mul, grid_rescale]
  rw [edgeMid, integerMid, smul_add, dipoleOffset, integerPoint_offset, he,
    smul_smul, mul_one_div]

theorem edgeMid_norm (hh : 0 < h) (p q : Cube k) (a : Fin 3) :
    separation h p q + h ≤ 4 * ‖edgeMid h p q a‖ ∧ ‖edgeMid h p q a‖ ≤ separation h p q + h := by
  rw [edgeMid_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hh, separation_eq hh]
  obtain ⟨hl, hu⟩ := integerMid_compare (dipoleOffset p q) a
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl hh.le]
  · linarith [mul_le_mul_of_nonneg_left hu hh.le]

theorem edgeMid_ne_zero (hh : 0 < h) (p q : Cube k) (a : Fin 3) :
    edgeMid h p q a ≠ 0 := by
  apply norm_pos_iff.mp
  have he := (edgeMid_norm hh p q a).1
  unfold separation at he
  linarith [norm_nonneg (grid h (displacement p q))]

theorem electricLink_eq (h : ℝ) (p q : Cube k) (a : Fin 3) :
    electricLink h p q a = finiteEdge k a (dipoleOffset p q) / h ^ 2 := by
  have he : after (n := side k) a (displacement p q) =
      displacement p (after (n := side k) a q) := (shift_after _ _ _).symm
  rw [electricLink, electro, neg_sub, finiteEdge, finiteKernel, finiteKernel,
    integerNode_after, dipoleOffset, integerNode_offset, he, pointGreen_displacement,
    pointGreen_displacement]

end SeedCore.V5.B8Delta
