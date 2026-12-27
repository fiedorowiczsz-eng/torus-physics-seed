import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Lemat podstawowy rachunku wariacyjnego dla przedziału -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Metric Filter
open scoped Topology ContDiff

/-- Funkcje gładkie o nośniku domkniętym zawartym we wnętrzu pierścienia. -/
def Test (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Ioo a b

variable {a b : ℝ} {φ : ℝ → ℝ}

theorem Test.ends (h : Test a b φ) : φ a = 0 ∧ φ b = 0 := by
  constructor
  · by_contra hn
    exact (lt_irrefl a) (h.2 (subset_closure (show a ∈ Function.support φ from hn))).1
  · by_contra hn
    exact (lt_irrefl b) (h.2 (subset_closure (show b ∈ Function.support φ from hn))).2

/-- Lokalizacja w punkcie, w którym wartość `g` nie znika.
Iloczyn z `g x` pozwala rozważyć oba znaki jednocześnie. -/
theorem detecting_test {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    {x : ℝ} (hx : x ∈ Ioo a b) (hn : g x ≠ 0) :
    ∃ φ, Test a b φ ∧ 0 < g x * ∫ r in a..b, g r * φ r := by
  have hc : ContinuousAt g x :=
    (hg x (mem_Icc_of_Ioo hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hpos : {r | 0 < g x * g r} ∈ 𝓝 x :=
    (continuousAt_const.mul hc).preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.mpr hn))
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) hpos)
  let ψ : ContDiffBump x := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hs : tsupport ψ ⊆ Ioo a b := by
    rw [ψ.tsupport_eq]
    exact fun _ hy => (hball hy).1
  refine ⟨ψ, ⟨ψ.contDiff, hs⟩, ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_pos (hx.1.trans hx.2)
    (continuousOn_const.mul (hg.mul ψ.continuous.continuousOn))
  · intro r _
    rw [← mul_assoc]
    by_cases hr : r ∈ ball x ψ.rOut
    · exact mul_nonneg (le_of_lt (hball (ball_subset_closedBall hr)).2) ψ.nonneg
    · change 0 ≤ g x * g r * ψ r
      rw [ψ.zero_of_le_dist (le_of_not_gt hr), mul_zero]
  · refine ⟨x, mem_Icc_of_Ioo hx, ?_⟩
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hn) (ψ.pos_of_mem_ball (mem_ball_self ψ.rOut_pos))

/-- Zerowanie wszystkich testów wymusza równość w każdym punkcie.
Końce odzyskujemy z ciągłości i gęstości wnętrza. -/
theorem fundamental_lemma {g : ℝ → ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ φ, Test a b φ → (∫ r in a..b, g r * φ r) = 0) :
    ∀ x ∈ Icc a b, g x = 0 := by
  have ho : EqOn g (fun _ => 0) (Ioo a b) := by
    intro x hx
    by_contra hn
    obtain ⟨ψ, hψ, hgt⟩ := detecting_test hg hx hn
    rw [h ψ hψ, mul_zero] at hgt
    exact lt_irrefl _ hgt
  have hd : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
  exact fun _ hx => ho.of_subset_closure hg continuousOn_const Ioo_subset_Icc_self hd hx

end SeedCore.V5.B4EY
