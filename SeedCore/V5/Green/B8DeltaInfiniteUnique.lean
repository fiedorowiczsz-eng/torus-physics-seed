import SeedCore.V5.Green.B8DeltaInfiniteGreen

/-!
Decay at spatial infinity fixes the additive freedom on the infinite
lattice. A one-sided maximum principle also settles the sign of the
limiting point potential.
-/

set_option autoImplicit false

noncomputable section

open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

def vanishesOnLattice (u : Z3 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ m : Z3, R ≤ ‖integerPoint m‖ → |u m| ≤ ε

theorem infiniteGreen_decay : vanishesOnLattice infiniteGreen := by
  obtain ⟨B, _, hB⟩ := infiniteGreen_coulomb_bound
  have ht := ((tendsto_pow_atTop (n := 3) (by decide)).comp
    (tendsto_atTop_add_const_right (atTop : Filter ℝ) 1 tendsto_id)).const_div_atTop B
  have hu := (tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop (1 / (4 * π))
  have hv := ht.add hu
  rw [zero_add] at hv
  intro ε hε
  obtain ⟨R, hr⟩ := eventually_atTop.mp (hv.eventually (ge_mem_nhds hε))
  refine ⟨R, fun m hm ↦ ?_⟩
  have he := abs_sub_le (infiniteGreen m) (green (integerPoint m)) 0
  rw [sub_zero, sub_zero, abs_of_nonneg (green_nonneg _), green] at he
  refine he.trans ((add_le_add (hB m) le_rfl).trans ?_)
  rw [← div_div]
  exact hr _ hm

theorem vanishesOnLattice.sub {u v : Z3 → ℝ} (hu : vanishesOnLattice u)
    (hv : vanishesOnLattice v) : vanishesOnLattice (u - v) := by
  intro ε hε
  obtain ⟨R, hR⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨S, hS⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨max R S, fun m hm ↦ ?_⟩
  exact (abs_sub _ _).trans ((add_le_add (hR m ((le_max_left _ _).trans hm))
    (hS m ((le_max_right _ _).trans hm))).trans_eq (add_halves ε))

theorem integerLap_nonnegative {u : Z3 → ℝ} (hd : vanishesOnLattice u)
    (hu : ∀ m, 0 ≤ integerLap u m) (m : Z3) : 0 ≤ u m := by
  by_contra! h
  let ε := -u m / 4
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨S, hS⟩ := hd ε hp
  let R := max S ‖integerPoint m‖
  have hr : 0 ≤ R := (norm_nonneg _).trans (le_max_right _ _)
  let D := ε / (R + 1) ^ 2
  have hD : 0 < D := by unfold D; positivity
  let v := fun n ↦ -u n + D * ‖integerPoint n‖ ^ 2
  obtain ⟨n, hn, hv⟩ := integerBall_max (by positivity : 0 < R + 1) v
  have he : R ≤ ‖integerPoint n‖ := by
    by_contra! hi
    have hg : integerLap v n =
        -integerLap u n + D * integerLap (fun j ↦ ‖integerPoint j‖ ^ 2) n := by
      rw [integerLap, integerLap, integerLap, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by unfold v; ring
    rw [integerLap_square] at hg
    linarith [integerLap_at_max hi hv, hu n]
  have hw : v n ≤ ε + ε := by
    have h₁ := (neg_le_abs _).trans (hS n ((le_max_left _ _).trans he))
    exact add_le_add h₁ ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn.le 2)
      hD.le).trans_eq (div_mul_cancel₀ _ (by positivity)))
  have ht : -u m ≤ ε + ε :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ D * ‖integerPoint m‖ ^ 2)).trans
      ((hv m ((le_max_right _ _).trans_lt (by linarith : R < R + 1))).trans hw)
  unfold ε at ht
  linarith

theorem infiniteGreen_nonneg (m : Z3) : 0 ≤ infiniteGreen m :=
  integerLap_nonnegative infiniteGreen_decay (fun n ↦ by
    rw [infiniteGreen_lap, integerSource]; split <;> norm_num) m

theorem infiniteGreen_unique {u : Z3 → ℝ} (h : vanishesOnLattice u)
    (he : ∀ m, integerLap u m = integerSource m) : u = infiniteGreen := by
  funext m
  have h₁ := integerLap_nonnegative (h.sub infiniteGreen_decay)
    (fun n ↦ by rw [integerLap_sub, he, infiniteGreen_lap, sub_self]) m
  have h₂ := integerLap_nonnegative (infiniteGreen_decay.sub h)
    (fun n ↦ by rw [integerLap_sub, he, infiniteGreen_lap, sub_self]) m
  exact le_antisymm (sub_nonneg.mp h₂) (sub_nonneg.mp h₁)

end SeedCore.V5.B8Delta
