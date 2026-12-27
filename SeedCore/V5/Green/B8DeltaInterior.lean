import SeedCore.V5.Green.B8DeltaBarrier
import SeedCore.V5.Green.B8DeltaGlobal

/-!
Interior point estimates for discrete harmonic functions. The barrier
and self-adjointness give an explicit L¹ mean estimate. Absolute flux
then gives inverse-square decay for an electrostatic component.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {m k : ℕ} {R : ℝ}

theorem lap_abs_le (u : Tor m → ℝ) (i : Tor m) :
    lap (n := side m) (fun j ↦ |u j|) i ≤ polarity (u i) * lap (n := side m) u i := by
  rw [lap_centered, lap_centered, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  linarith [polarity_self (u i), polarity_le (u i) (u (after a i)),
    polarity_le (u i) (u (before a i))]

/-- A local mean estimate at the centre, with absolute numerical constants. -/
theorem discrete_interior (hR : 32 ≤ R) (hk : R ≤ (↑(k / 2) : ℝ)) (u : Cube k → ℝ)
    (hu : ∀ i, ‖grid 1 i‖ < R → lap (n := side k) u i = 0) :
    barrierCharge * |u (center k)| ≤
      (∑ i ∈ gridBall k 1 (R + 1), |u i|) * (18 / R ^ 3) := by
  have hr : 0 < R := by linarith
  have h₀ : (∑ i, |u i| * gridLap 1 (barrier R) i) ≤ 0 := by
    unfold gridLap
    rw [lap_reciprocity]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : ‖grid 1 i‖ < R
    · have h := lap_abs_le (m := k) u i
      rw [hu i hi, mul_zero] at h
      exact mul_nonpos_of_nonneg_of_nonpos (shellWeight_nonneg hr (radialSquare_pos _)) h
    · simp only [Function.comp_apply, barrier_support hr _ (le_of_not_gt hi), zero_mul, le_refl]
  calc
    _ = ∑ i, |u i| * (if i = center k then barrierCharge else 0) := by
      simp [mul_comm]
    _ ≤ ∑ i, |u i| * (gridLap 1 (barrier R) i +
        (if ‖grid 1 i‖ < R + 1 then 18 / R ^ 3 else 0)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (barrier_stencil hR hk i)
        (abs_nonneg _)
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib, gridBall, Finset.sum_filter,
        Finset.sum_mul, ite_mul, mul_ite, mul_zero, zero_mul]
      exact add_le_of_nonpos_left h₀

theorem slice_shifted_flux (p v : Tor m) (a : Fin 3) (t : Fin (m + 1)) :
    (∑ i ∈ slice a t, |electro (chargeGreen p) a (v + i)|) ≤ 1 := by
  have he := Equiv.sum_comp (Equiv.addLeft v)
    (fun i ↦ if i a = v a + t then |electro (chargeGreen p) a i| else 0)
  rw [slice, Finset.sum_filter]
  simp only [Equiv.coe_addLeft, Pi.add_apply, add_right_inj] at he
  rw [he, ← Finset.sum_filter]
  exact flux_le_one p a _

/-- Count only the slices meeting the ball. -/
theorem gridBall_flux (hR : 32 ≤ R) (p v : Tor k) (a : Fin 3) :
    (∑ i ∈ gridBall k 1 (R + 1), |electro (chargeGreen p) a (v + i)|) ≤ 3 * R := by
  let t := ⌈R + 1⌉₊
  let s := Finset.univ.filter fun j : Fin (k + 1) ↦ k / 2 ≤ j.val + t ∧ j.val ≤ k / 2 + t
  have hcard : s.card ≤ 2 * t + 1 := by
    let j : ↥s → Fin (2 * t + 1) := fun i ↦
      ⟨i.val.val + t - k / 2, by have h := (Finset.mem_filter.mp i.property).2; omega⟩
    have hj : Function.Injective j := by
      intro i i' he
      apply Subtype.ext
      apply Fin.ext
      have h := congrArg Fin.val he
      have h₁ := (Finset.mem_filter.mp i.property).2
      have h₂ := (Finset.mem_filter.mp i'.property).2
      dsimp [j] at h
      omega
    simpa using Fintype.card_le_of_injective j hj
  let f := fun i : Tor k ↦ |electro (chargeGreen p) a (v + i)|
  have hs : gridBall k 1 (R + 1) ⊆ Finset.univ.filter (fun i : Tor k ↦ i a ∈ s) := by
    intro i hi
    have he := grid_coord_bound one_pos (mem_gridBall.mp hi) a
    simp only [div_one] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hs (fun _ _ _ ↦ abs_nonneg _)).trans ?_
  have he : (∑ i ∈ Finset.univ.filter (fun i : Tor k ↦ i a ∈ s), f i) =
      ∑ j ∈ s, ∑ i ∈ slice a j, f i := by
    simp only [slice, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  rw [he]
  refine (Finset.sum_le_sum (fun j _ ↦ slice_shifted_flux p v a j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard' : (s.card : ℝ) ≤ 2 * (t : ℝ) + 1 := by exact_mod_cast hcard
  have hceil : (t : ℝ) < R + 1 + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

end SeedCore.V5.B8Delta
