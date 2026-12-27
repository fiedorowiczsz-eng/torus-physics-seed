import SeedCore.V5.Green.B8DeltaAsymptotic
import SeedCore.V5.Green.B8DeltaEnergy

/-!
Electrostatic meaning of the pointwise limit. The two diagonal self
energies diverge, whereas the interaction of opposite charges has the
finite attractive Coulomb limit with the Euclidean coefficient.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

theorem pointGreen_displacement {k : ℕ} (p q : Cube k) :
    pointGreen k (displacement p q) = lapGreen (n := side k) (neutralPoint p) q := by
  have he := chargeGreen_translation (m := k) p q (center k - p)
  rw [sub_add_cancel] at he
  exact he

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {x : R3} {Q : ℝ}

/-- The actual discrete Green function of a neutralized unit charge. -/
theorem lapGreen_coulomb_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (p q : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (h j) (displacement (p j) (q j))) l (𝓝 x)) :
    Tendsto (fun j ↦ lapGreen (n := side (k j)) (neutralPoint (p j)) (q j) / h j)
      l (𝓝 (1 / (4 * π * ‖x‖))) := by
  simp only [← pointGreen_displacement]
  exact scaledGreen_tendsto hh hL (fun j ↦ displacement (p j) (q j)) hx hd

/-- The diagonal has a genuine singularity even on the expanding torus. -/
theorem scaledGreen_diagonal_atTop (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (i : ∀ j, Cube (k j)) :
    Tendsto (fun j ↦ chargeGreen (m := k j) (i j) (i j) / h j) l atTop := by
  have he := hh.inv_tendsto_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 144)
  refine tendsto_atTop_mono' l ?_ he
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    hL.eventually (eventually_gt_atTop (0 : ℝ))] with j hj hkj
  change 0 < h j at hj
  change 0 < (k j : ℝ) * h j at hkj
  have hn : 0 < k j := Nat.pos_of_ne_zero (fun hz ↦ by simp [hz] at hkj)
  change 1 / 144 * (h j)⁻¹ ≤ _
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (chargeGreen_diagonal_lower (m := k j) (by omega) (i j)) hj.le

theorem selfEnergy_atTop (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hQ : Q ≠ 0) (i : ∀ j, Cube (k j)) :
    Tendsto (fun j ↦ selfEnergy (m := k j) (h j) Q (i j)) l atTop :=
  (scaledGreen_diagonal_atTop hh hL i).const_mul_atTop (by positivity : 0 < Q ^ 2 / 2)

/-- The physically scaled SEED interaction tends to the free-space Coulomb
energy at every nonzero displacement. -/
theorem dipole_interaction_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (Q : ℝ)
    (i : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hi : Tendsto (fun j ↦ grid (h j) (i j)) l (𝓝 x)) :
    Tendsto (fun j ↦ dipoleEnergy (m := k j) (h j) Q (center (k j)) (i j) -
      selfEnergy (m := k j) (h j) Q (center (k j)) -
      selfEnergy (m := k j) (h j) Q (i j)) l (𝓝 (-(Q ^ 2) / (4 * π * ‖x‖))) := by
  simp only [dipole_interaction]
  rw [show -(Q ^ 2) / (4 * π * ‖x‖) = -(Q ^ 2) * (1 / (4 * π * ‖x‖)) by ring]
  exact (scaledGreen_tendsto hh hL i hx hi).const_mul _

theorem dipoleEnergy_atTop (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hQ : Q ≠ 0) (i : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hi : Tendsto (fun j ↦ grid (h j) (i j)) l (𝓝 x)) :
    Tendsto (fun j ↦ dipoleEnergy (m := k j) (h j) Q (center (k j)) (i j)) l atTop := by
  have h₁ := selfEnergy_atTop hh hL hQ (fun j ↦ center (k j))
  have h₂ := selfEnergy_atTop hh hL hQ i
  have h₃ := dipole_interaction_limit hh hL Q i hx hi
  let c := -(Q ^ 2) / (4 * π * ‖x‖)
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [h₁.eventually (eventually_ge_atTop (b - c + 1)),
    h₂.eventually (eventually_ge_atTop (0 : ℝ)),
    h₃.eventually (le_mem_nhds (show c - 1 < c by linarith))] with j h₁j h₂j h₃j
  change b - c + 1 ≤ selfEnergy (m := k j) (h j) Q (center (k j)) at h₁j
  change 0 ≤ selfEnergy (m := k j) (h j) Q (i j) at h₂j
  change c - 1 ≤ dipoleEnergy (m := k j) (h j) Q (center (k j)) (i j) -
    selfEnergy (m := k j) (h j) Q (center (k j)) -
    selfEnergy (m := k j) (h j) Q (i j) at h₃j
  linarith

end SeedCore.V5.B8Delta
