import SeedCore.V5.Green.B8DeltaElectricSample
import SeedCore.V5.Green.B8DeltaEdgeTaylor

/-!
The SEED integration-by-parts identity acts on the test by forward
differences. At the physical midpoint this can be replaced by the
classical derivative with a cubic error before dividing by the mesh.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h R M : ℝ} {φ : R3 → ℝ}

def linkDefect (h : ℝ) (φ : R3 → ℝ) (a : Fin 3) (i : Cube k) :=
  electro (n := side k) (φ ∘ grid h) a i + h * along (axes a) φ (edgeMid h (center k) i a)

theorem linkDefect_eq (hh : 0 < h) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (a : Fin 3) (i : Cube k) :
    linkDefect h φ a i = φ (grid h i) - φ (grid h i + h • axes a) +
      h * along (axes a) φ (grid h i + (h / 2) • axes a) := by
  rw [linkDefect, electro, neg_sub, Function.comp_apply, Function.comp_apply, sample_after hh hL hs,
    edgeMid_center]

theorem linkDefect_bound (hh : 0 < h) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M) (a : Fin 3) (i : Cube k) :
    |linkDefect h φ a i| ≤ M * h ^ 3 / 24 := by
  have he := edge_taylor_axis hφ hM (half_pos hh) (grid h i + (h / 2) • axes a)
    (axes a) (axes.orthonormal.norm_eq_one a)
  rw [add_sub_cancel_right, add_assoc, ← add_smul, add_halves, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    at he
  rw [linkDefect_eq hh hL hs, along]
  exact he.trans_eq (by ring)

theorem linkDefect_zero (hh : 0 < h) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (a : Fin 3) (i : Cube k)
    (hi : R + h ≤ ‖grid h i‖) : linkDefect h φ a i = 0 := by
  have hu (t : ℝ) (ht : 0 < t) : ‖grid h i‖ ≤ ‖grid h i + t • axes a‖ + t := by
    have he := norm_sub_le (grid h i + t • axes a) (t • axes a)
    rw [add_sub_cancel_right, norm_smul, axes.orthonormal.norm_eq_one, Real.norm_eq_abs,
      abs_of_pos ht, mul_one] at he
    exact he
  have hn : R < ‖grid h i + (h / 2) • axes a‖ := by linarith [hu _ (half_pos hh)]
  have he : φ =ᶠ[𝓝 (grid h i + (h / 2) • axes a)] (fun _ ↦ 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hn)] with x hx
    exact hs x (le_of_lt hx)
  rw [linkDefect_eq hh hL hs, hs _ (by linarith), hs _ (by linarith [hu h hh]), along, he.fderiv_eq]
  simp

theorem gridPair_links (k : ℕ) (hh : 0 < h) (φ : R3 → ℝ) :
    gridPair k h φ = ∑ a, ∑ i : Cube k,
      h ^ 3 * electricLink h (center k) i a * (electro (n := side k) (φ ∘ grid h) a i / h) := by
  let u := lapGreen (n := side k) (neutralPoint (center k))
  let v : ScalarField (side k) := φ ∘ grid h
  have he : gridPair k h φ = dotLinks (electro u) (electro v) := by
    rw [integration_by_parts]
    unfold gridPair latticePair
    change (∑ i : Cube k, h ^ 3 * (u i / h) * (lap (n := side k) v i / h ^ 2)) =
      ∑ i : Cube k, u i * lap (n := side k) v i
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  rw [he, dotLinks]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  unfold electricLink u v
  field_simp

theorem sampledLink_defect (k : ℕ) (hh : 0 < h) (φ : R3 → ℝ) :
    gridPair k h φ - (∑ a, sampledLink k h a (-along (axes a) φ)) =
      ∑ a, ∑ i : Cube k, electro (n := side k) (pointGreen k) a i * linkDefect h φ a i := by
  rw [gridPair_links k hh, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sampledLink, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, Pi.neg_apply, linkDefect, electricLink_displacement, displacement, sub_self, zero_add]
  field_simp
  ring

end SeedCore.V5.B8Delta
