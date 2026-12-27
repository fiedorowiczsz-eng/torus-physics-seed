import SeedCore.V5.Green.B8DeltaTileAverage

/-!
The local affine reconstruction uses the cell value and the three
forward neighbors, with slope increments measured from the exact
centroid. It preserves the cell average of each input.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {x : R3}

def tileCentroid (L : ℝ) (i : Cube k) (a : Fin 3) :=
  (∫ y in periodTile L i, y a) / periodMesh L k ^ 3

def tileFraction (L : ℝ) (i : Cube k) (x : R3) (a : Fin 3) :=
  (x a - tileCentroid L i a) / periodMesh L k

theorem tile_integrable (hL : 0 < L) (i : Cube k) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (periodTile L i) volume :=
  (periodCell_integrable hL hf).mono_set (periodTile_subset hL i)

theorem tileFraction_continuous (L : ℝ) (i : Cube k) (a : Fin 3) :
    Continuous (fun x ↦ tileFraction L i x a) := by
  unfold tileFraction
  fun_prop

theorem tileFraction_mean (hL : 0 < L) (i : Cube k) (a : Fin 3) :
    (∫ x in periodTile L i, tileFraction L i x a) = 0 := by
  have hh := periodMesh_pos hL k
  have hc : Continuous (fun x : R3 ↦ x a) := by fun_prop
  unfold tileFraction
  rw [integral_div, integral_sub (tile_integrable hL i hc)
    (tile_integrable hL i continuous_const), setIntegral_const, volumeReal_periodTile hL,
    smul_eq_mul, tileCentroid, mul_div_cancel₀ _ (by positivity), sub_self, zero_div]

theorem tileFraction_moment (hL : 0 < L) (i : Cube k) (x : R3) (a : Fin 3) :
    (∫ y in periodTile L i, x a - y a) =
      periodMesh L k ^ 3 * tileFraction L i x a * periodMesh L k := by
  have hh := periodMesh_pos hL k
  have hc : Continuous (fun y : R3 ↦ y a) := by fun_prop
  rw [integral_sub (tile_integrable hL i continuous_const) (tile_integrable hL i hc),
    setIntegral_const, volumeReal_periodTile hL, smul_eq_mul, tileFraction, tileCentroid]
  field_simp

theorem tileFraction_bound (hL : 0 < L) {i : Cube k} (hx : x ∈ periodTile L i) (a : Fin 3) :
    |tileFraction L i x a| ≤ 1 := by
  have hh := periodMesh_pos hL k
  have hs : volume (periodTile L i) < ∞ := by rw [volume_periodTile]; finiteness
  have he := norm_setIntegral_le_of_norm_le_const (f := fun y : R3 ↦ x a - y a) hs
    (C := periodMesh L k) (fun _ hy ↦ by rw [Real.norm_eq_abs]; exact periodTile_coords hx hy a)
  rw [tileFraction_moment hL i x a, volumeReal_periodTile hL, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_of_pos hh, abs_of_pos (by positivity : 0 < periodMesh L k ^ 3)] at he
  apply (mul_le_mul_iff_right₀ (show 0 < periodMesh L k ^ 3 by positivity)).mp
  apply (mul_le_mul_iff_left₀ hh).mp
  rwa [mul_one, mul_comm (periodMesh L k ^ 3) (periodMesh L k)]

def affineBlend (ρ : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ) :=
  c + ∑ a, ρ a * (v a - c)

theorem affineBlend_abs {ρ : Fin 3 → ℝ} (hρ : ∀ a, |ρ a| ≤ 1) (c : ℝ) (v : Fin 3 → ℝ) :
    |affineBlend ρ c v| ≤ 4 * |c| + ∑ a, |v a| := by
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  calc
    _ ≤ |c| + ∑ a, (|v a| + |c|) := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hρ a)).trans (abs_sub _ _)
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]; ring

theorem affineBlend_sq {ρ : Fin 3 → ℝ} (hρ : ∀ a, |ρ a| ≤ 1) (c : ℝ) (v : Fin 3 → ℝ) :
    affineBlend ρ c v ^ 2 ≤ 7 * (4 * c ^ 2 + ∑ a, v a ^ 2) := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (affineBlend_abs hρ c v) 2).trans ?_
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 ↦ (1 : ℝ))
    (fun a ↦ |v a|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Nat.cast_ofNat, mul_one] at he
  nlinarith [sq_abs c, sq_nonneg (3 * |c| - ∑ a, |v a|)]

end SeedCore.V5.B8Delta
