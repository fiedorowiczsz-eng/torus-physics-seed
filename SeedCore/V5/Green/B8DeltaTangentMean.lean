import SeedCore.V5.Green.B8DeltaTangentBox
import SeedCore.V5.Green.B8DeltaTileShift

/-!
Taylor expansion of a shifted cell average around an arbitrary base
point. The affine first moment is computed exactly before estimating
the remainder. The volume boundary is only used through periodicity.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {u : R3 → ℝ} {x : R3}

def tangentMean (L : ℝ) (i : Cube k) (u : R3 → ℝ) (x v : R3) :=
  (∫ y in periodTile L i, tangentError u x (y + v - x)) / periodMesh L k ^ 3

def cellLinearTerm (L : ℝ) (i : Cube k) (u : R3 → ℝ) (x : R3) :=
  periodMesh L k * ∑ a, tileFraction L i x a * along (axes a) u x

theorem along_coordinate_sum (u : R3 → ℝ) (x y : R3) :
    along y u x = ∑ a, y a * along (axes a) u x := by
  have he : ∑ a, y a • axes a = y := axes.sum_repr y
  simpa only [along, map_sum, map_smul, smul_eq_mul] using (congrArg (fderiv ℝ u x) he).symm

theorem integral_cellLinearTerm (hL : 0 < L) (i : Cube k) (u : R3 → ℝ) (x : R3) :
    (∫ y in periodTile L i, along (x - y) u x) = periodMesh L k ^ 3 * cellLinearTerm L i u x := by
  simp_rw [along_coordinate_sum u x (x - _)]
  rw [integral_finsetSum]
  · simp only [PiLp.sub_apply, integral_mul_const, tileFraction_moment hL, cellLinearTerm,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · intro a _
    exact tile_integrable hL i (by fun_prop)

theorem tangentMean_eq (hL : 0 < L) (i : Cube k) (hu : Continuous u) (x v : R3) :
    tangentMean L i u x v =
      (∫ y in periodTile L i, u (y + v)) / periodMesh L k ^ 3 -
        u x + cellLinearTerm L i u x - along v u x := by
  have he (y : R3) : tangentError u x (y + v - x) =
      u (y + v) - u x + along (x - y) u x - along v u x := by
    rw [tangentError, add_sub_cancel, show y + v - x = v - (x - y) by abel,
      along, map_sub, along, along]
    ring
  have hc : Continuous (fun y ↦ u (y + v)) := hu.comp (continuous_id.add continuous_const)
  have hd : Continuous (fun y ↦ along (x - y) u x) := by unfold along; fun_prop
  have h₁ : Continuous (fun y ↦ u (y + v) - u x) := hc.sub continuous_const
  have h₂ : Continuous (fun y ↦ u (y + v) - u x + along (x - y) u x) := h₁.add hd
  have hh := periodMesh_pos hL k
  unfold tangentMean
  simp_rw [he]
  rw [integral_sub (tile_integrable hL i h₂) (tile_integrable hL i continuous_const),
    integral_add (tile_integrable hL i h₁) (tile_integrable hL i hd),
    integral_sub (tile_integrable hL i hc) (tile_integrable hL i continuous_const),
    setIntegral_const, setIntegral_const, volumeReal_periodTile hL,
    smul_eq_mul, smul_eq_mul, integral_cellLinearTerm hL]
  field_simp

theorem tangentMean_zero (hL : 0 < L) (i : Cube k) (hu : Continuous u) (x : R3) :
    tangentMean L i u x 0 = tileAverage L k (periodClass L hu) i -
      u x + cellLinearTerm L i u x := by
  rw [tangentMean_eq hL i hu, tileAverage_class hL hu, along, map_zero, sub_zero]
  simp only [add_zero]

theorem tangentMean_after (hL : 0 < L) (i : Cube k) (hp : cubePeriodic L u)
    (hu : Continuous u) (x : R3) (a : Fin 3) :
    tangentMean L i u x (periodMesh L k • axes a) =
      tileAverage L k (periodClass L hu) (after (n := side k) a i) -
        u x + cellLinearTerm L i u x - periodMesh L k * along (axes a) u x := by
  rw [tangentMean_eq hL i hu, ← tileAverage_after hL, periodClass_translate hL hp hu,
    tileAverage_class hL, along_smul_vector, Pi.smul_apply, smul_eq_mul]
  rfl

theorem tangentMean_square_bound (hL : 0 < L) (hu : ContDiff ℝ 2 u) {i : Cube k}
    (hx : x ∈ periodTile L i) {v : R3} (hv : ∀ a, |v a| ≤ periodMesh L k) :
    periodMesh L k ^ 3 * tangentMean L i u x v ^ 2 ≤ tangentBox (periodMesh L k) u x := by
  have hc : Continuous (fun y ↦ tangentError u x (y + v - x)) := by
    have hc' := hu.continuous
    unfold tangentError along
    fun_prop
  exact (square_mean_le hL i (tile_integrable hL i hc) (tile_integrable hL i (hc.pow 2))).trans
    (tangentBox_tile hL hu hx hv)

end SeedCore.V5.B8Delta
