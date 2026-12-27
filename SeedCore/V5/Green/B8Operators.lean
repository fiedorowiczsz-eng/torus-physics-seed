import SeedCore.V5.Green.B8Band
import SeedCore.V5.Green.B8Mult
import SeedCore.V5.Green.B8GreenSeries

/-!
Sharp operator-norm estimate on the complete L² torus. The discretization
uses Fourier projection to balanced residues. The same projection
makes the bias formula a strong limit on all of L², without assuming
point values, any derivative or absolute convergence of the source.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Multiplier

open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq)
open B8Green MeasureTheory UnitAddTorus Filter Topology Real

local instance measure_B8Operators : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Operators : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem free_bound (k : Wave) : |freeCoeff k| ≤ ‖periodicGreen‖ := by
  have hh := lp.norm_apply_le_norm (by simp : (2:ENNReal) ≠ 0) (F periodicGreen) k
  rw [F,periodicGreen_repr,Complex.norm_real,Real.norm_eq_abs,LinearIsometryEquiv.norm_map] at hh
  exact hh

def continuum : Op := (diagonal_exists (norm_nonneg _) free_bound).choose
theorem continuum_spec : Symbol continuum freeCoeff :=
  (diagonal_exists (norm_nonneg _) free_bound).choose_spec

def leading : Op := (diagonal_exists (by norm_num) bias_abs).choose
theorem leading_spec : Symbol leading bias :=
  (diagonal_exists (by norm_num) bias_abs).choose_spec

def normalized (N : ℕ) : Op := (diagonal_exists nyquistConstant_pos.le (scaled_bound N)).choose

theorem normalized_spec (N : ℕ) : Symbol (normalized N) (scaledGap N) :=
  (diagonal_exists nyquistConstant_pos.le (scaled_bound N)).choose_spec

def projected (N : ℕ) : Op := continuum + ((spacing N ^ 2:ℝ):ℂ) • normalized N

theorem projected_spec (N : ℕ) : Symbol (projected N) (latticeCoeff N) := by
  intro u k
  rw [projected,add_apply,map_add,lp.coeFn_add,Pi.add_apply,continuum_spec,
    (normalized_spec N).mul,← add_mul,← Complex.ofReal_add]
  have hh : freeCoeff k + spacing N ^ 2 * scaledGap N k = latticeCoeff N k := by
    have hh := spacing_pos N
    unfold scaledGap
    field_simp
    ring
  exact congrArg (fun x : ℝ => (x:ℂ) * F u k) hh

theorem normalized_eq (N : ℕ) :
    normalized N = ((spacing N ^ 2:ℝ):ℂ)⁻¹ • (projected N - continuum) := by
  rw [projected,add_sub_cancel_left,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (spacing_pos N).ne'))]

theorem norm_bound (N : ℕ) :
    ‖projected N - continuum‖ ≤ nyquistConstant * spacing N ^ 2 :=
  ((projected_spec N).sub continuum_spec).bound
    (mul_nonneg nyquistConstant_pos.le (sq_nonneg _)) (whole_bound N)

theorem norm_attained (j : ℕ) :
    ‖projected (2*j+1) - continuum‖ = nyquistConstant * spacing (2*j+1) ^ 2 := by
  refine le_antisymm (norm_bound _) ?_
  have h := ((projected_spec (2*j+1)).sub continuum_spec).below (axial (j+1))
  have hk : listed (2*j+1) (axial (j+1)) := edge_balanced j
  rw [latticeCoeff,ite_eq_left hk,freeCoeff,edge_symbol,abs_of_nonneg
    (mul_nonneg nyquistConstant_pos.le (sq_nonneg _))] at h
  exact h

theorem converges : Tendsto projected atTop (𝓝 continuum) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) norm_bound (spacing_sq_limit _)

theorem remainder (N : ℕ) : Symbol (normalized N - leading)
    (fun k => scaledGap N k - bias k) := (normalized_spec N).sub leading_spec

theorem weak_symbol (k : Wave) : Tendsto (fun N => scaledGap N k - bias k) atTop (𝓝 0) := by
  apply (normalizedGap_limit k).congr'
  filter_upwards [eventually_listed k] with N hN
  rw [scaledGap,latticeCoeff,ite_eq_left hN,normalizedGap]

theorem separation (j : ℕ) :
    nyquistConstant - 1/12 ≤ ‖normalized (2*j+1) - leading‖ := by
  have h := (remainder (2*j+1)).below (axial (j+1))
  rw [edge_gap,axial_bias (Nat.succ_pos _),abs_of_pos (sub_pos.mpr nyquist_separation.2)] at h
  exact h

theorem not_norm : ¬Tendsto normalized atTop (𝓝 leading) := by
  intro ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp ht _ (sub_pos.mpr nyquist_separation.2))
  have he := hN (2*N+1) (by omega)
  rw [dist_eq_norm] at he
  exact (separation N).not_gt he

end SeedCore.V5.B8Multiplier
