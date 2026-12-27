import SeedCore.V5.Optics.B5Observed
import SeedCore.V5.Optics.B5BendHierarchy

/-!
Comparison of actual outgoing directions. The curves need not have
the same time origin. A strict comparison survives on the entire
weak region, even where crude remainder intervals overlap.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Stationary
open SeedCore.V5.B5Ray SeedCore.V5.B5Bend
open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_SUNConfinementAndOpticalMetric SeedCore.L5_UnifiedEYMHPlebanski
open scoped ContDiff

variable {n dn : ℝ → ℝ} {b : ℝ}

def outputAngle (x : ℝ → Plane) : ℝ :=
  arccos (limUnder atTop (coord 0 (deriv x)))

theorem Measurement.angle {M C : ℝ} {x : ℝ → Plane} (h : Measurement n M b C x) :
    outputAngle x = (∫ s, curvature (coord 0 x) (coord 1 x) s) ∧
    |outputAngle x - (4*M/b + C * (M/b)^2)| ≤ 512 * π * (M/b)^3 := by
  obtain ⟨_,U,_,_,_,_,hu,_,_,_,_,he,_,_,_,hh⟩ := h
  unfold outputAngle
  rw [hu.limUnder_eq]
  exact ⟨he,hh⟩

theorem read_angle {M C : ℝ} {x : ℝ → Plane} (E : Outer n dn b)
    (hn : Tendsto n atTop (𝓝 1)) (h : Incoming n b x) (hm : Measurement n M b C x) :
    outputAngle x = E.angle := by
  let Q := (incident E ((incoming_iff E hn).mp h)).toRay E hn
  have he := Q.rotation_integral.2
  rw [Q.rate_curvature] at he
  exact hm.angle.1.trans he

theorem comparison {M : ℝ} (hM : 0 < M) (hb : 0 < b) (hw : 16*M ≤ b)
    {X Y : ℝ → Plane} (hx : Incoming (schwIndex M) b X)
    (hy : Incoming (PPN.index M) b Y) :
    outputAngle X < outputAngle Y ∧
    |(outputAngle Y - outputAngle X) / (M/b)^2 - π/4| ≤ 1024 * π * (M/b) := by
  have H := (schwarzschild_stationary hM.le hb hw).2 X hx
  have K := (ppn_stationary hM.le hb hw).2 Y hy
  constructor
  · have S := schw_model hM.le hb hw
    have P := ppn_model (by norm_num : (-1:ℝ) ≤ 1) hM.le hb (gr_weak_region hw)
    rw [read_angle S.outer S.normalized hx H,read_angle P.outer P.normalized hy K]
    apply Hierarchy.schw_lt_ppn hM
    change 2*M ≤ b/2
    linarith
  have hp := abs_le.mp K.angle.2
  have hs := abs_le.mp H.angle.2
  have he : 0 < (M / b)^2 := by positivity
  rw [abs_le, le_sub_iff_add_le, le_div_iff₀ he,sub_le_iff_le_add,div_le_iff₀ he]
  constructor <;> linarith only [hp.1,hp.2,hs.1,hs.2]

theorem normalized_limit {M B : ℕ → ℝ} {X Y : ℕ → ℝ → Plane}
    (hM : ∀ i, 0 < M i) (hB : ∀ i, 0 < B i)
    (hx : ∀ i, Incoming (schwIndex (M i)) (B i) (X i))
    (hy : ∀ i, Incoming (PPN.index (M i)) (B i) (Y i))
    (hlim : Tendsto (fun i => M i / B i) atTop (𝓝 0)) :
    Tendsto (fun i => (outputAngle (Y i) - outputAngle (X i)) / (M i / B i)^2)
      atTop (𝓝 (π/4)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc := hlim.const_mul (1024*π)
  rw [mul_zero] at hc
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))] with i hi
  have hw := (div_lt_iff₀ (hB i)).mp hi
  rw [Real.norm_eq_abs]
  exact (comparison (hM i) (hB i) (by linarith) (hx i) (hy i)).2

end SeedCore.V5.B5Stationary
