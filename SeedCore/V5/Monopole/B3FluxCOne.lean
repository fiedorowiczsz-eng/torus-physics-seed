import SeedCore.V5.Monopole.B3FluxApprox
import SeedCore.V5.Monopole.B3FluxVolume

/-!
# Wzór objętościowy dla klasy C¹

Wygładzamy przez splot na ustalonej kuli. Pochodne rzędu drugiego skróciły
się już przed przejściem do granicy. Po obu stronach wystarcza zbieżność
pola i jego pierwszych pochodnych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real

namespace Approx

private theorem det3_tendsto {α : Type*} {l : Filter α} {u v w : α → Space} {a b c : Space}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hw : Tendsto w l (𝓝 c)) :
    Tendsto (fun t => det3 (u t) (v t) (w t)) l (𝓝 (det3 a b c)) := by
  have coord {g : α → Space} {z : Space} (h : Tendsto g l (𝓝 z)) (i : Fin 3) :
      Tendsto (fun t => g t i) l (𝓝 (z i)) :=
    ((show Continuous (fun y : Space => y i) by fun_prop).tendsto z).comp h
  have term (i j k : Fin 3) :=
    (coord hu i).mul (((coord hv j).mul (coord hw k)).sub ((coord hv k).mul (coord hw j)))
  simp only [det3_coords]
  exact ((term 0 1 2).add (term 1 2 0)).add (term 2 0 1)

variable {f : Space → Space}

private theorem volume_tendsto (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (R : ℝ) :
    Tendsto (fun k => ∫ x in Metric.ball (0 : Space) R, 3 * jacobian3 (smooth k f) x)
      atTop (𝓝 (∫ x in Metric.ball (0 : Space) R, 3 * jacobian3 f x)) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply integral_tendsto (isCompact_closedBall (0 : Space) R)
    ((ae_restrict_mem measurableSet_ball).mono fun _ hx => Metric.ball_subset_closedBall hx)
  · intro k
    exact continuous_const.mul (jacobian3_continuous
      ((smooth_contDiff hf.continuous k).of_le (by norm_num)))
  · exact continuous_const.mul (jacobian3_continuous hf)
  · intro x
    exact (det3_tendsto (smooth_axis_tendsto hf hc 0 tendsto_fst tendsto_snd)
      (smooth_axis_tendsto hf hc 1 tendsto_fst tendsto_snd)
      (smooth_axis_tendsto hf hc 2 tendsto_fst tendsto_snd)).const_mul 3

private theorem sphere_tendsto (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (R : ℝ) :
    Tendsto (fun k => sphereCurrent (degreeCurrent (smooth k f)) R)
      atTop (𝓝 (sphereCurrent (degreeCurrent f) R)) := by
  unfold sphereCurrent
  apply Tendsto.const_mul
  apply integral_tendsto isCompact_univ (Eventually.of_forall fun _ => Set.mem_univ _)
  · intro k
    have hh := degreeCurrent_continuous
      (show ContDiff ℝ 1 (smooth k f) from (smooth_contDiff hf.continuous k).of_le (by norm_num))
    fun_prop
  · have hh := degreeCurrent_continuous hf
    fun_prop
  · intro n
    have hu : Tendsto (fun t : ℕ × UnitSphere => (t.2 : Space))
        (atTop ×ˢ 𝓝 n) (𝓝 (n : Space)) :=
      (continuous_subtypeVal.tendsto n).comp tendsto_snd
    have hr := hu.const_smul R
    apply tendsto_finsetSum
    intro i _
    have hi : Continuous (fun u : Space => u i) := by fun_prop
    exact ((hi.tendsto _).comp hu).mul (det3_tendsto
      (smooth_tendsto hf.continuous tendsto_fst hr)
      (smooth_axis_tendsto hf hc (cyclicNext i) tendsto_fst hr)
      (smooth_axis_tendsto hf hc (cyclicPrev i) tendsto_fst hr))

theorem gauss_compact (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, 3 * jacobian3 f x) = sphereCurrent (degreeCurrent f) R :=
  tendsto_nhds_unique ((volume_tendsto hf hc R).congr
    (fun k => degree_gauss_C2 (smooth_contDiff hf.continuous k) hR)) (sphere_tendsto hf hc R)

end Approx

/-- Wzór Gaussa dla prądu stopnia. Mimo że sam prąd musi być tylko ciągły,
wystarcza ciągłość pierwszych pochodnych pola. -/
theorem degree_gauss {f : Space → Space} (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, 3 * jacobian3 f x) = sphereCurrent (degreeCurrent f) R := by
  let b : ContDiffBump (0 : Space) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let g : Space → Space := fun x => b x • f x
  have hg : ContDiff ℝ 1 g := b.contDiff.smul hf
  have hc : HasCompactSupport g := b.hasCompactSupport.smul_right (f' := f)
  have he (x : Space) (hx : ‖x‖ ≤ R) : g =ᶠ[𝓝 x] f := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x‖ < R + 1 by linarith))] with y hy
    have hu : b y = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy.le)
    simp only [g, hu, one_smul]
  have hi : (∫ x in Metric.ball (0 : Space) R, 3 * jacobian3 f x) =
      ∫ x in Metric.ball (0 : Space) R, 3 * jacobian3 g x := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have h := he x (by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le)
    simp only [jacobian3, axisDeriv, h.fderiv_eq]
  rw [hi, Approx.gauss_compact hg hc hR]
  apply sphereCurrent_congr hR
  intro i x hx
  have h := he x hx.le
  simp only [degreeCurrent, axisDeriv, h.fderiv_eq, h.self_of_nhds]

end SeedCore.V5.B3Flux
