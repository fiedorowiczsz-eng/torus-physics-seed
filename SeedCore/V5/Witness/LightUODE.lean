import SeedCore.V5.Witness.LightUGrid

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LightU

/-!
Global existence for the reduced equations. The radial bound for the
velocity uses the actual sine and cosine on all of ℝ. It is independent
of a cut on either the potential or its curl.
-/

theorem field_smooth (q : ℝ) : ContDiff ℝ 1 (field q) := by
  have ha (x : Site) : ContDiff ℝ 1 (fun s : Reduced => s.2.1 x) :=
    contDiff_pi.mp (show ContDiff ℝ 1 (fun s : Reduced => s.2.1) from
      contDiff_fst.comp contDiff_snd) x
  unfold field source
  refine ContDiff.prodMk (contDiff_pi.mpr fun x => ?_)
    (ContDiff.prodMk (contDiff_snd.comp contDiff_snd).neg (contDiff_pi.mpr fun x => ?_))
  · exact (contDiff_const.mul (ha x)).sin.neg
  · exact (contDiff_const.mul ((ha x).sub (ha (after 0 x)))).sub
      (contDiff_const.mul (contDiff_const.mul (contDiff_const.mul (ha x)).cos))

theorem source_bound (q : ℝ) (a : Plane) (x : Site) : |source q a x| ≤ 2 * |q| := by
  unfold source
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_of_le_one_right (by positivity)
  by_cases h : x = 0
  · rw [occupied, ite_eq_left h, one_mul]
    exact Real.abs_cos_le_one _
  · simp [occupied, h]

theorem velocity_bound (q : ℝ) (s : Reduced) :
    ‖field q s‖ ≤ 4 * ‖s‖ + (1 + 2 * |q|) := by
  have hn : 0 ≤ 4 * ‖s‖ + (1 + 2 * |q|) := by positivity
  have ha (x : Site) : ‖s.2.1 x‖ ≤ ‖s‖ :=
    (norm_le_pi_norm s.2.1 x).trans ((norm_fst_le s.2).trans (norm_snd_le s))
  unfold field
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hn).mpr fun x => ?_) (max_le ?_
    ((pi_norm_le_iff_of_nonneg hn).mpr fun x => ?_))
  · rw [Real.norm_eq_abs, abs_neg]
    exact (Real.abs_sin_le_one _).trans (by linarith [norm_nonneg s, abs_nonneg q])
  · rw [norm_neg]
    exact ((norm_snd_le s.2).trans (norm_snd_le s)).trans
      (by linarith [norm_nonneg s, abs_nonneg q])
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_eq_abs (source q s.2.1 x)]
    have hb := (norm_sub_le _ _).trans (add_le_add (ha x) (ha (after 0 x)))
    linarith [source_bound q s.2.1 x]

/-- Initial data for this auxiliary ODE are arbitrary. The global statement
is applied below with zero phase and zero electric field. -/
theorem orbit_global (q : ℝ) (z : Reduced) :
    ∃! s : ℝ → Reduced, s 0 = z ∧ Orbit q s := by
  apply global_by_bound (field_smooth q)
  intro T _
  obtain ⟨R,hR⟩ := gronwall_window ‖z‖ 4 (1 + 2 * |q|) T
  refine ⟨R, fun s η h0 hη hs t ht => ?_⟩
  have hb (u : ℝ) (_hu : u ∈ Set.Icc (-T) T) :
      ‖η u • field q (s u)‖ ≤ 4 * ‖s u‖ + (1 + 2 * |q|) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hη u)).trans (velocity_bound q (s u))
  have hg := symmetric_growth hs hb t ht
  rw [h0] at hg
  exact hg.trans (hR t ht)

variable {s : ℝ → Reduced} {q : ℝ}

theorem Orbit.phase_rate (h : Orbit q s) (t : ℝ) (x : Site) :
    HasDerivAt (fun u => (s u).1 x) (-Real.sin (q * (s t).2.1 x)) t :=
  hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp (h t)).1 x

theorem Orbit.potential_rate (h : Orbit q s) (t : ℝ) (k : Fin 3) (x : Site) :
    HasDerivAt (fun u => potential (s u) k x) (-electric (s t) k x) t := by
  have hA := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (h t)).2).1
  by_cases hk : k = 2
  · simp only [potential, electric, sheet, ite_eq_left hk]
    exact hasDerivAt_pi.mp hA x
  · simp only [potential, electric, sheet, ite_eq_right hk, neg_zero]
    exact hasDerivAt_const _ _

theorem Orbit.electric_rate (h : Orbit q s) (t : ℝ) (k : Fin 3) (x : Site) :
    HasDerivAt (fun u => electric (s u) k x)
      (magnetic (potential (s t)) k x - sheet (source q (s t).2.1) k x) t := by
  have hE := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (h t)).2).2
  unfold potential electric
  rw [sheet_magnetic]
  by_cases hk : k = 2
  · simp only [sheet, ite_eq_left hk]
    exact hasDerivAt_pi.mp hE x
  · simp only [sheet, ite_eq_right hk, sub_zero]
    exact hasDerivAt_const _ _

end SeedCore.V5.LightU
