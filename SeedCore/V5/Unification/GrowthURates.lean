import SeedCore.V5.Unification.GrowthUCoercive
import SeedCore.V5.Unification.GrowthUCauchy

/-!
Quantitative growth after continuation. At any λ ≥ 0 the energy gives a
square bound on velocity. Taking its maximum on a compact window and
integrating once gives at most quadratic displacement. At λ > 0 the
displacement is globally Lipschitz, including the free connection.
-/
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
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

open Set

private theorem displacement {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f v : ℝ → X} {M T : ℝ}
    (hd : ∀ t ∈ Icc (-T) T, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc (-T) T, ‖v t‖ ≤ M) :
    ∀ t ∈ Icc (-T) T, ‖f t - f 0‖ ≤ M * |t| := by
  intro t ht
  have hh := symmetric_growth (A := 0) (B := M) (f := fun u => f u - f 0) (d := v)
    (fun u hu => (hd u hu).sub_const _) (fun u hu => by
      rw [zero_mul,zero_add]
      exact hv u hu) t ht
  simpa [gronwallBound] using hh

private theorem absorb_velocity {M C D T : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ D) (ht : 0 ≤ T)
    (hm : M ^ 2 ≤ C + D * (M*T)) : M ≤ C + D*T := by
  by_contra! h
  have h1 : 1 ≤ M := by linarith [mul_nonneg hd ht]
  have h2 : C < M - D*T := by linarith
  have h3 := mul_lt_mul_of_pos_left h2 (by linarith : 0 < M)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ C)
  linarith

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable (d : Model ι)
  (he : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    HasDerivAt (fun u => energy d (z u)) 0 t)
  (hn : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    ∀ i, HasDerivAt (fun u => number ((z u).1.2.2 i)) 0 t)

theorem position_deriv {z : ℝ → World n ι} (hz : Motion d z) (t : ℝ) :
    HasDerivAt (fun r => position (z r)) (velocity (z t)) t := by
  simpa only [one_smul] using position_rate (motion_rate hz t)

theorem position_of_momenta {z : ℝ → World n ι} (hz : Motion d z) {R : ℝ}
    (h : ∀ t, ‖(z t).2‖ ≤ R) :
    ∀ t u, ‖position (z t) - position (z u)‖ ≤ R * |t-u| := by
  intro t u
  have hh := displacement (T := |t-u|) (f := fun r => position (z (r+u)))
    (v := fun r => velocity (z (r+u))) (M := R)
    (fun r _ => position_deriv d (shift_motion d hz u) r)
    (fun r _ => (velocity_bound _).trans (h (r+u))) (t-u) (abs_le.mp le_rfl)
  simpa only [sub_add_cancel,zero_add] using hh

include he hn in
theorem lipschitz_position (hl : 0 < d.c.lam) {z : ℝ → World n ι}
    (hz : Motion d z) (hu : valid (z 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ t, FieldBounds d (z t) R) ∧
      ∀ t u, ‖position (z t) - position (z u)‖ ≤ R * |t-u| := by
  obtain ⟨R,hR,h⟩ := uniform_fields d he hn hl hz hu
  exact ⟨R,hR,h,position_of_momenta d hz fun t => (h t).momenta⟩

/-- Zero Yukawa coefficients give uniform momentum and flux bounds even
without quartic confinement, regardless of the initial Higgs amplitude. -/
theorem uncoupled_bound (hy : ∀ i, d.y i = 0) (N H : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s : World n ι, valid s → particles d s ≤ N → energy d s ≤ H →
      ‖s.2‖ ≤ R ∧ ‖flux s.1.2.1‖ ≤ R := by
  obtain ⟨B,_,h⟩ := matter_control (n := n) d (Real.sqrt (N / d.weight))
  refine ⟨Real.sqrt (4*(H+3*B)), Real.sqrt_nonneg _, ?_⟩
  intro s hu hn' he'
  let w : World n ι := (((s.1.1.1,0),s.1.2),s.2)
  have heq (i : ι) : matterTerm d w.1 i = matterTerm d s.1 i := by
    rw [term_eq,term_eq]
    change compactTerm d i (linksAt d s.1 i,0,s.1.2.2 i) =
      compactTerm d i (linksAt d s.1 i,s.1.1.2,s.1.2.2 i)
    simp only [compactTerm,sourceY,hy,zero_mul]
  have hm := h w hu (spinor_bound d s hn')
  simp only [heq,show ‖w.1.1.2‖ = 0 from norm_zero,mul_zero,zero_add] at hm
  rw [energy_sum] at he'
  have hp := positive_control d s hu
  have hq := quartic_nonneg d.c s.1.1.2
  have hx := (abs_le.mp hm).1
  constructor <;> apply Real.le_sqrt_of_sq_le <;>
    linarith only [hx,hp,hq,he',sq_nonneg ‖s.2‖,sq_nonneg ‖flux s.1.2.1‖]

include he hn in
theorem uncoupled_lipschitz (hy : ∀ i, d.y i = 0) {z : ℝ → World n ι}
    (hz : Motion d z) (hu : valid (z 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ t, ‖(z t).2‖ ≤ R ∧ ‖flux (z t).1.2.1‖ ≤ R) ∧
      ∀ t u, ‖position (z t) - position (z u)‖ ≤ R * |t-u| := by
  obtain ⟨R,hR,h⟩ := uncoupled_bound (n := n) d hy (particles d (z 0)) (energy d (z 0))
  have hb (t : ℝ) := h (z t) (motion_valid hz hu t)
    (motion_particles hn hz t 0).le (motion_energy he hz t 0).le
  exact ⟨R,hR,hb,position_of_momenta d hz fun t => (hb t).1⟩

include he hn in
private theorem displacement_control {z : ℝ → World n ι} (hz : Motion d z) (hu : valid (z 0)) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ ∀ t,
      ‖(z t).2‖ ^ 2 + 2 * ‖flux (z t).1.2.1‖ ^ 2 ≤
        C + D * ‖position (z t) - position (z 0)‖ := by
  obtain ⟨B,hB,h⟩ := square_growth (n := n) d (particles d (z 0)) (energy d (z 0))
  refine ⟨1 + (4*|energy d (z 0)| + B*(8*‖position (z 0)‖+12)), 8*B,
    le_add_of_nonneg_right (by positivity), by positivity, ?_⟩
  intro t
  have hh := h (z t) (motion_valid hz hu t) (motion_particles hn hz t 0).le
    (motion_energy he hz t 0).le
  have hx : ‖(z t).1.1.2‖ ≤ ‖position (z t) - position (z 0)‖ + ‖position (z 0)‖ :=
    (norm_fst_le (position (z t))).trans ((show ‖position (z t)‖ =
      ‖position (z t) - position (z 0) + position (z 0)‖ by rw [sub_add_cancel]).trans_le
      (norm_add_le _ _))
  linarith only [hh,quartic_nonneg d.c (z t).1.1.2,le_abs_self (energy d (z 0)),
    mul_le_mul_of_nonneg_left hx hB]

include he hn in
/-- Linear momentum and flux growth and quadratic displacement for all λ.
The constants can depend on the initial data and the fixed model. -/
theorem polynomial_growth {z : ℝ → World n ι} (hz : Motion d z) (hu : valid (z 0)) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ ∀ t,
      ‖(z t).2‖ ≤ C + D * |t| ∧ ‖flux (z t).1.2.1‖ ≤ C + D * |t| ∧
      ‖position (z t) - position (z 0)‖ ≤ (C + D * |t|) * |t| := by
  obtain ⟨C,D,hC,hD,h⟩ := displacement_control d he hn hz hu
  refine ⟨C,D,hC,hD,?_⟩
  intro t
  let T := |t|
  have hT : 0 ≤ T := abs_nonneg _
  have ht : t ∈ Icc (-T) T := abs_le.mp le_rfl
  have hz' : Continuous z := continuous_iff_continuousAt.mpr fun r => (hz r).continuousAt
  obtain ⟨s,hs,hmax⟩ := (isCompact_Icc (a := -T) (b := T)).exists_isMaxOn
    ⟨t,ht⟩ hz'.snd.norm.continuousOn
  let M := ‖(z s).2‖
  have hd := displacement (T := T) (M := M) (f := fun r => position (z r))
    (v := fun r => velocity (z r)) (fun r _ => position_deriv d hz r)
    (fun r hr => (velocity_bound _).trans (hmax hr))
  have hs' := (hd s hs).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (norm_nonneg _))
  have hm : M ≤ C + D*T := by
    refine absorb_velocity hC hD hT ?_
    unfold M at hs' ⊢
    linarith only [h s,mul_le_mul_of_nonneg_left hs' hD,sq_nonneg ‖flux (z s).1.2.1‖]
  have hx := (hd t ht).trans (mul_le_mul_of_nonneg_right hm hT)
  refine ⟨(hmax ht).trans hm,?_,hx⟩
  have heq : C + D * ((C + D * T)*T) ≤ (C + D*T)^2 := by
    have hc : 0 ≤ C := zero_le_one.trans hC
    nlinarith only [mul_le_mul_of_nonneg_right hC hc, mul_nonneg hc (mul_nonneg hD hT)]
  have hf : ‖flux (z t).1.2.1‖ ^ 2 ≤ C + D * ((C + D * T)*T) := by
    linarith only [h t,mul_le_mul_of_nonneg_left hx hD,sq_nonneg ‖(z t).2‖,
      sq_nonneg ‖flux (z t).1.2.1‖]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (zero_le_one.trans hC) (mul_nonneg hD hT))).mp
    (hf.trans heq)

end SeedCore.V5.GrowthU
