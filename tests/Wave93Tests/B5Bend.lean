import SeedCore.V5.Optics.B5BendHierarchy
import SeedCore.V5.Optics.B5BendExterior
import SeedCore.V5.Optics.B5BendCritical
import SeedCore.V5.Optics.B5BendStraight
import SeedCore.V5.Optics.B5BendIncoming

/-!
# Independent checks on the optical scattering formulas
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend.Tests

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_UnifiedEYMHPlebanski

/-- Homogeneous medium and a ray given independently of the quadrature. -/
def flat : Outer (fun _ => 1) (fun _ => 0) 2 where
  cut := 1
  lo := 1
  hi := 1
  hb := by norm_num
  hcut := by norm_num
  hlo := by norm_num
  deriv := fun r _ => hasDerivAt_const r 1
  cont := continuousOn_const
  indexBounds := fun _ _ => ⟨le_rfl, le_rfl⟩
  slopeBounds := by simp [slope]
  edge := by norm_num [opticalRadius]

def line : Ray flat where
  x := id
  y := fun _ => 2
  vx := fun _ => 1
  vy := fun _ => 0
  law := by
    intro s
    dsimp only [id_eq]
    refine ⟨by positivity, one_ne_zero, hasDerivAt_id s, hasDerivAt_const s 2, ?_, ?_⟩
    · simpa using hasDerivAt_const s (1 : ℝ)
    · simpa using hasDerivAt_const s (0 : ℝ)
  exterior0 := by
    apply Real.le_sqrt_of_sq_le
    norm_num [flat]
  speed0 := by norm_num
  impact := by norm_num [opticalAngularMomentum]

theorem flat_integral :
    flat.radius 0 = 2 ∧ (∫ s, line.rate s) = 0 ∧
    IntegrableOn (polarDensity (fun _ => 1) 2) (Ioi 2) ∧
    (∫ r in Ioi (2 : ℝ), polarDensity (fun _ => 1) 2 r) = π / 2 := by
  have ht := flat.turn_eq
  change flat.radius 0 * 1 = 2 at ht
  rw [mul_one] at ht
  have hz : (∫ s, line.rate s) = 0 := by
    have he : line.rate = fun _ => 0 := by
      funext s
      rw [line.rate_eq]
      simp
    rw [he, integral_zero]
  have h := line.scattering_formula
  rw [ht, hz] at h
  exact ⟨ht, hz, h.2.1, by linarith [h.2.2]⟩

/-- A nonzero mass still gives zero bending at the cancellation value γ=-1. -/
theorem nordstrom :
    let E := (ppn_model (le_refl (-1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 16) (by norm_num [paramScale])).outer
    E.radius 0 = 16 ∧ (∫ s, E.canonical.rate s) = 0 := by
  intro E
  have ht : opticalRadius (fun r => opticalIndex (-1) (-1 / r)) 16 = 16 := by
    norm_num [opticalRadius, opticalIndex]
  have he : E.canonical.rate = fun _ => 0 := by
    funext s
    rw [E.canonical.rate_eq]
    norm_num [opticalIndexRadialDeriv]
  refine ⟨(E.turn_unique (by change (16 : ℝ) / 2 ≤ 16; norm_num) ht).symm, ?_⟩
  rw [he, integral_zero]

/-- At impact 6 the two exact indices give different existence predictions. -/
theorem different_thresholds :
    Nonempty (Escape (schwIndex 1) (schwIndexRadialDeriv 1) (1 / 2) 6) ∧
      ¬ Nonempty (Escape (PPN.index 1) (PPN.gradient 1) (2 * 1) 6) := by
  rw [Schwarzschild.scattering_iff zero_lt_one (by norm_num : (0 : ℝ) < 6),
    PPN.scattering_iff zero_lt_one (by norm_num : (0 : ℝ) < 6)]
  have hs : (2 : ℝ) < √5 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  unfold PPN.threshold
  constructor <;> linarith

theorem critical_schwarzschild :
    ¬ Nonempty (Escape (schwIndex 1) (schwIndexRadialDeriv 1) (1 / 2) (3 * √3)) := by
  rw [Schwarzschild.scattering_iff zero_lt_one (by positivity : 0 < 3 * √3),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Strict failure of the full straight-line quadrature at the endpoint of
the controlled interval, for an explicitly constructed physical ray. -/
theorem bent_exceeds_full :
    let E := (ppn_model (by norm_num : (-1 : ℝ) ≤ 1) zero_le_one
      (by norm_num : (0 : ℝ) < 16) (gr_weak_region (by norm_num))).outer
    (∫ x, deflectionFullIntegrand 1 1 16 x) < ∫ s, E.canonical.rate s := by
  intro E
  exact ppn_one_strict zero_lt_one (by norm_num) (by norm_num) E.canonical

/-- A finite impact for which the explicit cubic error separates the two
physical predictions despite identical first Born integrals. -/
theorem different_angles :
    let A := (ppn_model (by norm_num : (-1 : ℝ) ≤ 1) zero_le_one
      (by norm_num : (0 : ℝ) < 8192) (gr_weak_region (by norm_num))).outer
    let B := (schw_model zero_le_one (by norm_num : (0 : ℝ) < 8192) (by norm_num)).outer
    (∫ s, B.canonical.rate s) < ∫ s, A.canonical.rate s := by
  intro A B
  have ha := abs_le.mp (ppn_one_exact zero_le_one (by norm_num : (0 : ℝ) < 8192)
    (by norm_num) A.canonical)
  have hb := abs_le.mp (schw_exact zero_le_one (by norm_num : (0 : ℝ) < 8192)
    (by norm_num) B.canonical)
  linarith only [ha.1, hb.2, Real.pi_pos]

theorem off_centre_initial_point :
    ∃! P : Ray flat, P.x 0 = 3 ∧ P.y 0 = 2 ∧ P.vx 0 = 1 ∧ P.vy 0 = 0 := by
  apply flat.exterior_ivp
  · apply Real.le_sqrt_of_sq_le
    norm_num [flat]
  · norm_num
  · norm_num

theorem flat_turn_limit :
    Tendsto (fun r : ℝ => √(r - 2) * polarDensity (fun _ => 1) 2 r)
      (𝓝[>] 2) (𝓝 (1 / 2)) := by
  have h := flat.singular_coefficient.2
  rw [flat_integral.1] at h
  have h₄ : √4 = (2 : ℝ) := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  norm_num [slope, h₄] at h
  exact h

theorem weak_at_four :
    let E := Weak.branch (by norm_num : (0 : ℝ) ≤ (1 + 1) * 1)
      (by norm_num : (1 + 1) * (1 : ℝ) < 4)
    E.radius 0 = 2 ∧
    (∫ s, E.canonical.rate s) = 8 * π / (3 * √3) - π := by
  intro E
  constructor
  · rw [Weak.turn_eq]
    norm_num
  · have h := Weak.closed_form E (by norm_num) (by norm_num) E.canonical
    have hc : Weak.factor ((1 + 1) * 1 / 4) = √3 := by
      unfold Weak.factor
      norm_num
    dsimp only at h
    rw [hc, Real.arctan_sqrt_three] at h
    exact h.trans (by ring)

theorem cancellation_boundary :
    ¬ Nonempty (Escape (PPN.Family.index (-1) 1) (PPN.Family.gradient (-1) 1) (2 * 1) 2) ∧
    Nonempty (Escape (PPN.Family.index (-1) 1) (PPN.Family.gradient (-1) 1) (2 * 1) 3) := by
  rw [PPN.Family.scattering_iff (le_refl (-1 : ℝ)) zero_lt_one (by norm_num : (0 : ℝ) < 2),
    PPN.Family.scattering_iff (le_refl (-1 : ℝ)) zero_lt_one (by norm_num : (0 : ℝ) < 3)]
  norm_num [PPN.Family.threshold, PPN.Family.photon]

/-- At impact seven both nonlinear models scatter, although neither is in
the interval used for the uniform numerical remainder. -/
theorem order_at_seven :
    ∃ (A : Outer (PPN.index 1) (PPN.gradient 1) 7)
      (S : Outer (schwIndex 1) (schwIndexRadialDeriv 1) 7),
    (∫ s, S.canonical.rate s) < ∫ s, A.canonical.rate s := by
  have h : PPN.threshold 1 < 7 ^ 2 := by
    unfold PPN.threshold
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  obtain ⟨A, hA⟩ := PPN.supercritical zero_lt_one (by norm_num) h
  obtain ⟨S, _⟩ := Schwarzschild.supercritical zero_lt_one (by norm_num : (0 : ℝ) < 7)
    (by norm_num)
  have hc : 2 * 1 ≤ A.cut := by
    rw [← PPN.photon_eq] at hA
    exact (PPN.Family.photon_bounds (by norm_num : (-1 : ℝ) ≤ 1) zero_lt_one).1.trans hA.le
  refine ⟨A, S, ?_⟩
  rw [S.canonical.rotation_integral.2, A.canonical.rotation_integral.2]
  exact Hierarchy.schw_lt_ppn zero_lt_one A S hc

end SeedCore.V5.B5Bend.Tests

namespace SeedCore.V5.B5Bend.Tests

open Set Real Filter MeasureTheory Topology

/-- A shell for which the optical radius decreases outside a simple turn. -/
def shell (r : ℝ) : ℝ := 1 + 32 * (r - 1) ^ 2 / (1 + (r - 1) ^ 2) ^ 2
def shellGradient (r : ℝ) : ℝ := 64 * (r - 1) * (1 - (r - 1) ^ 2) / (1 + (r - 1) ^ 2) ^ 3

theorem shell_lower (r : ℝ) : 1 ≤ shell r := by
  unfold shell
  exact le_add_of_nonneg_right (by positivity)

theorem shell_deriv (r : ℝ) : HasDerivAt shell (shellGradient r) r := by
  have hd := ((hasDerivAt_id r).sub_const (1 : ℝ)).pow 2
  have hn : (1 + (r - 1) ^ 2) ^ 2 ≠ 0 := by positivity
  refine ((((hd.const_mul 32).div ((hd.const_add 1).pow 2) hn)).const_add 1).congr_deriv ?_
  unfold shellGradient
  norm_num
  field_simp
  ring

theorem shell_normalized : Tendsto shell atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => r - 1) atTop atTop :=
    by simpa only [sub_eq_add_neg] using!
      tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hh : Tendsto (fun r : ℝ => 1 + (r - 1) ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)
  have hi : Tendsto (fun r : ℝ => (1 + (r - 1) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hh
  have h := ((hi.sub (hi.pow 2)).const_mul 32).const_add 1
  norm_num at h
  refine h.congr fun r => ?_
  unfold shell
  field_simp
  ring

theorem shell_medium : Medium shell shellGradient 0 where
  hw := le_rfl
  positive := fun r _ => zero_lt_one.trans_le (shell_lower r)
  smooth := fun r _ => shell_deriv r
  second := by
    intro r _
    unfold shellGradient
    fun_prop (disch := positivity)
  normalized := shell_normalized

def shell_turn : SimpleTurn shell shellGradient 1 where
  a := 1
  ha := zero_lt_one
  hb := zero_lt_one
  smooth := fun r _ => shell_deriv r
  cont := fun r hr => (shell_medium.second r (zero_lt_one.trans_le hr)).continuousAt.continuousWithinAt
  contact := by norm_num [shell, opticalRadius]
  simple := by norm_num [slope, shell, shellGradient]
  beyond := fun r hr => hr.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hr).le (shell_lower r))
  normalized := shell_normalized

theorem shell_scatters_without_monotonicity :
    slope shell shellGradient 3 = -387 / 125 ∧
    ¬ Nonempty (Outer shell shellGradient 1) ∧
    Nonempty (Escape shell shellGradient 0 1) ∧
    IntegrableOn (polarDensity shell 1) (Ioi 1) := by
  have he : slope shell shellGradient 3 = -387 / 125 := by
    norm_num [slope, shell, shellGradient]
  refine ⟨he, ?_, ⟨shell_turn.solution zero_lt_one⟩, shell_turn.radial_integrable⟩
  rintro ⟨E⟩
  have hc : E.cut < 1 := (le_mul_of_one_le_right E.hcut.le (shell_lower E.cut)).trans_lt E.edge
  have hs := E.slope_pos (show E.cut ≤ 3 by linarith)
  rw [he] at hs
  norm_num at hs

theorem shell_angle (P : Escape shell shellGradient 0 1) :
    let δ := 2 * (∫ r in Ioi (1 : ℝ), polarDensity shell 1 r) - π
    Tendsto (fun R : ℝ => ∫ s in (-R)..(2 * R), P.rate s) atTop (𝓝 δ) ∧
    ∃ A B : ℝ, P.follows A B atBot ∧
      P.follows (A * cos δ + B * sin δ) (B * cos δ - A * sin δ) atTop := by
  intro δ
  exact ⟨P.scattering_limit shell_turn tendsto_neg_atTop_atBot
    (tendsto_id.const_mul_atTop two_pos), P.asymptotes shell_turn⟩

end SeedCore.V5.B5Bend.Tests

namespace SeedCore.V5.B5Bend.Tests

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_BargmannCounterexampleAndOpticsLink
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_UnifiedEYMHPlebanski

/-- Launch an actual ray at r=3, where the longitudinal momentum runs
backwards. Both ends still escape and the radius has one simple minimum. -/
theorem shell_launch :
    ∃ P : FermatArc shell shellGradient 1, P.r 0 = 3 ∧ deriv P.q 0 = -387 / 125 ∧
      Tendsto P.r atBot atTop ∧ Tendsto P.r atTop atTop ∧
      ∃ t, P.r t = 1 ∧ deriv P.r t = 0 ∧ deriv (deriv P.r) t = 1 ∧
        ∀ s, s ≠ t → P.r t < P.r s := by
  let y : ℝ := 25 / 153
  let x : ℝ := √(9 - y ^ 2)
  have he : √(x ^ 2 + y ^ 2) = 3 := by
    rw [show x ^ 2 = 9 - y ^ 2 from Real.sq_sqrt (by unfold y; norm_num), sub_add_cancel]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hr : shell_turn.a ≤ √(x ^ 2 + y ^ 2) := by rw [he]; norm_num [shell_turn]
  have hm : shell (√(x ^ 2 + y ^ 2)) * (x * 0 - y * 1) = -1 := by
    rw [he]
    norm_num [shell, y]
  obtain ⟨P, ⟨hx, hy, _, _⟩, _⟩ := shell_turn.exterior_ivp (u := 1) (v := 0) hr (by norm_num) hm
  have hp : P.r 0 = 3 := by rw [FermatArc.r, hx, hy, he]
  have h₀ : shell_turn.a ≤ P.r 0 := by rw [hp]; norm_num [shell_turn]
  have ht := P.escapes shell_turn h₀
  obtain ⟨t, h₁, h₂, h₃, _, h₄, _, _⟩ := P.turn shell_turn h₀
  refine ⟨P, hp, ?_, ht.1, ht.2, t, h₁, h₂, ?_, h₄⟩
  · rw [(P.q_deriv 0).deriv, hp, shell_scatters_without_monotonicity.1, div_one]
  · rw [h₃]
    norm_num [slope, shell_turn, shell, shellGradient]

theorem strong_schwarzschild :
    ∃ P : Escape (schwIndex 1) (schwIndexRadialDeriv 1) (1 / 2) 6,
      (∫ x, deflectionIntegrand 1 1 6 x) < (∫ x, straightDensity (schwIndexRadialDeriv 1) 6 x) ∧
      (∫ x, straightDensity (schwIndexRadialDeriv 1) 6 x) < ∫ s, P.rate s := by
  obtain ⟨P⟩ := different_thresholds.1
  exact ⟨P, (Schwarzschild.global_comparison zero_lt_one (by norm_num) P).2.2⟩

theorem strong_ppn_three :
    ∃ P : Escape (PPN.Family.index 3 1) (PPN.Family.gradient 3 1) (2 * 1) 9,
      (∫ x, deflectionIntegrand 3 1 9 x) < (∫ x, deflectionFullIntegrand 3 1 9 x) ∧
      (∫ x, deflectionFullIntegrand 3 1 9 x) < ∫ s, P.rate s := by
  have ht : PPN.Family.threshold 3 1 < 9 ^ 2 := by
    norm_num [PPN.Family.threshold, PPN.Family.photon]
    nlinarith [Real.sqrt_nonneg 48, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 48)]
  obtain ⟨P⟩ := (PPN.Family.scattering_iff (by norm_num : (-1 : ℝ) ≤ 3) zero_lt_one
    (by norm_num : (0 : ℝ) < 9)).mpr ht
  exact ⟨P, (PPN.Family.global_comparison (by norm_num) le_rfl zero_lt_one (by norm_num) P).2.2⟩

/-- At γ=4 the second coefficient of the straight quadrature is negative.
The true deflection instead lies above the first Born value. -/
theorem ppn_four_reversal :
    let E := (ppn_model (by norm_num : (-1 : ℝ) ≤ 4) zero_le_one
      (by norm_num : (0 : ℝ) < 4096) (by norm_num [paramScale])).outer
    (∫ x, deflectionFullIntegrand 4 1 4096 x) < (∫ x, deflectionIntegrand 4 1 4096 x) ∧
    (∫ x, deflectionIntegrand 4 1 4096 x) < ∫ s, E.canonical.rate s := by
  intro E
  have ha := (abs_le.mp (ppn_straight (by norm_num : (-1 : ℝ) ≤ 4) zero_le_one
    (by norm_num : (0 : ℝ) < 4096) (by norm_num [paramScale]))).2
  have hb := (abs_le.mp (ppn_exact (by norm_num : (-1 : ℝ) ≤ 4) zero_le_one
    (by norm_num : (0 : ℝ) < 4096) (by norm_num [paramScale]) E.canonical)).1
  rw [deflection_integral_univ 4 1 (by norm_num : (0 : ℝ) < 4096)]
  norm_num [paramScale] at ha hb ⊢
  constructor <;> linarith only [ha, hb, Real.pi_pos]

/-- Every prescribed number of full turns occurs as a lower bound along
a scattering solution. In particular the integral is not in general the
principal separation of the asymptotic directions. -/
theorem many_turns (k : ℕ) :
    ∃ b, 27 < b ^ 2 ∧ b < 6 ∧
      ∃ P : Escape (schwIndex 1) (schwIndexRadialDeriv 1) (1 / 2) b,
        Integrable P.rate ∧ 2 * π * k < ∫ s, P.rate s := by
  have hh : √(27 * (1 : ℝ) ^ 2) < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have he := Schwarzschild.critical_born_failure zero_lt_one (72 * π * k)
  have h₁ : ∀ᶠ b in 𝓝[>] √(27 * (1 : ℝ) ^ 2), √(27 * (1 : ℝ) ^ 2) < b := self_mem_nhdsWithin
  have h₂ : ∀ᶠ b in 𝓝[>] √(27 * (1 : ℝ) ^ 2), b < 6 :=
    (eventually_lt_nhds hh).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hb₆, ⟨P⟩, h⟩ := (h₁.and (h₂.and he)).exists
  have hp : 0 < b := (Real.sqrt_nonneg _).trans_lt hb
  have ht := (Real.sqrt_lt' hp).mp hb
  norm_num at ht
  obtain ⟨hi, hI⟩ := h P
  rw [deflection_integral_univ 1 1 hp] at hI
  have hb' : (1 / 6 : ℝ) ^ 2 ≤ (1 / b) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (one_div_le_one_div_of_le hp hb₆.le) 2
  refine ⟨b, ht, hb₆, P, hi, ?_⟩
  linarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ 72 * π * k by positivity),
    show 0 < 2 * (1 + 1) * 1 / b by positivity]

end SeedCore.V5.B5Bend.Tests

namespace SeedCore.V5.B5Bend.Tests

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_UnifiedEYMHPlebanski

/-- Only boundary data and the two component equations are supplied. -/
def incident_line : Incidence (fun _ => 1) (fun _ => 0) 2 where
  x := id
  y := fun _ => 2
  vx := fun _ => 1
  vy := fun _ => 0
  law := line.law
  left := tendsto_id
  height := tendsto_const_nhds
  forward := tendsto_const_nhds
  transverse := tendsto_const_nhds

theorem homogeneous_boundary (P : Incidence (fun _ => 1) (fun _ => 0) 2)
    (ht : deriv P.r 0 = 0) :
    P.x = id ∧ P.y = (fun _ => 2) ∧
    ∀ s, opticalAngularMomentum (fun _ => 1) P.x P.y P.vx P.vy s = -2 := by
  have hh : deriv incident_line.r 0 = 0 := by
    change deriv line.r 0 = 0
    rw [line.radial_derivative]
    norm_num [Ray.q, Ray.proj, line]
  have he := (flat.incident_ivp tendsto_const_nhds).unique ht hh
  exact ⟨congrArg Incidence.x he, congrArg Incidence.y he, P.impact tendsto_const_nhds⟩

theorem normalized_schwarzschild :
    ∃ P : Incidence (schwIndex 1) (schwIndexRadialDeriv 1) 16, deriv P.r 0 = 0 ∧
      (∀ s, opticalAngularMomentum (schwIndex 1) P.x P.y P.vx P.vy s = -16) ∧
      Integrable (curvature P.x P.y) ∧
      |(∫ s, curvature P.x P.y s) - (1 / 4 + 15 * π / 1024)| ≤ π / 8 := by
  obtain ⟨⟨P, ht, _⟩, h⟩ := schwarzschild_from_infinity zero_le_one
    (by norm_num : (0 : ℝ) < 16) (by norm_num)
  obtain ⟨hm, _, _, _, _, _, _, _, _, _, hi, _, he, _, _, _, hq, _⟩ := h P
  refine ⟨P, ht, hm, hi, ?_⟩
  rw [← he]
  convert hq using 2 <;> ring

end SeedCore.V5.B5Bend.Tests
