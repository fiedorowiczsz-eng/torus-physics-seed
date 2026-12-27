import SeedCore.V5.Fock.B6FockModes

/-!
# B6.3. Testy konkretnych normalizacji i wyłączenia bieguna
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock.Tests

open Set Metric MeasureTheory Real
open SeedCore.L5_FockSphereAndMadelungBounds

def axis : P := vector (2, 0, 0)

/-- Dwa różne promienie przy p₀ = 2. Kontrola bez odwołania do przekształcenia jądra. -/
theorem asymmetric_points :
    D 2 0 = 4 ∧ D 2 axis = 8 ∧ J 2 0 = 1 ∧ J 2 axis = 1/8 ∧
    coulomb 0 axis = 1/4 ∧ chord (chart two_pos 0) (chart two_pos axis) = 1/2 := by
  have hp : ‖(0 : P) - axis‖ ^ 2 = 4 := by
    rw [← momentum_sq]
    norm_num [axis, momentumSq, triple, vector]
  have hc : ‖forward 2 0 - forward 2 axis‖ ^ 2 = 2 := by
    rw [← chord_sq, chordSq4, Fin.sum_univ_four]
    norm_num [axis, forward, fockForward, fockDenom, momentumSq, triple, vector]
  rw [coulomb, chord, chart_val, chart_val, hp, hc]
  norm_num [D, J, scale, axis, fockDenom, momentumSq, triple, vector]

/-- Żaden z kwadratów pojedynczego mianownika nie zastępuje iloczynu. -/
theorem wrong_denominator :
    coulomb 0 axis ≠ 4 * (2 : ℝ) ^ 2 * chord (chart two_pos 0) (chart two_pos axis) / D 2 0 ^ 2 ∧
    coulomb 0 axis ≠ 4 * (2 : ℝ) ^ 2 * chord (chart two_pos 0) (chart two_pos axis) / D 2 axis ^ 2 := by
  obtain ⟨hp, hq, _, _, hC, hK⟩ := asymmetric_points
  norm_num [hp, hq, hC, hK]

theorem jacobian_axis :
    (fderiv ℝ (forward 2) axis).toLinearMap.normDet = 1/8 := by
  rw [forward_jacobian two_pos]
  exact asymmetric_points.2.2.2.1

theorem jacobian_total :
    Integrable (J 2) volume ∧ (∫ p, J 2 p) = 2 * π ^ 2 := by
  have hi := (integrable_chart_iff two_pos (fun _ => (1 : ℝ))).mp (integrable_const _)
  have he := integral_chart two_pos (fun _ => (1 : ℝ))
  exact ⟨by simpa only [smul_eq_mul, mul_one] using hi,
    by simpa only [integral_const, surface_area, smul_eq_mul, mul_one] using he.symm⟩

theorem moved_exception :
    FockAE 1 (act minusId spike) ∧ ¬ FockOff 1 (act minusId spike) pole := by
  obtain ⟨h, hn⟩ := punctured_equation_counterexample 1
  exact ⟨(so4_ae minusId 1 spike).mpr h.ae, hn⟩

def wave (p : P) : ℂ := (((2 : ℝ) ^ 2 + ‖p‖ ^ 2) ^ 2)⁻¹ • Complex.I

/-- Niezerowe rozwiązanie zespolone. Sprawdzamy także wartość całki w p = 0. -/
theorem complex_coulomb :
    Integrable wave volume ∧ CoulombEquation 2 (2 / π ^ 2) wave ∧
    Integrable (momentumRow wave 0) volume ∧ momentumIntegral wave 0 = (π ^ 2 / 8) • Complex.I := by
  have h : CoulombEquation 2 (2 / π ^ 2) wave ∧ Integrable wave volume :=
    radial_solution two_pos Complex.I
  have h0 := h.1 0
  refine ⟨h.2, h.1, h0.1, ?_⟩
  apply smul_right_injective ℂ (show (2 : ℝ) / π ^ 2 ≠ 0 by positivity)
  dsimp only
  rw [← h0.2, wave, D_eq, smul_smul, smul_smul]
  congr 1
  rw [norm_zero, div_mul_div_comm, mul_comm (2 : ℝ) (π ^ 2),
    mul_div_mul_left _ _ (show π ^ 2 ≠ 0 by positivity)]
  norm_num

/-- Przedłużenie wartości spoza bieguna jest identycznie zerowe. -/
theorem spike_removed (k : ℝ) : representative k spike = (fun _ => 0) := by
  have h := (punctured_equation_counterexample k).1
  refine Measure.eq_of_ae_eq (μ := surface) ?_ h.ae.rep_continuous continuous_const
  filter_upwards [ae_ne pole] with v hv
  rw [← h.rep_eq (show v ∈ ({pole}ᶜ : Set S) from hv)]
  simp [spike, hv]

/-- Przy niezerowej fali dopełnienie zerem i obrót zachowują
równanie prawie wszędzie, lecz naruszają je w p = 0. -/
theorem wrong_zero_extension :
    let ψ := lowerWave one_pos (fun _ => (1 : ℝ))
    CoulombEquation 1 (1 / π ^ 2) (inMomentum one_pos minusId ψ 1) ∧
    CoulombAE 1 (1 / π ^ 2) (inMomentum one_pos minusId ψ 0) ∧
    ¬ CoulombAt 1 (1 / π ^ 2) (inMomentum one_pos minusId ψ 0) 0 := by
  intro ψ
  have hk : 1 / π ^ 2 / (2 * 1) = (2 * π ^ 2)⁻¹ := by field_simp
  have hψ : CoulombEquation 1 (1 / π ^ 2) ψ := by
    unfold ψ
    rw [lower_iff_fock_off one_pos, hk]
    exact (constant_solution (1 : ℝ)).off pole
  have he : inMomentum one_pos minusId ψ 1 = ψ :=
    congrArg (fun Φ : S → ℝ => lowerWave one_pos (act minusId Φ))
      (lift_lower one_pos (fun _ => (1 : ℝ)))
  refine ⟨?_, (so4_coulomb_ae one_pos minusId _ ψ 0).mpr (ae_of_all _ hψ), ?_⟩
  · rw [he]
    exact hψ
  intro hc
  have hae : inMomentum one_pos minusId ψ 0 =ᵐ[volume] ψ :=
    (lower_congr one_pos (act_congr minusId (liftWave_ae 1 ψ 0 1))).trans
      (Filter.EventuallyEq.of_eq he)
  have heq : momentumIntegral (inMomentum one_pos minusId ψ 0) 0 = momentumIntegral ψ 0 := by
    apply integral_congr_ae
    filter_upwards [hae] with q hq
    exact congrArg (fun z : ℝ => coulomb 0 q • z) hq
  have hn : (turn (rotation minusId)).symm north = pole := by
    apply (turn (rotation minusId)).injective
    rw [Homeomorph.apply_symm_apply]
    exact (Subtype.ext (minusId_action pole) : turn (rotation minusId) pole = north).symm
  have hz : inMomentum one_pos minusId ψ 0 0 = 0 := by
    change (D 1 0 ^ 2)⁻¹ • liftWave 1 ψ 0 ((turn (rotation minusId)).symm (chart one_pos 0)) = _
    rw [← north_chart, hn, liftWave_pole, smul_zero]
  have hbad := hc.2
  rw [hz, heq, ← (hψ 0).2] at hbad
  norm_num [ψ, lowerWave, D_eq] at hbad

/-- Przy p₀ = 2 granica przekształconej amplitudy zespolonej wynosi i. -/
theorem complex_infinity :
    Filter.Tendsto (fun p : P => ((2 : ℝ) ^ 2 + ‖p‖ ^ 2) ^ 2 • wave p)
      (Filter.cocompact P) (nhds Complex.I) := by
  have he : lowerWave two_pos (fun _ => Complex.I) = wave := by
    funext p
    rw [lowerWave, D_eq, wave]
  have hk : 2 / π ^ 2 / (2 * 2) = (2 * π ^ 2)⁻¹ := by field_simp
  have hp := ((full_sphere_lower_iff two_pos (2 / π ^ 2) (fun _ => Complex.I)).mp
    (by rw [hk]; exact constant_solution Complex.I)).2.2
  rw [he] at hp
  rw [hp]
  exact complex_coulomb.2.1.limit_infinity two_pos

/-- Obrót zmienia rozwiązanie. Porównanie w zerze i na osi p₁ = 2. -/
theorem rotation_nontrivial :
    let ψ := coordinateMomentum two_pos 3
    let χ := solutionAction two_pos (2 * 2 / π ^ 2) ℝ exchange ψ
    ψ.val 0 = 1/16 ∧ χ.val 0 = 0 ∧ ψ.val axis = 0 ∧ χ.val axis = 1/64 ∧
    ψ ≠ χ ∧ CoulombEquation 2 (4 / π ^ 2) ψ.val ∧ CoulombEquation 2 (4 / π ^ 2) χ.val := by
  intro ψ χ
  have h₀ := rotated_pair two_pos 0
  have h₂ := rotated_pair two_pos axis
  have hx : ‖axis‖ ^ 2 = 4 := by
    rw [← momentum_sq]
    norm_num [axis, momentumSq, triple, vector]
  have h₀' : ψ.val 0 = 1/16 ∧ χ.val 0 = 0 := by
    refine ⟨h₀.1.trans ?_, h₀.2.trans ?_⟩ <;> norm_num
  have h₂' : ψ.val axis = 0 ∧ χ.val axis = 1/64 := by
    refine ⟨h₂.1.trans ?_, h₂.2.trans ?_⟩
    · norm_num [hx]
    · rw [hx, show axis 0 = 2 by rfl]
      norm_num
  refine ⟨h₀'.1, h₀'.2, h₂'.1, h₂'.2, ?_, ?_⟩
  · intro he
    have hc := congrArg (fun φ => φ.val 0) he
    rw [h₀'.1, h₀'.2] at hc
    norm_num at hc
  · rw [show (4 : ℝ) / π ^ 2 = 2 * 2 / π ^ 2 by norm_num]
    exact ⟨ψ.property, χ.property⟩

end SeedCore.V5.B6Fock.Tests
