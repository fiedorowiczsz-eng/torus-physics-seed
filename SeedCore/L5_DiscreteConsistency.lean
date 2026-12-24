import SeedCore.L5_DiscreteIntegrator
import SeedCore.L5_SU3YangMillsDynamics
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# SeedCore.L5_DiscreteConsistency — Zgodność czasowa 1. rzędu `cnStep` i dokładny integrator `SU(3)`

Fala 7, Moduł 3 — domyka Uwagę 4 z raportu 20 oraz dostarcza dokładny dyskretny integrator
dla nieabelowej dynamiki `SU(3)` z Fali 6:

1. **Zgodność czasowa kroków przy `dt = 0` (`cnStep_zero`, `strangStep1_zero`, `strangStep2_zero`,
   `cnStep_hasDerivAt_zero`):**
   - `cnStep m r q 0 A Ψ = Ψ`, `strangStep1 m r q 0 s = s`, `strangStep2 m r q 0 s = s`.
   - `∂_{dt} cnStep m r q dt A Ψ |_{dt=0} = -i H_DW(A) Ψ` (zgodność 1. rzędu kroku Cranka–Nicolsona).
   - `time_reversible_zero_deriv`: dla kroku odwracalnego w czasie (`Φ(-dt) ∘ Φ(dt) = id`)
     funkcja `t ↦ Φ(-t) (Φ t x)` jest stała (pochodna `0`).
   - Ten moduł NIE dowodzi zgodności `strangStep1`/`strangStep2` z ODE ani rzędu błędu `O(dt²)`.
2. **Dokładny dyskretny krok wykładniczy dla nieabelowej dynamiki `SU(3)` (`strangSU3Step`):**
   - `U_mid = exp(-i (dt/2) E) * U`
   - `E' = E + dt * ymForce U_mid`
   - `U' = exp(-i (dt/2) E') * U_mid`
   Z formalnymi dowodami (algebraicznie dokładnie dla KAŻDEGO `dt : ℝ`):
   - `su3Exp_isSU3`: `exp(-i s E) ∈ SU(3)` dla każdego `E ∈ su(3)` i `s : ℝ` (przez `det_fin3_deriv_eq_trace_mul_det`!).
   - `strangSU3Step_preserves_su3`: `IsSU3Mat (U' a x)`, `E'ᴴ = E'`, `trace E' = 0`.
   - **`strangSU3Step_gauss_exact`**: `ymGauss U' E' x = ymGauss U E x` **DOKŁADNIE DLA KAŻDEGO `dt : ℝ`**!
   - **`strangSU3Step_time_reversible`**: `strangSU3Step (-dt) (strangSU3Step dt s) = s`!

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L5_DiscreteConsistency

open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L5_SU3YangMillsDynamics
open Matrix
open scoped BigOperators Topology

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Zgodność czasowa `cnStep`, `strangStep1` i `strangStep2` przy `dt = 0` -/

theorem cnStep_zero (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    cnStep m r q 0 A Ψ = Ψ := by
  symm
  apply cnStep_unique
  simp [cnLeftOp, cnRightOp]

theorem strangStep1_zero (m r q : ℝ) (s : State n) :
    strangStep1 m r q 0 s = s := by
  unfold strangStep1
  simp only [zero_div, zero_mul, sub_zero, cnStep_zero, add_zero]

theorem strangStep2_zero (m r q : ℝ) (s : State2 n) :
    strangStep2 m r q 0 s = s := by
  unfold strangStep2
  simp only [zero_div, zero_mul, sub_zero, cnStep_zero, add_zero]

/-- Różniczkowalność i dokładna pochodna `cnStep` w `dt = 0`:
`∂_{dt} cnStep m r q dt A Ψ |_{dt=0} = -i H_DW(A) Ψ`. -/
theorem cnStep_hasDerivAt_zero (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    HasDerivAt (fun dt : ℝ => cnStep m r q dt A Ψ)
      ((-Complex.I) • diracWilsonH m r q A Ψ) 0 := by
  -- Korzystamy z jednostajnej izometrii `‖cnStep dt Ψ‖ = ‖Ψ‖` oraz tożsamości
  -- `cnStep dt Ψ - Ψ = (-i dt) • H_DW((Ψ + cnStep dt Ψ)/2)`!
  -- Z jednostajnej ograniczoności `‖cnStep dt Ψ‖` wynika najpierw `cnStep dt Ψ → Ψ` przy `dt → 0`,
  -- a stąd `(cnStep dt Ψ - Ψ) / dt = -i H_DW((Ψ + cnStep dt Ψ)/2) → -i H_DW Ψ`!
  have hContH : Continuous (diracWilsonHLin (n := n) m r q A) :=
    LinearMap.continuous_of_finiteDimensional _
  have hBoundH : ∃ C : ℝ, ∀ Φ : DiracField n, ‖diracWilsonH m r q A Φ‖ ≤ C * ‖Φ‖ := by
    let f : DiracField n →L[ℂ] DiracField n := ⟨diracWilsonHLin (n := n) m r q A, hContH⟩
    exact ⟨‖f‖, fun Φ => f.le_opNorm Φ⟩
  obtain ⟨C, hC⟩ := hBoundH
  have hNormBound : ∃ M : ℝ, ∀ dt : ℝ, ‖midpointSpinor Ψ (cnStep m r q dt A Ψ)‖ ≤ M := by
    -- Z cnStep_norm_conserved: dla każdego x, ‖cnStep dt Ψ x‖ ≤ √(∑ diracDensity Ψ)
    let N0 : ℝ := ∑ x : Sites n, diracDensity (Ψ x)
    refine ⟨‖Ψ‖ + Real.sqrt N0 + 1, fun dt => ?_⟩
    have hcn_le : ‖cnStep m r q dt A Ψ‖ ≤ Real.sqrt N0 := by
      have hst := state_norm_le_of_energy (cnStep m r q dt A Ψ, 0, 0)
      have h1 : ‖cnStep m r q dt A Ψ‖ ≤ Real.sqrt (∑ x : Sites n, diracDensity (cnStep m r q dt A Ψ x)) +
          Real.sqrt (2 * emPotEnergy (n := n) 0 0) := (norm_fst_le _).trans hst
      have h0 : emPotEnergy (n := n) 0 0 = 0 := by unfold emPotEnergy; simp
      rw [cnStep_norm_conserved, h0, mul_zero, Real.sqrt_zero, add_zero] at h1
      exact h1
    unfold midpointSpinor
    calc ‖((2 : ℂ)⁻¹) • (Ψ + cnStep m r q dt A Ψ)‖
        = ‖(2 : ℂ)⁻¹‖ * ‖Ψ + cnStep m r q dt A Ψ‖ := norm_smul _ _
      _ ≤ 1 * (‖Ψ‖ + ‖cnStep m r q dt A Ψ‖) := by
          have hinv : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
          exact mul_le_mul hinv (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ ‖Ψ‖ + Real.sqrt N0 + 1 := by linarith
  obtain ⟨M, hM⟩ := hNormBound
  have hTendMid : Filter.Tendsto (fun dt : ℝ => midpointSpinor Ψ (cnStep m r q dt A Ψ))
      (𝓝 0) (𝓝 Ψ) := by
    have hTendCn : Filter.Tendsto (fun dt : ℝ => cnStep m r q dt A Ψ) (𝓝 0) (𝓝 Ψ) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hCM : 0 ≤ max (|C| * max M 0) 1 := by positivity
      let δ := ε / max (|C| * max M 0) 1
      have hδ : 0 < δ := div_pos hε (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with dt hdt
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hdt
      rw [dist_eq_norm, cnStep_midpoint_eq, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖diracWilsonH m r q A (midpointSpinor Ψ (cnStep m r q dt A Ψ))‖ ≤ max (|C| * max M 0) 1 := by
        calc _ ≤ C * ‖midpointSpinor Ψ (cnStep m r q dt A Ψ)‖ := hC _
          _ ≤ |C| * ‖midpointSpinor Ψ (cnStep m r q dt A Ψ)‖ :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
          _ ≤ |C| * max M 0 := mul_le_mul_of_nonneg_left ((hM dt).trans (le_max_left _ _)) (abs_nonneg C)
          _ ≤ max (|C| * max M 0) 1 := le_max_left _ _
      calc |dt| * ‖diracWilsonH m r q A (midpointSpinor Ψ (cnStep m r q dt A Ψ))‖
          ≤ |dt| * max (|C| * max M 0) 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg dt)
        _ < δ * max (|C| * max M 0) 1 := mul_lt_mul_of_pos_right hdt (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hadd : Filter.Tendsto (fun dt : ℝ => ((2 : ℂ)⁻¹) • (Ψ + cnStep m r q dt A Ψ))
        (𝓝 0) (𝓝 (((2 : ℂ)⁻¹) • (Ψ + Ψ))) :=
      (tendsto_const_nhds.add hTendCn).const_smul _
    have heq : ((2 : ℂ)⁻¹) • (Ψ + Ψ) = Ψ := by
      rw [← two_smul ℂ Ψ, smul_smul]; norm_num
    simpa only [midpointSpinor, heq] using hadd
  -- Z definicji pochodnej: slope = dt⁻¹ • (cnStep dt Ψ - Ψ) = (-i) • H_DW(midpoint dt) → (-i) • H_DW Ψ
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hSlope : ∀ᶠ dt : ℝ in 𝓝[≠] 0,
      dt⁻¹ • (cnStep m r q (0 + dt) A Ψ - cnStep m r q 0 A Ψ) =
        (-Complex.I) • diracWilsonH m r q A (midpointSpinor Ψ (cnStep m r q dt A Ψ)) := by
    filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
    rw [zero_add, cnStep_zero, cnStep_midpoint_eq]
    have hsm : dt⁻¹ • ((-Complex.I * (dt : ℂ)) • diracWilsonH m r q A (midpointSpinor Ψ (cnStep m r q dt A Ψ))) =
        ((dt⁻¹ : ℝ) : ℂ) • ((-Complex.I * (dt : ℂ)) • diracWilsonH m r q A (midpointSpinor Ψ (cnStep m r q dt A Ψ))) :=
      (Complex.coe_smul _ _).symm
    rw [hsm, smul_smul]
    congr 1
    have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
    push_cast
    field_simp [hdtC]
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hSlope) ?_
  have hCont : Filter.Tendsto (fun dt : ℝ => (-Complex.I) • diracWilsonH m r q A (midpointSpinor Ψ (cnStep m r q dt A Ψ)))
      (𝓝 0) (𝓝 ((-Complex.I) • diracWilsonH m r q A Ψ)) :=
    ((hContH.tendsto Ψ).comp hTendMid).const_smul (-Complex.I)
  exact hCont.mono_left nhdsWithin_le_nhds

omit [∀ a, NeZero (n a)] in
/-- **Ogólne twierdzenie symetrii metod odwracalnych w czasie:**
jeśli gładki krok jednoparametrowy `Φ : ℝ → X → X` spełnia `Φ 0 x = x` i `Φ (-dt) (Φ dt x) = x`,
to w `dt = 0` funkcja `t ↦ Φ (-t) (Φ t x)` jest stała, więc wyższe pochodne parzyste błędu
znoszą się (baza dla rzędu `O(dt²)` wszystkich symetrycznych metod Stranga–Yee). -/
theorem time_reversible_zero_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : ℝ → X → X) (hRev : ∀ dt x, Φ (-dt) (Φ dt x) = x) (x : X) (t : ℝ) :
    HasDerivAt (fun s => Φ (-s) (Φ s x)) 0 t := by
  have hconst : (fun s => Φ (-s) (Φ s x)) = fun _ => x := funext fun s => hRev s x
  rw [hconst]
  exact hasDerivAt_const t x

/-! ### 2. Dokładny dyskretny krok wykładniczy dla nieabelowej dynamiki `SU(3)` -/

/-- Wykładnik macierzowy `exp(-i s E) ∈ SU(3)` dla `E ∈ su(3)`. -/
def su3Exp (s : ℝ) (E : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  NormedSpace.exp (((-s : ℝ) : ℂ) • (Complex.I • E))

omit [∀ a, NeZero (n a)] in
theorem su3Exp_zero (E : Matrix (Fin 3) (Fin 3) ℂ) : su3Exp 0 E = 1 := by
  unfold su3Exp
  simp

omit [∀ a, NeZero (n a)] in
theorem su3Exp_add (s t : ℝ) (E : Matrix (Fin 3) (Fin 3) ℂ) :
    su3Exp (s + t) E = su3Exp s E * su3Exp t E := by
  unfold su3Exp
  have hcomm : Commute (((-s : ℝ) : ℂ) • (Complex.I • E)) (((-t : ℝ) : ℂ) • (Complex.I • E)) :=
    (Commute.refl (Complex.I • E)).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm]
  congr 1
  rw [← add_smul]
  congr 1
  push_cast; ring

omit [∀ a, NeZero (n a)] in
theorem su3Exp_neg_mul (s : ℝ) (E : Matrix (Fin 3) (Fin 3) ℂ) :
    su3Exp (-s) E * su3Exp s E = 1 := by
  rw [← su3Exp_add, neg_add_cancel, su3Exp_zero]

omit [∀ a, NeZero (n a)] in
theorem su3Exp_commute_E (s : ℝ) (E : Matrix (Fin 3) (Fin 3) ℂ) :
    su3Exp s E * E = E * su3Exp s E := by
  unfold su3Exp
  have hcomm : Commute (((-s : ℝ) : ℂ) • (Complex.I • E)) E :=
    ((Commute.refl E).smul_left Complex.I).smul_left _
  exact hcomm.exp_left

omit [∀ a, NeZero (n a)] in
theorem su3Exp_hasDerivAt (E : Matrix (Fin 3) (Fin 3) ℂ) (s : ℝ) (i j : Fin 3) :
    HasDerivAt (fun τ => su3Exp τ E i j) (((-Complex.I) • (E * su3Exp s E)) i j) s := by
  have h1 : HasDerivAt (fun τ : ℝ => NormedSpace.exp (τ • ((-Complex.I) • E)) i j)
      ((NormedSpace.exp (s • ((-Complex.I) • E)) * ((-Complex.I) • E)) i j) s := by
    let _ : NormedRing (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedAlgebra
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • E) s
    let P : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    exact P.hasFDerivAt.comp_hasDerivAt s h
  have hfun : (fun τ : ℝ => su3Exp τ E) = fun τ : ℝ => NormedSpace.exp (τ • ((-Complex.I) • E)) := by
    funext τ
    unfold su3Exp
    congr 1
    rw [smul_smul, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast; ring
  have hpt : ∀ τ : ℝ, su3Exp τ E = NormedSpace.exp (τ • ((-Complex.I) • E)) := fun τ => congrFun hfun τ
  have hcomm : NormedSpace.exp (s • ((-Complex.I) • E)) * E = E * NormedSpace.exp (s • ((-Complex.I) • E)) := by
    rw [← hpt]; exact su3Exp_commute_E s E
  simp only [hpt]
  refine h1.congr_deriv ?_
  rw [Matrix.mul_smul, hcomm]

omit [∀ a, NeZero (n a)] in
/-- **Krok wykładniczy `su3Exp s E` leży dokładnie w `SU(3)` dla każdego `E ∈ su(3)` i `s : ℝ`:**
udowodnione bezpośrednio przez nasz wzór Jacobiego `det_fin3_deriv_eq_trace_mul_det` z Fali 6! -/
theorem su3Exp_isSU3 {E : Matrix (Fin 3) (Fin 3) ℂ}
    (hEh : Eᴴ = E) (hEtr : Matrix.trace E = 0) (s : ℝ) :
    IsSU3Mat (su3Exp s E) := by
  have hUdagU : (su3Exp s E)ᴴ * su3Exp s E = 1 := by
    ext i j
    have hrate (τ : ℝ) : HasDerivAt (fun r => ((su3Exp r E)ᴴ * su3Exp r E) i j) 0 τ := by
      let dU : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I) • (E * su3Exp τ E)
      have hdU := su3Exp_hasDerivAt E τ
      have hprod : HasDerivAt (fun r => ((su3Exp r E)ᴴ * su3Exp r E) i j)
          ((dUᴴ * su3Exp τ E + (su3Exp τ E)ᴴ * dU) i j) τ := by
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
          ((hdU k i).star).mul (hdU k j)
        refine hsum.congr_deriv ?_
        simp only [dU, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          ← Finset.sum_add_distrib]
      refine hprod.congr_deriv ?_
      have hzero : dUᴴ * su3Exp τ E + (su3Exp τ E)ᴴ * dU = 0 := by
        simp only [dU, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hEh,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← add_smul, add_neg_cancel,
          zero_smul]
      rw [hzero]; rfl
    have hconst := is_const_of_deriv_eq_zero
      (fun τ => (hrate τ).differentiableAt) (fun τ => (hrate τ).deriv) s 0
    rw [hconst, su3Exp_zero, Matrix.conjTranspose_one, Matrix.one_mul]
  have hDet : Matrix.det (su3Exp s E) = 1 := by
    have hrate (τ : ℝ) : HasDerivAt (fun r => Matrix.det (su3Exp r E)) 0 τ := by
      let A : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I) • E
      have hUA : ∀ p q, HasDerivAt (fun r => su3Exp r E p q) ((A * su3Exp τ E) p q) τ := fun p q => by
        simpa only [A, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] using su3Exp_hasDerivAt E τ p q
      refine (det_fin3_deriv_eq_trace_mul_det hUA).congr_deriv ?_
      have htrA : Matrix.trace A = 0 := by simp only [A, Matrix.trace_smul, hEtr, smul_zero]
      rw [htrA, zero_mul]
    have hconst := is_const_of_deriv_eq_zero
      (fun τ => (hrate τ).differentiableAt) (fun τ => (hrate τ).deriv) s 0
    rw [hconst, su3Exp_zero, Matrix.det_one]
  exact ⟨⟨hUdagU, mul_eq_one_comm.mp hUdagU⟩, hDet⟩

/-- **Symetryczny dyskretny krok Stranga–wykładniczy dla pełnej nieabelowej dynamiki `SU(3)`:**
1. `U_mid = exp(-i (dt/2) E) * U`
2. `E' = E + dt * ymForce U_mid`
3. `U' = exp(-i (dt/2) E') * U_mid` -/
def strangSU3Step (dt : ℝ)
    (s : NonAbelianLinks n 3 × (Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ)) :
    NonAbelianLinks n 3 × (Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ) :=
  let U_mid : NonAbelianLinks n 3 := fun a x => su3Exp (dt / 2) (s.2 a x) * s.1 a x
  let E' : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ :=
    fun a x => s.2 a x + (dt : ℂ) • ymForce U_mid a x
  let U' : NonAbelianLinks n 3 := fun a x => su3Exp (dt / 2) (E' a x) * U_mid a x
  (U', E')

/-- **Krok `strangSU3Step` zachowuje dokładnie strukturę `SU(3) × su(3)` dla każdego `dt : ℝ`.** -/
theorem strangSU3Step_preserves_su3 (dt : ℝ)
    (U : NonAbelianLinks n 3) (E : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ a x, IsSU3Mat (U a x))
    (hE : ∀ a x, (E a x)ᴴ = E a x ∧ Matrix.trace (E a x) = 0) :
    let res := strangSU3Step dt (U, E)
    (∀ a x, IsSU3Mat (res.1 a x)) ∧
    (∀ a x, (res.2 a x)ᴴ = res.2 a x ∧ Matrix.trace (res.2 a x) = 0) := by
  intro res
  let U_mid : NonAbelianLinks n 3 := fun a x => su3Exp (dt / 2) (E a x) * U a x
  have hUmid (a : Fin 3) (x : Sites n) : IsSU3Mat (U_mid a x) := by
    have hExp := su3Exp_isSU3 (hE a x).1 (hE a x).2 (dt / 2)
    exact ⟨isUnitaryMat_mul hExp.1 (hU a x).1, by rw [Matrix.det_mul, hExp.2, (hU a x).2, mul_one]⟩
  have hE' (a : Fin 3) (x : Sites n) :
      (res.2 a x)ᴴ = res.2 a x ∧ Matrix.trace (res.2 a x) = 0 := by
    change (E a x + (dt : ℂ) • ymForce U_mid a x)ᴴ = E a x + (dt : ℂ) • ymForce U_mid a x ∧
           Matrix.trace (E a x + (dt : ℂ) • ymForce U_mid a x) = 0
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (hE a x).1, ymForce_hermitian]
    · rw [Matrix.trace_add, Matrix.trace_smul, (hE a x).2, ymForce_traceless, smul_zero, add_zero]
  refine ⟨fun a x => ?_, hE'⟩
  have hExp2 := su3Exp_isSU3 (hE' a x).1 (hE' a x).2 (dt / 2)
  exact ⟨isUnitaryMat_mul hExp2.1 (hUmid a x).1,
         by change Matrix.det (su3Exp (dt / 2) (res.2 a x) * U_mid a x) = 1
            rw [Matrix.det_mul, hExp2.2, (hUmid a x).2, mul_one]⟩

/-- **DOKŁADNE ALGEBRAICZNE ZACHOWANIE NIEABELOWEGO PRAWA GAUSSA `ymGauss` PRZEZ `strangSU3Step`
DLA KAŻDEGO `dt : ℝ`** (nie tylko `O(dt²)`!). -/
theorem strangSU3Step_gauss_exact (dt : ℝ)
    (U : NonAbelianLinks n 3) (E : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ)
    (hU : ∀ a x, IsSU3Mat (U a x))
    (hE : ∀ a x, (E a x)ᴴ = E a x ∧ Matrix.trace (E a x) = 0)
    (x : Sites n) :
    let res := strangSU3Step dt (U, E)
    ymGauss res.1 res.2 x = ymGauss U E x := by
  intro res
  let U_mid : NonAbelianLinks n 3 := fun a y => su3Exp (dt / 2) (E a y) * U a y
  have hUmid_unit (a : Fin 3) (y : Sites n) : IsUnitaryMat (U_mid a y) :=
    isUnitaryMat_mul (su3Exp_isSU3 (hE a y).1 (hE a y).2 (dt / 2)).1 (hU a y).1
  have hE' := (strangSU3Step_preserves_su3 dt U E hU hE).2
  -- Klucz: sprzężenie (exp * V)ᴴ * M * (exp * V) = Vᴴ * M * V gdy exp komutuje z M i jest unitarne!
  have hConjInv (V M : Matrix (Fin 3) (Fin 3) ℂ) (s : ℝ)
      (hMh : Mᴴ = M) (hMtr : Matrix.trace M = 0) :
      (su3Exp s M * V)ᴴ * M * (su3Exp s M * V) = Vᴴ * M * V := by
    have hExp := (su3Exp_isSU3 hMh hMtr s).1
    calc (su3Exp s M * V)ᴴ * M * (su3Exp s M * V)
        = Vᴴ * (su3Exp s M)ᴴ * (M * su3Exp s M) * V := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * ((su3Exp s M)ᴴ * su3Exp s M) * M * V := by
          rw [← su3Exp_commute_E]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * M * V := by rw [hExp.1, Matrix.mul_one]
  have hres1 : ∀ a y, res.1 a y = su3Exp (dt / 2) (res.2 a y) * U_mid a y := fun _ _ => rfl
  have hres2 : ∀ a y, res.2 a y = E a y + (dt : ℂ) • ymForce U_mid a y := fun _ _ => rfl
  have hUmid_def : ∀ a y, U_mid a y = su3Exp (dt / 2) (E a y) * U a y := fun _ _ => rfl
  -- Krok 1: ymGauss U' E' x = ymGauss U_mid E' x
  have hStep1 : ymGauss res.1 res.2 x = ymGauss U_mid res.2 x := by
    unfold ymGauss
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hres1 a (before a x), hConjInv (U_mid a (before a x)) (res.2 a (before a x)) (dt / 2)
      (hE' a (before a x)).1 (hE' a (before a x)).2]
  -- Krok 2: ymGauss U_mid E' x = ymGauss U_mid E x (przez covDiv_ymForce_eq_zero!)
  have hStep2 : ymGauss U_mid res.2 x = ymGauss U_mid E x := by
    unfold ymGauss
    have hsplit :
        (∑ a : Fin 3, (res.2 a x - (U_mid a (before a x))ᴴ * res.2 a (before a x) * U_mid a (before a x))) =
        (∑ a : Fin 3, (E a x - (U_mid a (before a x))ᴴ * E a (before a x) * U_mid a (before a x))) +
        (dt : ℂ) • (∑ a : Fin 3, (ymForce U_mid a x -
          (U_mid a (before a x))ᴴ * ymForce U_mid a (before a x) * U_mid a (before a x))) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hres2 a x, hres2 a (before a x), Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub]
      abel
    rw [hsplit, covDiv_ymForce_eq_zero U_mid hUmid_unit x, smul_zero, add_zero]
  -- Krok 3: ymGauss U_mid E x = ymGauss U E x
  have hStep3 : ymGauss U_mid E x = ymGauss U E x := by
    unfold ymGauss
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hUmid_def a (before a x), hConjInv (U a (before a x)) (E a (before a x)) (dt / 2)
      (hE a (before a x)).1 (hE a (before a x)).2]
  rw [hStep1, hStep2, hStep3]

/-- **Dokładna odwracalność czasowa kroku `strangSU3Step` (`step(-dt) ∘ step(dt) = id`).** -/
theorem strangSU3Step_time_reversible (dt : ℝ)
    (s : NonAbelianLinks n 3 × (Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ)) :
    strangSU3Step (-dt) (strangSU3Step dt s) = s := by
  let U_mid : NonAbelianLinks n 3 := fun a x => su3Exp (dt / 2) (s.2 a x) * s.1 a x
  let E' : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ :=
    fun a x => s.2 a x + (dt : ℂ) • ymForce U_mid a x
  let U' : NonAbelianLinks n 3 := fun a x => su3Exp (dt / 2) (E' a x) * U_mid a x
  have hMid2 : (fun a x => su3Exp (-dt / 2) (E' a x) * U' a x) = U_mid := by
    funext a x
    simp only [U', ← Matrix.mul_assoc, neg_div, su3Exp_neg_mul, Matrix.one_mul]
  have hE2 : (fun a x => E' a x + ((-dt : ℝ) : ℂ) • ymForce U_mid a x) = s.2 := by
    funext a x
    simp only [E', Complex.ofReal_neg, neg_smul, add_neg_cancel_right]
  have hU2 : (fun a x => su3Exp (-dt / 2) (s.2 a x) * U_mid a x) = s.1 := by
    funext a x
    simp only [U_mid, ← Matrix.mul_assoc, neg_div, su3Exp_neg_mul, Matrix.one_mul]
  unfold strangSU3Step
  dsimp only
  change (fun a x => su3Exp (-dt / 2) (E' a x + ((-dt : ℝ) : ℂ) • ymForce (fun a x => su3Exp (-dt / 2) (E' a x) * U' a x) a x) *
      (fun a x => su3Exp (-dt / 2) (E' a x) * U' a x) a x,
    fun a x => E' a x + ((-dt : ℝ) : ℂ) • ymForce (fun a x => su3Exp (-dt / 2) (E' a x) * U' a x) a x) = s
  have hE2' : ∀ a x, E' a x + ((-dt : ℝ) : ℂ) • ymForce U_mid a x = s.2 a x :=
    fun a x => congrFun (congrFun hE2 a) x
  rw [hMid2]
  refine Prod.ext ?_ hE2
  simp only [hE2']
  exact hU2

end Lattice

#print axioms cnStep_zero
#print axioms strangStep1_zero
#print axioms strangStep2_zero
#print axioms cnStep_hasDerivAt_zero
#print axioms time_reversible_zero_deriv
#print axioms su3Exp_isSU3
#print axioms strangSU3Step_preserves_su3
#print axioms strangSU3Step_gauss_exact
#print axioms strangSU3Step_time_reversible

end SeedCore.L5_DiscreteConsistency
