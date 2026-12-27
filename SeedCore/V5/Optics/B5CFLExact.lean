import SeedCore.V5.Optics.B5CFLPower
import SeedCore.V5.Optics.B5CFLScalar

/-!
Ostra norma operatorowa każdej potęgi kroku na granicy CFL.
Świadek osiągający normę zależy od k, w odróżnieniu od stałych danych
początkowych wystarczających do liniowej ucieczki pojedynczej orbity.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open Matrix

namespace Medium

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

theorem coordinates_mode_pow (dt : ℝ) (s : State n) (i : ModeIndex n) (k : ℕ) :
    (fun a => M.coordinates ((opticalYeeStep dt M.ne M.np)^[k] s) (a, i)) =
      (modalMatrix dt (M.eigenvalue i) ^ k) *ᵥ (fun a => M.coordinates s (a, i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', M.coordinates_step, pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    funext a
    exact mulVec_blocks _ _ _ _

theorem measured_modes (s : State n) :
    ‖M.measured s‖ ^ 2 = ∑ i, modalSquare (M.eigenvalue i) (fun a => M.coordinates s (a, i)) := by
  rw [M.measured_norm_sq, M.energy_eq, mul_div_cancel₀ _ (by norm_num), M.mass_parseval,
    M.stiffness_parseval, add_comm, ← Finset.sum_add_distrib]
  rfl

theorem physical_factor_upper {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4)
    (u : LinearMap.range M.observe) (k : ℕ) :
    ‖(M.physicalStep dt ^ k) u‖ ≤ criticalFactor k * ‖u‖ := by
  obtain ⟨s, rfl⟩ := M.measured_surjective u
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (criticalFactor_pos k).le (norm_nonneg _)),
    physical_power, measured_modes, mul_pow, measured_modes, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coordinates_mode_pow]
  exact modal_power_bound (M.eigenvalue_nonneg i) (M.mode_interval h i).2 k _

theorem measured_top (v : Fin 2 → ℝ) :
    ‖M.measured (insertMode M.topMode v)‖ ^ 2 = modalSquare M.lambdaMax v := by
  rw [M.measured_norm_sq, M.energy_eq, mul_div_cancel₀ _ (by norm_num)]
  change M.mass (v 1 • M.topMode) + M.stiffness (v 0 • M.topMode) =
    M.lambdaMax * (v 0) ^ 2 + (v 1) ^ 2
  rw [mass_smul, stiffness_smul, topMode_mass, topMode_stiffness]
  ring

/-- Maksymalizator w krytycznym bloku. Nie wymaga wyboru znaku dt. -/
def extremalState (dt : ℝ) (k : ℕ) : State n :=
  insertMode M.topMode ![criticalFactor k, -(dt * M.lambdaMax) / 2]

theorem extremal_gauss {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) (k j : ℕ) (x : Sites n) :
    opticalGauss M.ne ((opticalYeeStep dt M.ne M.np)^[j] (M.extremalState dt k)).2 x = 0 := by
  rw [M.gauss_iter]
  apply M.gauss_of_eigen (critical_nonzero h).2.1
  change M.K ((-(dt * M.lambdaMax) / 2) • M.topMode) =
    M.lambdaMax • ((-(dt * M.lambdaMax) / 2) • M.topMode)
  rw [map_smul, K_topMode, smul_comm]

theorem extremal_iter {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) (k : ℕ) :
    (opticalYeeStep dt M.ne M.np)^[k] (M.extremalState dt k) =
      insertMode M.topMode ![(-1 : ℝ) ^ k * criticalFactor k,
        (-1 : ℝ) ^ k * (-(dt * M.lambdaMax) / 2) * criticalFactor k ^ 2] := by
  rw [extremalState, M.iterate_insert dt M.K_topMode, critical_power h]
  apply congrArg (insertMode M.topMode)
  funext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [criticalFactor_sq]
    ring

theorem extremal_initial {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) (k : ℕ) :
    ‖M.measured (M.extremalState dt k)‖ ^ 2 = M.lambdaMax * (criticalFactor k ^ 2 + 1) := by
  rw [extremalState, measured_top]
  change M.lambdaMax * criticalFactor k ^ 2 + (-(dt * M.lambdaMax) / 2) ^ 2 = _
  linear_combination M.lambdaMax / 4 * h

theorem extremal_amplification {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) (k : ℕ) :
    let u := M.measured (M.extremalState dt k)
    0 < ‖u‖ ∧ ‖(M.physicalStep dt ^ k) u‖ = criticalFactor k * ‖u‖ := by
  intro u
  have hp := M.lambdaMax_pos_of_critical_or_over h.ge
  have hu : ‖u‖ ^ 2 = M.lambdaMax * (criticalFactor k ^ 2 + 1) := M.extremal_initial h k
  have hn : 0 < ‖u‖ := by
    have hs : 0 < ‖u‖ ^ 2 := by rw [hu]; positivity
    nlinarith [norm_nonneg u]
  refine ⟨hn, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_pos (criticalFactor_pos k) hn).le, mul_pow, hu]
  unfold u
  rw [M.physical_power, M.extremal_iter h, M.measured_top]
  change M.lambdaMax * ((-1 : ℝ) ^ k * criticalFactor k) ^ 2 +
    ((-1 : ℝ) ^ k * (-(dt * M.lambdaMax) / 2) * criticalFactor k ^ 2) ^ 2 = _
  have hs : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hd : (-(dt * M.lambdaMax) / 2) ^ 2 = M.lambdaMax := by
    linear_combination M.lambdaMax / 4 * h
  rw [mul_pow, mul_pow, mul_pow, hs, hd]
  ring

/-- Norma w przestrzeni obserwabli z ‖u‖² = 2H. Wartość jest osiągana
w sektorze Gaussa dla każdego k, w tym dla k = 0. -/
theorem critical_opNorm_exact {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) (k : ℕ) :
    M.physicalOpNorm dt k = Real.sqrt (1 + (k : ℝ) ^ 2) + k := by
  change M.physicalOpNorm dt k = criticalFactor k
  apply le_antisymm
  · exact (LinearMap.toContinuousLinearMap (M.physicalStep dt ^ k)).opNorm_le_bound
      (criticalFactor_pos k).le (fun u => M.physical_factor_upper h.le u k)
  · obtain ⟨hn, he⟩ := M.extremal_amplification h k
    apply le_of_mul_le_mul_right _ hn
    rw [← he]
    exact (LinearMap.toContinuousLinearMap (M.physicalStep dt ^ k)).le_opNorm _

/-- Największy iloraz energii fizycznej po k krokach i energii początkowej.
Wystarczy rozważać stany o zerowej dywergencji ważonej. -/
theorem critical_energy_maximum {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) (k : ℕ) :
    IsGreatest {r : ℝ | ∃ s : State n, (∀ x, opticalGauss M.ne s.2 x = 0) ∧
        0 < opticalEnergy M.ne M.np s.1 s.2 ∧
        (let sk := (opticalYeeStep dt M.ne M.np)^[k] s
         r = opticalEnergy M.ne M.np sk.1 sk.2 / opticalEnergy M.ne M.np s.1 s.2)}
      (criticalFactor k ^ 2) := by
  constructor
  · obtain ⟨hn, he⟩ := M.extremal_amplification h k
    have hp := pow_pos hn 2
    rw [M.measured_norm_sq] at hp
    have hs : 0 < opticalEnergy M.ne M.np (M.extremalState dt k).1 (M.extremalState dt k).2 :=
      by linarith only [hp]
    refine ⟨M.extremalState dt k, M.extremal_gauss h k 0, hs, (eq_div_iff hs.ne').mpr ?_⟩
    have hh := congrArg (fun x : ℝ => x ^ 2) he
    rw [M.physical_power, M.measured_norm_sq, mul_pow, M.measured_norm_sq] at hh
    linarith only [hh]
  · rintro r ⟨s, _, hs, hr⟩
    dsimp only at hr
    rw [hr, div_le_iff₀ hs]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (M.physical_factor_upper h.le (M.measured s) k) 2
    rw [M.physical_power, M.measured_norm_sq, mul_pow, M.measured_norm_sq] at hh
    linarith only [hh]

end Medium
end SeedCore.V5.B5CFL
