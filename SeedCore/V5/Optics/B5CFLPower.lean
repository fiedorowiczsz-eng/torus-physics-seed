import SeedCore.V5.Optics.B5CFLPhysical

/-!
Jednostajna liniowa granica wzrostu na brzegu, w normie energetycznej
przestrzeni pól. Wynika z nieujemnej energii zmodyfikowanej i rozkładu
kroku na kontrakcję diagonalną i część pozadiagonalną. Dokładna granica
normy operatorowej podzielonej przez k wynosi 2.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants
open SeedCore.L5_OpticalStabilityAndRemainder
open Filter

namespace Medium

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

def deflate (q : ℝ) (P : LinkArray n) : LinkArray n := P - q • M.K P

theorem coeff_deflate (q : ℝ) (P : LinkArray n) (i : ModeIndex n) :
    M.coeff (M.deflate q P) i = (1 - q * M.eigenvalue i) * M.coeff P i := by
  rw [deflate, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_K]
  ring

theorem mode_interval {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4) (i : ModeIndex n) :
    0 ≤ dt ^ 2 * M.eigenvalue i ∧ dt ^ 2 * M.eigenvalue i ≤ 4 :=
  ⟨mul_nonneg (sq_nonneg _) (M.eigenvalue_nonneg i),
    (mul_le_mul_of_nonneg_left (M.eigenvalue_le_max i) (sq_nonneg dt)).trans h⟩

theorem half_contraction {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4) (P : LinkArray n) :
    M.mass (M.deflate (dt ^ 2 / 2) P) ≤ M.mass P ∧
    M.stiffness (M.deflate (dt ^ 2 / 2) P) ≤ M.stiffness P := by
  have hh (i : ModeIndex n) :
      M.coeff (M.deflate (dt ^ 2 / 2) P) i ^ 2 ≤ M.coeff P i ^ 2 := by
    obtain ⟨hl, hu⟩ := M.mode_interval h i
    have hab : |1 - dt ^ 2 / 2 * M.eigenvalue i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hs : (1 - dt ^ 2 / 2 * M.eigenvalue i) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [M.coeff_deflate, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hs
  rw [mass_parseval, mass_parseval, stiffness_parseval, stiffness_parseval]
  exact ⟨Finset.sum_le_sum fun i _ => hh i,
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (M.eigenvalue_nonneg i)⟩

theorem quarter_mass {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4) (P : LinkArray n) :
    M.mass (M.deflate (dt ^ 2 / 4) P) ≤ M.mass P - dt ^ 2 / 4 * M.stiffness P := by
  rw [mass_parseval, mass_parseval, stiffness_parseval, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hl, hu⟩ := M.mode_interval h i
  have hs : (1 - dt ^ 2 / 4 * M.eigenvalue i) ^ 2 ≤ 1 - dt ^ 2 / 4 * M.eigenvalue i := by
    exact sq_le (by linarith) (by linarith)
  rw [coeff_deflate, mul_pow]
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (by ring)

theorem force_mass {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4) (A : LinkArray n) :
    dt ^ 2 * M.mass (M.K A) ≤ 4 * M.stiffness A := by
  rw [mass_parseval, stiffness_parseval, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coeff_K]
  have hi := mul_le_mul_of_nonneg_right (M.mode_interval h i).2
    (mul_nonneg (M.eigenvalue_nonneg i) (sq_nonneg (M.coeff A i)))
  linarith only [hi]

def diagonalPart (dt : ℝ) (s : State n) : State n :=
  (M.deflate (dt ^ 2 / 2) s.1, M.deflate (dt ^ 2 / 2) s.2)

def offDiagonalPart (dt : ℝ) (s : State n) : State n :=
  ((-dt) • M.deflate (dt ^ 2 / 4) s.2, dt • M.K s.1)

theorem split_step (dt : ℝ) (s : State n) :
    opticalYeeStep dt M.ne M.np s = M.diagonalPart dt s + M.offDiagonalPart dt s := by
  rw [step_eq]
  simp only [diagonalPart, offDiagonalPart, deflate, map_sub, map_smul]
  apply Prod.ext <;> funext a x <;>
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] <;> ring

theorem diagonal_contracts {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4) (s : State n) :
    ‖M.observe (M.diagonalPart dt s)‖ ≤ ‖M.observe s‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), observe_norm_sq, observe_norm_sq,
    energy_eq, energy_eq, diagonalPart]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (M.half_contraction h s.2).1 (M.half_contraction h s.1).2) (by norm_num)) (by norm_num)

theorem offDiagonal_bound {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4) (s : State n) :
    ‖M.observe (M.offDiagonalPart dt s)‖ ≤
      2 * Real.sqrt (2 * shadowEnergy dt M.ne M.np s.1 s.2) := by
  have hd := M.quarter_mass h s.2
  have hp := M.force_mass h s.1
  let V := M.deflate (dt ^ 2 / 4) s.2
  have h0 : 0 ≤ M.mass V := by rw [← norm_weight_sq]; exact sq_nonneg _
  have he : dt ^ 2 * M.stiffness V ≤ 4 * (M.mass s.2 - dt ^ 2 / 4 * M.stiffness s.2) := by
    calc
      _ ≤ dt ^ 2 * (M.lambdaMax * M.mass V) :=
        mul_le_mul_of_nonneg_left (M.rayleigh_bound V) (sq_nonneg _)
      _ ≤ 4 * M.mass V := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h h0
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by norm_num)
  have hn := (M.shadow_nonneg_iff dt).mpr h s.1 s.2
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), observe_norm_sq, mul_pow,
    Real.sq_sqrt (by positivity), shadow_eq, energy_eq]
  change 2 * ((M.mass (dt • M.K s.1) + M.stiffness ((-dt) • V)) / 2) ≤ _
  rw [mass_smul, stiffness_smul, neg_sq]
  linarith only [he, hp]

theorem orbit_bound_shadow {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4) (s : State n) (k : ℕ) :
    ‖M.observe ((opticalYeeStep dt M.ne M.np)^[k] s)‖ ≤
      ‖M.observe s‖ + k * (2 * Real.sqrt (2 * shadowEnergy dt M.ne M.np s.1 s.2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let sk := (opticalYeeStep dt M.ne M.np)^[k] s
    have hf := M.offDiagonal_bound h sk
    have hh : shadowEnergy dt M.ne M.np sk.1 sk.2 = shadowEnergy dt M.ne M.np s.1 s.2 :=
      shadowEnergy_iter_exact dt (fun a x => (M.edge_pos a x).ne') M.face_symm s k
    rw [hh] at hf
    rw [Function.iterate_succ_apply', M.split_step, map_add, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (norm_add_le _ _).trans (add_le_add ((M.diagonal_contracts h sk).trans ih) hf)

/-- Oszacowanie z jedną stałą dla wszystkich stanów, bez dzielenia przez
odległość od granicy CFL. -/
theorem physical_linear_upper {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4)
    (u : LinearMap.range M.observe) (k : ℕ) :
    ‖(M.physicalStep dt ^ k) u‖ ≤ (1 + 2 * (k : ℝ)) * ‖u‖ := by
  obtain ⟨s, rfl⟩ := M.measured_surjective u
  rw [physical_power]
  have he : Real.sqrt (2 * shadowEnergy dt M.ne M.np s.1 s.2) ≤ ‖M.observe s‖ := by
    rw [Real.sqrt_le_iff, M.observe_norm_sq]
    exact ⟨norm_nonneg _, mul_le_mul_of_nonneg_left (M.shadow_bounds dt s.1 s.2).2 (by norm_num)⟩
  apply (M.orbit_bound_shadow h s k).trans
  change _ ≤ (1 + 2 * (k : ℝ)) * ‖M.observe s‖
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]

def physicalOpNorm (dt : ℝ) (k : ℕ) : ℝ := ‖(LinearMap.toContinuousLinearMap (M.physicalStep dt ^ k))‖

theorem critical_opNorm_bounds {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) (k : ℕ) :
    2 * (k : ℝ) ≤ M.physicalOpNorm dt k ∧ M.physicalOpNorm dt k ≤ 1 + 2 * (k : ℝ) := by
  constructor
  · let u := M.measured (M.topMode, 0)
    have hu : ‖u‖ ^ 2 = M.lambdaMax := by
      simpa [u] using M.physical_critical_growth h 0
    have hp := M.lambdaMax_pos_of_critical_or_over h.ge
    have hn : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
    apply le_of_mul_le_mul_right _ hn
    have hi : 2 * (k : ℝ) * ‖u‖ ≤ ‖(M.physicalStep dt ^ k) u‖ := by
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hu]
      have hq : ‖(M.physicalStep dt ^ k) u‖ ^ 2 =
          (1 + 4 * (k : ℝ) ^ 2) * M.lambdaMax := M.physical_critical_growth h k
      rw [hq]
      linarith
    exact hi.trans ((LinearMap.toContinuousLinearMap (M.physicalStep dt ^ k)).le_opNorm u)
  · exact (LinearMap.toContinuousLinearMap (M.physicalStep dt ^ k)).opNorm_le_bound
      (by positivity) (fun u => M.physical_linear_upper h.le u k)

theorem critical_opNorm_slope {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) :
    Tendsto (fun k : ℕ => M.physicalOpNorm dt k / k) atTop (nhds 2) := by
  have ht : Tendsto (fun k : ℕ => 2 + 1 / (k : ℝ)) atTop (nhds 2) := by
    have hdiv : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using hdiv.const_add 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr (M.critical_opNorm_bounds h k).1
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hp : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', add_comm]
    exact (M.critical_opNorm_bounds h k).2

end Medium
end SeedCore.V5.B5CFL
