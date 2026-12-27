import SeedCore.V5.Optics.B5CFLSpectrum
import SeedCore.V5.Optics.B5CFLJordan

/-!
Maksymalny mod rosnący w materiale o dowolnych dodatnich wagach.
Wektor powstaje z bazy operatora ważonego, a nie z hipotezy o znanym modzie.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

namespace Medium

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open Filter

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

def growingRatio (dt : ℝ) : ℝ :=
  -(dt * M.lambdaMax) / Real.sqrt ((dt ^ 2 * M.lambdaMax / 2 - 1) ^ 2 - 1)

def growingState (dt : ℝ) : State n := (M.topMode, M.growingRatio dt • M.topMode)

theorem growingState_ne_zero (dt : ℝ) : M.growingState dt ≠ 0 :=
  fun h => M.topMode_ne_zero (congrArg Prod.fst h)

theorem lambdaMax_pos_of_critical_or_over {dt : ℝ} (h : 4 ≤ dt ^ 2 * M.lambdaMax) :
    0 < M.lambdaMax := by
  by_contra! hz
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg dt) hz]

theorem over_iff_div {dt : ℝ} (hd : dt ≠ 0) :
    4 < dt ^ 2 * M.lambdaMax ↔ 4 / dt ^ 2 < M.lambdaMax := by
  rw [div_lt_iff₀ (sq_pos_of_ne_zero hd), mul_comm M.lambdaMax]

theorem growing_gauss {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) (k : ℕ) (x : Sites n) :
    opticalGauss M.ne ((opticalYeeStep dt M.ne M.np)^[k] (M.growingState dt)).2 x = 0 := by
  rw [M.gauss_iter]
  apply M.gauss_of_eigen (M.lambdaMax_pos_of_critical_or_over h.le).ne'
  change M.K (M.growingRatio dt • M.topMode) = M.lambdaMax • (M.growingRatio dt • M.topMode)
  rw [map_smul, K_topMode, smul_comm]

/-- Mnożnik −ρ dla tego właśnie stanu SEED, ze ścisłym ρ > 1. -/
theorem growing_step {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) :
    1 < growth (dt ^ 2 * M.lambdaMax) ∧
    opticalYeeStep dt M.ne M.np (M.growingState dt) =
      -growth (dt ^ 2 * M.lambdaMax) • M.growingState dt := by
  have he : ∀ a x, (M.ne a x)⁻¹ * opticalCurlB M.np M.topMode a x = M.lambdaMax * M.topMode a x :=
    fun a x => congrFun (congrFun M.K_topMode a) x
  have ho : 4 < M.lambdaMax * dt ^ 2 := by rw [mul_comm]; exact h
  have hs := opticalYeeStep_eigenmode_unstable_one_step dt M.lambdaMax M.ne M.np M.topMode he ho
  rw [mul_comm M.lambdaMax (dt ^ 2)] at hs
  exact hs

theorem growing_iter {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) (k : ℕ) :
    (opticalYeeStep dt M.ne M.np)^[k] (M.growingState dt) =
      (-growth (dt ^ 2 * M.lambdaMax)) ^ k • M.growingState dt := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← yee_apply, map_smul, yee_apply,
      (M.growing_step h).2, smul_smul, pow_succ (-growth (dt ^ 2 * M.lambdaMax)) k]

theorem growing_L2 {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) (k : ℕ) :
    stateL2 ((opticalYeeStep dt M.ne M.np)^[k] (M.growingState dt)) =
      growth (dt ^ 2 * M.lambdaMax) ^ k * stateL2 (M.growingState dt) := by
  rw [M.growing_iter h, stateL2_smul, abs_pow, abs_neg, abs_of_pos (zero_lt_one.trans (growth_gt_one h))]

theorem growing_escape {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) :
    Tendsto (fun k : ℕ => stateL2 ((opticalYeeStep dt M.ne M.np)^[k] (M.growingState dt)))
      atTop atTop := by
  simp_rw [M.growing_L2 h]
  exact (tendsto_pow_atTop_atTop_of_one_lt (growth_gt_one h)).atTop_mul_const
    (stateL2_pos (M.growingState_ne_zero dt))

theorem growing_energy_pos {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) :
    0 < opticalEnergy M.ne M.np (M.growingState dt).1 (M.growingState dt).2 := by
  rw [M.energy_eq]
  change 0 < (M.mass (M.growingRatio dt • M.topMode) + M.stiffness M.topMode) / 2
  rw [mass_smul, topMode_mass, topMode_stiffness]
  linarith [M.lambdaMax_pos_of_critical_or_over h.le, sq_nonneg (M.growingRatio dt)]

theorem growing_energy {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) (k : ℕ) :
    let s := (opticalYeeStep dt M.ne M.np)^[k] (M.growingState dt)
    opticalEnergy M.ne M.np s.1 s.2 =
      (growth (dt ^ 2 * M.lambdaMax) ^ 2) ^ k *
        opticalEnergy M.ne M.np (M.growingState dt).1 (M.growingState dt).2 := by
  dsimp only
  rw [M.growing_iter h, Prod.smul_fst, Prod.smul_snd, M.energy_eq, M.energy_eq,
    M.mass_smul, M.stiffness_smul, ← pow_mul, mul_comm k 2, pow_mul, neg_sq]
  ring

theorem growing_energy_escape {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) :
    Tendsto (fun k : ℕ =>
      let s := (opticalYeeStep dt M.ne M.np)^[k] (M.growingState dt)
      opticalEnergy M.ne M.np s.1 s.2) atTop atTop := by
  have hg : 1 < growth (dt ^ 2 * M.lambdaMax) ^ 2 := by nlinarith [growth_gt_one h]
  simp_rw [M.growing_energy h]
  exact (tendsto_pow_atTop_atTop_of_one_lt hg).atTop_mul_const (M.growing_energy_pos h)

/-- Niezmiennik kwadratowy znika na wektorze rosnącym. -/
theorem growing_shadow_zero {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) :
    shadowEnergy dt M.ne M.np (M.growingState dt).1 (M.growingState dt).2 = 0 := by
  have hs := opticalYeeStep_shadowEnergy_exact dt (fun a x => (M.edge_pos a x).ne')
    M.face_symm (M.growingState dt)
  rw [(M.growing_step h).2, Prod.smul_fst, Prod.smul_snd,
    M.shadow_eq, M.shadow_eq, M.mass_smul, M.stiffness_smul, M.stiffness_smul, neg_sq] at hs
  have hm : (growth (dt ^ 2 * M.lambdaMax) ^ 2 - 1) *
      shadowEnergy dt M.ne M.np (M.growingState dt).1 (M.growingState dt).2 = 0 := by
    rw [M.shadow_eq]
    linear_combination hs
  exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt (by nlinarith [growth_gt_one h]))

/-- Wersja z hipotezą 4/dt² < λmax i jawnym świadkiem o dodatniej energii. -/
theorem inhomogeneous_instability {dt : ℝ} (hd : dt ≠ 0) (h : 4 / dt ^ 2 < M.lambdaMax) :
    ∃ (s : State n) (ρ : ℝ), 1 < ρ ∧ s ≠ 0 ∧
      (∀ x, opticalGauss M.ne s.2 x = 0) ∧ 0 < opticalEnergy M.ne M.np s.1 s.2 ∧
      (∀ k : ℕ, (opticalYeeStep dt M.ne M.np)^[k] s = (-ρ) ^ k • s) ∧
      (∀ k : ℕ, stateL2 ((opticalYeeStep dt M.ne M.np)^[k] s) = ρ ^ k * stateL2 s) ∧
      Tendsto (fun k : ℕ => stateL2 ((opticalYeeStep dt M.ne M.np)^[k] s)) atTop atTop ∧
      Tendsto (fun k : ℕ =>
        let sk := (opticalYeeStep dt M.ne M.np)^[k] s
        opticalEnergy M.ne M.np sk.1 sk.2) atTop atTop := by
  have ho := (M.over_iff_div hd).mpr h
  exact ⟨M.growingState dt, growth (dt ^ 2 * M.lambdaMax), growth_gt_one ho,
    M.growingState_ne_zero dt, M.growing_gauss ho 0, M.growing_energy_pos ho,
    M.growing_iter ho, M.growing_L2 ho, M.growing_escape ho, M.growing_energy_escape ho⟩

/-- Odwrotny kierunek nie zakłada pochodzenia wektora od wybranego modu:
każdy rzeczywisty mnożnik o module większym od jedności wymusza przekroczenie. -/
theorem exponential_mode_iff (dt : ℝ) :
    (∃ (s : State n) (r : ℝ), s ≠ 0 ∧ 1 < |r| ∧ opticalYeeStep dt M.ne M.np s = r • s) ↔
      4 < dt ^ 2 * M.lambdaMax := by
  constructor
  · rintro ⟨s, r, hs, hr, he⟩
    by_contra! h
    have hv : Module.End.HasEigenvector (M.yee dt) r s :=
      ⟨Module.End.mem_eigenspace_iff.mpr he, hs⟩
    have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
      (Module.End.hasEigenvalue_of_hasEigenvector hv)
    have hc : (r : ℂ) ∈ spectrum ℂ ((M.yee dt).baseChange ℂ) := by
      rw [← Module.End.hasEigenvalue_iff_mem_spectrum,
        Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange]
      exact Polynomial.IsRoot.map (algebraMap ℝ ℂ) hroot
    have hn := M.yee_unit_spectrum h hc
    rw [Complex.norm_real, Real.norm_eq_abs] at hn
    exact hr.ne hn.symm
  · intro h
    exact ⟨M.growingState dt, -growth (dt ^ 2 * M.lambdaMax), M.growingState_ne_zero dt,
      by rw [abs_neg, abs_of_pos (zero_lt_one.trans (growth_gt_one h))]; exact growth_gt_one h,
      (M.growing_step h).2⟩

end Medium
end SeedCore.V5.B5CFL
