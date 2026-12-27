import SeedCore.V5.Optics.B5CFLSharp
import SeedCore.V5.Optics.B5CFLGrid

/-!
Powiązanie standardowego bloku Jordana, promienia spektralnego, energii
i geometrii siatki. Warunek z minimów materiałowych może być zachowawczy.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_SharpCFLAndFermatRay
open Filter Matrix

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

namespace Medium

variable (M : Medium n)

/-- Jedyny przypadek bez dodatniej częstości to torus jednowęzłowy. -/
theorem lambdaMax_zero_iff : M.lambdaMax = 0 ↔ ∀ b, n b = 1 := by
  constructor
  · intro h b
    by_contra hb
    have hpos := NeZero.ne (n b)
    have hlt : 1 < n b := by omega
    have h1 : (1 : Fin (n b)) ≠ 0 := by
      intro hz
      have hh := congrArg Fin.val hz
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hlt] at hh
      contradiction
    obtain ⟨a, ha⟩ := exists_ne b
    let P : LinkArray n := fun i x => if i = a ∧ x b = 0 then 1 else 0
    have hf : flux P a b 0 = 1 := by simp [flux, P, after, ha.symm, h1]
    have hz : M.stiffness P = 0 :=
      le_antisymm (by simpa only [h, zero_mul] using M.rayleigh_bound P) (M.stiffness_nonneg P)
    exact one_ne_zero (hf.symm.trans ((M.stiffness_zero_iff P).mp hz a b 0))
  · intro hn
    have he (b : Fin 3) (x : Sites n) : after b x = x := by
      funext a
      apply Fin.ext
      have hu := (after b x a).isLt
      have hv := (x a).isLt
      have h := hn a
      omega
    rw [← M.topMode_stiffness, stiffness_zero_iff]
    intro a b x
    rw [flux, he, he]
    ring

theorem energy_stable_dt_iff {dt : ℝ} (hp : 0 < M.lambdaMax) :
    M.EnergyStable dt ↔ |dt| < 2 / Real.sqrt M.lambdaMax := by
  rw [energy_stable_iff, lt_div_iff₀ (Real.sqrt_pos.mpr hp),
    ← sq_lt_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by norm_num),
    mul_pow, sq_abs, Real.sq_sqrt hp.le]
  norm_num

/-- Włożenie liniowe przeplatające dokładnie standardowy blok i krok SEED. -/
def HasJordan (dt : ℝ) : Prop :=
  ∃ J : (Fin 2 → ℝ) →ₗ[ℝ] State n, Function.Injective J ∧
    ∀ v, opticalYeeStep dt M.ne M.np (J v) = J (jordanNeg *ᵥ v)

theorem hasJordan_of_mode {dt μ : ℝ} {P : LinkArray n} (hp : P ≠ 0)
    (h : M.K P = μ • P) (hc : dt ^ 2 * μ = 4) : M.HasJordan dt := by
  obtain ⟨hu, hs⟩ := jordan_similar hc
  refine ⟨(insertMode P).comp (Matrix.toLin' (jordanChange dt μ)),
    (insertMode_injective hp).comp (mulVec_injective_of_isUnit hu), fun v => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
    M.step_insert dt h, mulVec_mulVec, mulVec_mulVec, hs]

theorem hasJordan_iff (dt : ℝ) :
    M.HasJordan dt ↔ ∃ i : ModeIndex n, dt ^ 2 * M.eigenvalue i = 4 := by
  constructor
  · rintro ⟨J, hj, hs⟩
    let v : Fin 2 → ℝ := ![1, 0]
    have hv : v ≠ 0 := by
      intro hz
      have hh := congrFun hz 0
      exact one_ne_zero hh
    have hm : jordanNeg *ᵥ v = -v := by
      unfold v
      rw [first_column]
      funext a
      fin_cases a <;> simp [jordanNeg]
    have h := hs v
    rw [hm, map_neg, step_neg_iff] at h
    obtain ⟨i, hi⟩ : ∃ i, M.coeff (J v).2 i ≠ 0 := by
      by_contra! hz
      apply hv
      apply hj
      rw [map_zero]
      exact Prod.ext h.1 (M.coeff.injective ((funext hz).trans (map_zero M.coeff).symm))
    have hh := congrArg (fun A => M.coeff A i) h.2
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, coeff_K] at hh
    exact ⟨i, mul_right_cancel₀ hi (by rw [mul_assoc]; exact hh)⟩
  · rintro ⟨i, hi⟩
    exact M.hasJordan_of_mode (M.mode_ne_zero i) (M.K_mode i) hi

/-- Wartości −1 w tym schemacie zawsze towarzyszy nietrywialny blok Jordana. -/
theorem neg_one_mem_iff_jordan (dt : ℝ) :
    (-1 : ℂ) ∈ spectrum ℂ ((M.yee dt).baseChange ℂ) ↔ M.HasJordan dt := by
  rw [yee_spectrum_iff, hasJordan_iff]
  apply exists_congr
  intro i
  constructor
  · intro h
    apply Complex.ofReal_injective
    push_cast at h ⊢
    linear_combination -h
  · intro h
    rw [h]
    norm_num

theorem hasJordan_iff_of_le {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4) :
    M.HasJordan dt ↔ dt ^ 2 * M.lambdaMax = 4 := by
  constructor
  · intro hj
    obtain ⟨i, hi⟩ := (M.hasJordan_iff dt).mp hj
    exact le_antisymm h (hi ▸ mul_le_mul_of_nonneg_left (M.eigenvalue_le_max i) (sq_nonneg dt))
  · exact M.hasJordan_of_mode M.topMode_ne_zero M.K_topMode

theorem critical_boundary {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) :
    M.HasJordan dt ∧ spectralRadius ℂ ((M.yee dt).baseChange ℂ) = 1 ∧
    ¬ M.EnergyStable dt ∧
    0 < |dt * M.lambdaMax| * linkL2 M.topMode ∧
    (∀ k : ℕ, linkL2 ((opticalYeeStep dt M.ne M.np)^[k] (M.topMode, 0)).2 =
      (k : ℝ) * (|dt * M.lambdaMax| * linkL2 M.topMode)) ∧
    Tendsto (fun k : ℕ => stateL2 ((opticalYeeStep dt M.ne M.np)^[k] (M.topMode, 0)))
      atTop atTop ∧
    Tendsto (fun k : ℕ =>
      let sk := (opticalYeeStep dt M.ne M.np)^[k] (M.topMode, 0)
      opticalEnergy M.ne M.np sk.1 sk.2) atTop atTop := by
  exact ⟨(M.hasJordan_iff_of_le h.le).mpr h, M.yee_radius_one h.le,
    fun hs => (lt_irrefl _) (h ▸ (M.energy_stable_iff dt).mp hs),
    mul_pos (abs_pos.mpr (critical_nonzero h).2.2) (linkL2_pos M.topMode_ne_zero),
    M.critical_electric_L2 M.K_topMode h, M.critical_escape M.topMode_ne_zero M.K_topMode h,
    M.critical_energy_escape h⟩

end Medium

theorem corner_critical {dt e p : ℝ} (he : 0 < e) (hp : 0 < p) (h : 3 * dt ^ 2 = e * p) :
    dt ^ 2 * (12 / (e * p)) = 4 := by
  rw [← mul_div_assoc, div_eq_iff (mul_pos he hp).ne']
  linarith

theorem corner_subcritical_iff {dt e p : ℝ} (he : 0 < e) (hp : 0 < p) :
    dt ^ 2 * (12 / (e * p)) < 4 ↔ 3 * dt ^ 2 < e * p := by
  rw [← mul_div_assoc, div_lt_iff₀ (mul_pos he hp)]
  constructor <;> intro h <;> linarith

theorem even_energy_iff (hEven : ∀ a, Even (n a)) (dt : ℝ)
    {e p : ℝ} (he : 0 < e) (hp : 0 < p) :
    (homogeneous n e p he hp).EnergyStable dt ↔ 3 * dt ^ 2 < e * p := by
  rw [Medium.energy_stable_iff, (homogeneous_top_iff n he hp).mpr hEven,
    corner_subcritical_iff he hp]

/-- Na granicy obliczonej z minimów promień jest zawsze jeden, lecz
obecność choć jednego nieparzystego boku daje ścisłą stabilność energii. -/
theorem homogeneous_boundary (n : Fin 3 → ℕ) [∀ a, NeZero (n a)]
    {dt e p : ℝ} (he : 0 < e) (hp : 0 < p) (h : 3 * dt ^ 2 = e * p) :
    let M := homogeneous n e p he hp
    spectralRadius ℂ ((M.yee dt).baseChange ℂ) = 1 ∧
      (M.HasJordan dt ↔ ∀ a, Even (n a)) ∧
      (M.EnergyStable dt ↔ ∃ a, Odd (n a)) := by
  intro M
  have hc := corner_critical he hp h
  have hm : dt ^ 2 * M.lambdaMax ≤ 4 := by
    rw [← hc]
    exact mul_le_mul_of_nonneg_left
      (M.lambdaMax_le_cap he hp (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)) (sq_nonneg _)
  have heq : dt ^ 2 * M.lambdaMax = 4 ↔ ∀ a, Even (n a) := by
    rw [← homogeneous_top_iff n he hp]
    exact ⟨fun ha => mul_left_cancel₀ (pow_ne_zero 2 (critical_nonzero hc).1) (ha.trans hc.symm),
      fun ha => (congrArg (dt ^ 2 * ·) ha).trans hc⟩
  refine ⟨M.yee_radius_one hm, (M.hasJordan_iff_of_le hm).trans heq, ?_⟩
  rw [M.energy_stable_iff, lt_iff_le_and_ne, and_iff_right hm, Ne, heq, not_forall]
  simp only [Nat.not_even_iff_odd]

/-- Świadek na polaryzacji szachownicowej SEED. -/
theorem checker_boundary (hEven : ∀ a, Even (n a))
    {dt e p : ℝ} (he : 0 < e) (hp : 0 < p) (h : 3 * dt ^ 2 = e * p) :
    let M := homogeneous n e p he hp
    let P := checkerField (n := n)
    let μ := 12 / (e * p)
    M.HasJordan dt ∧ spectralRadius ℂ ((M.yee dt).baseChange ℂ) = 1 ∧
    0 < |dt * μ| * linkL2 P ∧
    (∀ k : ℕ,
      let sk := (opticalYeeStep dt (fun _ _ => e) (fun _ _ _ => p))^[k] (P, 0)
      opticalGauss M.ne sk.2 = 0 ∧
      linkL2 sk.2 = (k : ℝ) * (|dt * μ| * linkL2 P) ∧
      opticalEnergy M.ne M.np sk.1 sk.2 = (1 + 4 * (k : ℝ) ^ 2) * (μ * M.mass P / 2)) ∧
    Tendsto (fun k : ℕ =>
      stateL2 ((opticalYeeStep dt (fun _ _ => e) (fun _ _ _ => p))^[k] (P, 0)) / (k : ℝ))
      atTop (nhds (|dt * μ| * linkL2 P)) ∧
    Tendsto (fun k : ℕ =>
      stateL2 ((opticalYeeStep dt (fun _ _ => e) (fun _ _ _ => p))^[k] (P, 0))) atTop atTop := by
  intro M P μ
  have hc := corner_critical he hp h
  have hn := checker_ne_zero n
  have hk := checker_K he hp hEven
  refine ⟨M.hasJordan_of_mode hn hk hc, (homogeneous_boundary n he hp h).1,
    mul_pos (abs_pos.mpr (critical_nonzero hc).2.2) (linkL2_pos hn), fun k => ?_,
    M.critical_slope hk hc, M.critical_escape hn hk hc⟩
  refine ⟨?_, M.critical_electric_L2 hk hc k, M.critical_energy hk hc k⟩
  funext x
  exact (M.gauss_iter dt (P, 0) k x).trans (by simp [opticalGauss, divergence, diff])

end SeedCore.V5.B5CFL
