import SeedCore.V5.Optics.B5CFLYee
import SeedCore.V5.Optics.B5CFLNorm

/-!
Jordan przy t = dt² μ = 4. Wejście (P,0) daje dokładnie liniowy wzrost
składowej elektrycznej, bez udziału modów zerowych i przy zerowym ładunku.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants
open SeedCore.L5_OpticalStabilityAndRemainder
open Filter Matrix

theorem first_column (A : Mat₂) : A *ᵥ ![1, 0] = ![A 0 0, A 1 0] := by
  funext i
  change (∑ j : Fin 2, A i j * ![1, 0] j) = _
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp

namespace Medium

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

theorem gauss_iter (dt : ℝ) (s : State n) (k : ℕ) (x : Sites n) :
    opticalGauss M.ne ((opticalYeeStep dt M.ne M.np)^[k] s).2 x =
      opticalGauss M.ne s.2 x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', opticalYeeStep_gauss_exact dt
      (fun a y => (M.edge_pos a y).ne') M.face_symm, ih]

/-- Właściwa przestrzeń własna przy −1 nie zawiera składowej potencjału. -/
theorem step_neg_iff (dt : ℝ) (s : State n) :
    opticalYeeStep dt M.ne M.np s = -s ↔
      s.1 = 0 ∧ dt ^ 2 • M.K s.2 = (4 : ℝ) • s.2 := by
  rw [step_eq, Prod.ext_iff]
  simp only [Prod.fst_neg, Prod.snd_neg]
  constructor
  · rintro ⟨hA, hE⟩
    rw [hE, smul_neg, sub_neg_eq_add, sub_add_cancel] at hA
    have hz : s.1 = 0 := by
      funext a x
      have h := congrFun (congrFun hA a) x
      simp only [Pi.neg_apply] at h
      change s.1 a x = 0
      linarith
    refine ⟨hz, ?_⟩
    rw [hz, zero_sub, map_neg, map_smul] at hE
    funext a x
    have h := congrFun (congrFun hE a) x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination -2 * h
  · rintro ⟨hA, hK⟩
    have hE : s.2 + dt • M.K (s.1 - (dt / 2) • s.2) = -s.2 := by
      rw [hA, zero_sub, map_neg, map_smul]
      funext a x
      have h := congrFun (congrFun hK a) x
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      linear_combination -(1 / 2 : ℝ) * h
    exact ⟨by rw [hE, hA, smul_neg, sub_neg_eq_add, sub_add_cancel, neg_zero], hE⟩

/-- Łańcuch Jordana w rzeczywistej przestrzeni stanu. Drugim wektorem jest (P,0). -/
theorem critical_chain {dt μ : ℝ} {P : LinkArray n} (hp : P ≠ 0)
    (h : M.K P = μ • P) (hc : dt ^ 2 * μ = 4) :
    let v : State n := (0, (dt * μ) • P)
    let w : State n := (P, 0)
    v ≠ 0 ∧ opticalYeeStep dt M.ne M.np v = -v ∧
      opticalYeeStep dt M.ne M.np w = -w + v ∧
      LinearIndependent ℝ ![v, w] := by
  intro v w
  have hv : (dt * μ) • P ≠ 0 := smul_ne_zero (critical_nonzero hc).2.2 hp
  refine ⟨fun hz => hv (congrArg Prod.snd hz), ?_, ?_, ?_⟩
  · rw [step_neg_iff]
    refine ⟨rfl, ?_⟩
    change dt ^ 2 • M.K ((dt * μ) • P) = (4 : ℝ) • (dt * μ) • P
    rw [map_smul, h, smul_comm (dt ^ 2), smul_smul (dt ^ 2), hc, smul_comm]
  · have hs := M.step_insert dt h ![1, 0]
    rw [modal_critical hc, first_column] at hs
    simpa [v, w, insertMode] using hs
  · rw [Fintype.linearIndependent_iff]
    intro c he i
    rw [Fin.sum_univ_two] at he
    have h0 := congrArg Prod.snd he
    have h1 := congrArg Prod.fst he
    change c 0 • ((dt * μ) • P) + c 1 • (0 : LinkArray n) = 0 at h0
    change c 0 • (0 : LinkArray n) + c 1 • P = 0 at h1
    rw [smul_zero, add_zero] at h0
    rw [smul_zero, zero_add] at h1
    fin_cases i
    · exact (smul_eq_zero_iff_left hv).mp h0
    · exact (smul_eq_zero_iff_left hp).mp h1

theorem critical_iter {dt μ : ℝ} {P : LinkArray n}
    (h : M.K P = μ • P) (hc : dt ^ 2 * μ = 4) (k : ℕ) :
    (opticalYeeStep dt M.ne M.np)^[k] (P, 0) =
      ((-1 : ℝ) ^ k • P, ((-1 : ℝ) ^ k * (-(k : ℝ) * (dt * μ))) • P) := by
  have hi := M.iterate_insert dt h ![1, 0] k
  rw [critical_power hc, first_column] at hi
  simpa [insertMode] using hi

theorem critical_electric_L2 {dt μ : ℝ} {P : LinkArray n}
    (h : M.K P = μ • P) (hc : dt ^ 2 * μ = 4) (k : ℕ) :
    linkL2 ((opticalYeeStep dt M.ne M.np)^[k] (P, 0)).2 =
      (k : ℝ) * (|dt * μ| * linkL2 P) := by
  rw [M.critical_iter h hc, linkL2_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k), mul_assoc]

theorem critical_state_L2_sq {dt μ : ℝ} {P : LinkArray n}
    (h : M.K P = μ • P) (hc : dt ^ 2 * μ = 4) (k : ℕ) :
    stateL2 ((opticalYeeStep dt M.ne M.np)^[k] (P, 0)) ^ 2 =
      linkL2 P ^ 2 + ((k : ℝ) * (|dt * μ| * linkL2 P)) ^ 2 := by
  rw [stateL2_sq, M.critical_electric_L2 h hc, M.critical_iter h hc]
  simp [linkL2_smul, abs_pow]

theorem critical_escape {dt μ : ℝ} {P : LinkArray n} (hp : P ≠ 0)
    (h : M.K P = μ • P) (hc : dt ^ 2 * μ = 4) :
    Tendsto (fun k : ℕ => stateL2 ((opticalYeeStep dt M.ne M.np)^[k] (P, 0))) atTop atTop := by
  have hs : 0 < |dt * μ| * linkL2 P :=
    mul_pos (abs_pos.mpr (critical_nonzero hc).2.2) (linkL2_pos hp)
  refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ) * (|dt * μ| * linkL2 P))
    (fun k => ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const hs)
  rw [← M.critical_electric_L2 h hc k]
  exact second_le_stateL2 _

/-- Stosunek pełnej normy do liczby kroków ma tę samą granicę co składowa E. -/
theorem critical_slope {dt μ : ℝ} {P : LinkArray n}
    (h : M.K P = μ • P) (hc : dt ^ 2 * μ = 4) :
    Tendsto (fun k : ℕ => stateL2 ((opticalYeeStep dt M.ne M.np)^[k] (P, 0)) / (k : ℝ))
      atTop (nhds (|dt * μ| * linkL2 P)) := by
  let c := |dt * μ| * linkL2 P
  have hn : 0 ≤ c := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have ht : Tendsto (fun k : ℕ => Real.sqrt ((linkL2 P / (k : ℝ)) ^ 2 + c ^ 2))
      atTop (nhds c) := by
    have hdiv : Tendsto (fun k : ℕ => linkL2 P / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim := ((hdiv.pow 2).add_const (c ^ 2)).sqrt
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_sq hn] at hlim
    exact hlim
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 ≤ stateL2 ((opticalYeeStep dt M.ne M.np)^[k] (P, 0)) := norm_nonneg _
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg hs hk'.le)]
  conv_rhs => rw [div_pow, M.critical_state_L2_sq h hc]
  change (linkL2 P / (k : ℝ)) ^ 2 + c ^ 2 =
    (linkL2 P ^ 2 + ((k : ℝ) * c) ^ 2) / (k : ℝ) ^ 2
  field_simp

theorem critical_energy {dt μ : ℝ} {P : LinkArray n}
    (h : M.K P = μ • P) (hc : dt ^ 2 * μ = 4) (k : ℕ) :
    let s := (opticalYeeStep dt M.ne M.np)^[k] (P, 0)
    opticalEnergy M.ne M.np s.1 s.2 =
      (1 + 4 * (k : ℝ) ^ 2) * (μ * M.mass P / 2) := by
  dsimp only
  rw [M.critical_iter h hc, M.energy_eq, M.mass_smul, M.stiffness_smul, M.stiffness_of_eigen h]
  have hs : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, hs]
  linear_combination (k : ℝ) ^ 2 * μ * M.mass P / 2 * hc

theorem critical_shadow {dt μ : ℝ} {P : LinkArray n}
    (h : M.K P = μ • P) (hc : dt ^ 2 * μ = 4) (k : ℕ) :
    let s := (opticalYeeStep dt M.ne M.np)^[k] (P, 0)
    shadowEnergy dt M.ne M.np s.1 s.2 = μ * M.mass P / 2 ∧
    shadowEnergy dt M.ne M.np 0 P = 0 := by
  dsimp only
  rw [shadowEnergy_iter_exact dt (fun a x => (M.edge_pos a x).ne') M.face_symm]
  have hm : M.mass 0 = 0 := by simp [mass]
  have hz : M.stiffness 0 = 0 := by simp [stiffness, flux]
  rw [M.shadow_eq, M.shadow_eq, hm, hz, M.stiffness_of_eigen h]
  constructor
  · ring
  · linear_combination -M.mass P / 8 * hc

end Medium
end SeedCore.V5.B5CFL
