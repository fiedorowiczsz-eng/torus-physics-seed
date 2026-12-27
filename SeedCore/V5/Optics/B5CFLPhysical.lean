import SeedCore.V5.Optics.B5CFLSharp
import SeedCore.V5.Optics.B5CFLZero
import Mathlib.LinearAlgebra.Isomorphisms

/-!
Rzeczywista przestrzeń obserwabli (E, flux A) z normą ℓ² energii.
Obraz odwzorowania obserwacji jest izomorficzny z ilorazem po niewidocznych
potencjałach. Operator na obrazie otrzymujemy przez zejście kroku SEED na
iloraz. Nie narzucamy niezależności współrzędnych strumieni magnetycznych.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice

abbrev Observables (n : Fin 3 → ℕ) :=
  EuclideanSpace ℝ ((Fin 3 × Sites n) ⊕ (Fin 3 × Fin 3 × Sites n))

namespace Medium

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

/-- Wagi E i strumieni są dokładnie tymi z energii SEED. -/
def observe : State n →ₗ[ℝ] Observables n where
  toFun s := WithLp.toLp 2 <| Sum.elim (M.weight s.2)
    (fun p => Real.sqrt ((1 / 2 : ℝ) / M.np p.1 p.2.1 p.2.2) * flux s.1 p.1 p.2.1 p.2.2)
  map_add' s t := by
    ext i
    rcases i with ⟨a, x⟩ | ⟨a, b, x⟩
    · simp [PiLp.add_apply]
    · simp [flux]
      ring
  map_smul' c s := by
    ext i
    rcases i with ⟨a, x⟩ | ⟨a, b, x⟩
    · simp [PiLp.smul_apply]
    · simp [flux]
      ring

theorem observe_norm_sq (s : State n) :
    ‖M.observe s‖ ^ 2 = 2 * opticalEnergy M.ne M.np s.1 s.2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, M.energy_eq, mul_div_cancel₀ _ (by norm_num)]
  change (∑ i, (M.weight s.2 i) ^ 2) +
    (∑ p : Fin 3 × Fin 3 × Sites n,
      (Real.sqrt ((1 / 2 : ℝ) / M.np p.1 p.2.1 p.2.2) * flux s.1 p.1 p.2.1 p.2.2) ^ 2) = _
  rw [← EuclideanSpace.real_norm_sq_eq, M.norm_weight_sq, add_right_inj,
    Fintype.sum_prod_type, stiffness, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (M.face_pos a b x).le)]
  ring

theorem observe_zero_iff (s : State n) :
    M.observe s = 0 ↔ s.2 = 0 ∧ M.K s.1 = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, observe_norm_sq, energy_eq,
    mul_div_cancel₀ _ (by norm_num), ← M.norm_weight_sq, K_zero_iff,
    ← M.stiffness_zero_iff]
  constructor
  · intro h
    have hm := sq_nonneg ‖M.weight s.2‖
    have hs := M.stiffness_nonneg s.1
    have hz : ‖M.weight s.2‖ ^ 2 = 0 := by linarith
    have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    exact ⟨M.weight.injective (h0.trans (map_zero M.weight).symm), by linarith⟩
  · rintro ⟨h, hz⟩
    simp [h, hz]

theorem observe_eq_iff (s t : State n) :
    M.observe s = M.observe t ↔ s.2 = t.2 ∧ ∀ a b x, flux s.1 a b x = flux t.1 a b x := by
  rw [← sub_eq_zero, ← map_sub, observe_zero_iff, Prod.snd_sub, Prod.fst_sub, sub_eq_zero,
    K_zero_iff]
  have he (a b : Fin 3) (x : Sites n) :
      flux (s.1 - t.1) a b x = flux s.1 a b x - flux t.1 a b x := by
    simp only [flux, Pi.sub_apply]
    ring
  simp only [he, sub_eq_zero]

theorem invisible_fixed (dt : ℝ) {s : State n} (hs : M.observe s = 0) : M.yee dt s = s := by
  obtain ⟨he, ha⟩ := (M.observe_zero_iff s).mp hs
  rw [yee_apply, step_eq]
  simp only [he, smul_zero, sub_zero, ha, add_zero]
  exact Prod.ext rfl he.symm

theorem observe_ker_invariant (dt : ℝ) :
    LinearMap.ker M.observe ≤ (LinearMap.ker M.observe).comap (M.yee dt) := by
  intro s hs
  change M.observe (M.yee dt s) = 0
  rw [M.invisible_fixed dt (s := s) hs]
  exact hs

def measured (s : State n) : LinearMap.range M.observe := M.observe.rangeRestrict s

theorem measured_surjective : Function.Surjective M.measured := by
  rintro ⟨_, s, rfl⟩
  exact ⟨s, rfl⟩

theorem measured_norm_sq (s : State n) :
    ‖M.measured s‖ ^ 2 = 2 * opticalEnergy M.ne M.np s.1 s.2 :=
  M.observe_norm_sq s

/-- Krok na polach. Pierwsze twierdzenie o izomorfizmie utożsamia obraz
obserwacji z ilorazem po parach (A,0) o zerowym strumieniu. -/
def physicalStep (dt : ℝ) : Module.End ℝ (LinearMap.range M.observe) :=
  M.observe.quotKerEquivRange.conj
    ((LinearMap.ker M.observe).mapQ (LinearMap.ker M.observe)
      (M.yee dt) (M.observe_ker_invariant dt))

theorem physical_step (dt : ℝ) (s : State n) :
    M.physicalStep dt (M.measured s) = M.measured (opticalYeeStep dt M.ne M.np s) := by
  have he : M.observe.quotKerEquivRange.symm (M.measured s) = (LinearMap.ker M.observe).mkQ s :=
    M.observe.quotKerEquivRange.symm_apply_apply ((LinearMap.ker M.observe).mkQ s)
  rw [physicalStep, LinearEquiv.conj_apply_apply, he]
  rfl

theorem physical_power (dt : ℝ) (s : State n) (k : ℕ) :
    (M.physicalStep dt ^ k) (M.measured s) =
      M.measured ((opticalYeeStep dt M.ne M.np)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, physical_step, Function.iterate_succ_apply']

/-- Dokładny zakres ograniczoności potęg w normie ℓ² ważonych pól. -/
theorem physical_power_bounded_iff (dt : ℝ) :
    (∃ C > (0 : ℝ), ∀ (u : LinearMap.range M.observe) (k : ℕ),
      ‖(M.physicalStep dt ^ k) u‖ ≤ C * ‖u‖) ↔ dt ^ 2 * M.lambdaMax < 4 := by
  rw [← M.energy_stable_iff]
  constructor
  · rintro ⟨C, hc, h⟩
    refine ⟨C ^ 2, pow_pos hc 2, fun s k => ?_⟩
    have hs := pow_le_pow_left₀ (norm_nonneg _) (h (M.measured s) k) 2
    rw [M.physical_power, M.measured_norm_sq, mul_pow, M.measured_norm_sq] at hs
    dsimp only
    linarith only [hs]
  · rintro ⟨C, hc, h⟩
    refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hc, fun u k => ?_⟩
    obtain ⟨s, rfl⟩ := M.measured_surjective u
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _)),
      M.physical_power, M.measured_norm_sq, mul_pow, M.measured_norm_sq, Real.sq_sqrt hc.le]
    linarith only [h s k]

theorem physical_critical_growth {dt : ℝ} (hc : dt ^ 2 * M.lambdaMax = 4) (k : ℕ) :
    ‖(M.physicalStep dt ^ k) (M.measured (M.topMode, 0))‖ ^ 2 =
      (1 + 4 * (k : ℝ) ^ 2) * M.lambdaMax := by
  rw [physical_power, measured_norm_sq, M.critical_energy M.K_topMode hc, topMode_mass]
  ring

end Medium
end SeedCore.V5.B5CFL
