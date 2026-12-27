import SeedCore.V5.Optics.B5CFLGrowth

/-!
Ścisłe progi na dowolnej skończonej kracie. Ograniczoność wszystkich
trajektorii energii fizycznej jest tu równoważna jednostajnemu oszacowaniu
przez energię początkową i ścisłej nierówności spektralnej.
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

theorem shadow_bounds (dt : ℝ) (A E : LinkArray n) :
    (1 - dt ^ 2 * M.lambdaMax / 4) * opticalEnergy M.ne M.np A E ≤
      shadowEnergy dt M.ne M.np A E ∧
    shadowEnergy dt M.ne M.np A E ≤ opticalEnergy M.ne M.np A E := by
  have hw : (Real.sqrt M.lambdaMax * dt / 2) ^ 2 = dt ^ 2 * M.lambdaMax / 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt M.lambdaMax_nonneg]
    ring
  rw [← hw]
  apply shadowEnergy_coercive_of_spectral_bound dt (Real.sqrt M.lambdaMax)
    (fun a x => (M.edge_pos a x).le) (fun a b x => (M.face_pos a b x).le)
  rw [Real.sq_sqrt M.lambdaMax_nonneg]
  exact M.rayleigh_bound E

theorem top_shadow (dt : ℝ) :
    shadowEnergy dt M.ne M.np 0 M.topMode = (1 - dt ^ 2 * M.lambdaMax / 4) / 2 ∧
    opticalEnergy M.ne M.np 0 M.topMode = 1 / 2 := by
  have hz : M.stiffness 0 = 0 := by simp [stiffness, flux]
  rw [M.shadow_eq, M.energy_eq, topMode_mass, topMode_stiffness, hz]
  constructor <;> ring

/-- Ograniczenie dolne jest optymalne, również powyżej granicy. -/
theorem shadow_lower_iff (dt c : ℝ) :
    (∀ A E, c * opticalEnergy M.ne M.np A E ≤ shadowEnergy dt M.ne M.np A E) ↔
      c ≤ 1 - dt ^ 2 * M.lambdaMax / 4 := by
  constructor
  · intro h
    have hh := h 0 M.topMode
    rw [(M.top_shadow dt).1, (M.top_shadow dt).2] at hh
    linarith
  · intro hc A E
    have hn := opticalEnergy_nonneg (fun a x => (M.edge_pos a x).le)
      (fun a b x => (M.face_pos a b x).le) A E
    exact le_trans (mul_le_mul_of_nonneg_right hc hn) (M.shadow_bounds dt A E).1

theorem shadow_nonneg_iff (dt : ℝ) :
    (∀ A E, 0 ≤ shadowEnergy dt M.ne M.np A E) ↔ dt ^ 2 * M.lambdaMax ≤ 4 := by
  have h := M.shadow_lower_iff dt 0
  simp only [zero_mul] at h
  rw [h]
  constructor <;> intro H <;> linarith

theorem shadow_coercive_iff (dt : ℝ) :
    (∃ c > (0 : ℝ), ∀ A E, c * opticalEnergy M.ne M.np A E ≤
      shadowEnergy dt M.ne M.np A E) ↔ dt ^ 2 * M.lambdaMax < 4 := by
  constructor
  · rintro ⟨c, hc, h⟩
    linarith [(M.shadow_lower_iff dt c).mp h]
  · intro h
    exact ⟨1 - dt ^ 2 * M.lambdaMax / 4, by linarith, fun A E => (M.shadow_bounds dt A E).1⟩

theorem subcritical_energy {dt : ℝ} (h : dt ^ 2 * M.lambdaMax < 4) (s : State n) (k : ℕ) :
    let sk := (opticalYeeStep dt M.ne M.np)^[k] s
    opticalEnergy M.ne M.np sk.1 sk.2 ≤
      opticalEnergy M.ne M.np s.1 s.2 / (1 - dt ^ 2 * M.lambdaMax / 4) := by
  intro sk
  rw [le_div_iff₀ (by linarith : 0 < 1 - dt ^ 2 * M.lambdaMax / 4), mul_comm]
  apply le_trans (M.shadow_bounds dt sk.1 sk.2).1
  apply le_trans _ (M.shadow_bounds dt s.1 s.2).2
  exact le_of_eq (shadowEnergy_iter_exact dt (fun a x => (M.edge_pos a x).ne') M.face_symm s k)

theorem critical_energy_escape {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) :
    Tendsto (fun k : ℕ =>
      let sk := (opticalYeeStep dt M.ne M.np)^[k] (M.topMode, 0)
      opticalEnergy M.ne M.np sk.1 sk.2) atTop atTop := by
  have hp := M.lambdaMax_pos_of_critical_or_over h.ge
  refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ) * (M.lambdaMax / 2))
    (fun k => ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  rw [M.critical_energy M.K_topMode h, topMode_mass, mul_one]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((k : ℝ) - 1)]) (by positivity)

/-- Powyżej progu i na samym progu istnieje uciekający stan w sektorze Gaussa. -/
theorem unstable_of_not_subcritical {dt : ℝ} (h : 4 ≤ dt ^ 2 * M.lambdaMax) :
    ∃ s : State n, (∀ x, opticalGauss M.ne s.2 x = 0) ∧
      0 < opticalEnergy M.ne M.np s.1 s.2 ∧
      Tendsto (fun k : ℕ => stateL2 ((opticalYeeStep dt M.ne M.np)^[k] s)) atTop atTop ∧
      Tendsto (fun k : ℕ =>
        let sk := (opticalYeeStep dt M.ne M.np)^[k] s
        opticalEnergy M.ne M.np sk.1 sk.2) atTop atTop := by
  rcases h.eq_or_lt with he | ho
  · refine ⟨(M.topMode, 0), ?_, ?_, M.critical_escape M.topMode_ne_zero M.K_topMode he.symm,
      M.critical_energy_escape he.symm⟩
    · intro x
      simp [opticalGauss, divergence, diff]
    · have hp := M.lambdaMax_pos_of_critical_or_over h
      rw [energy_eq]
      change 0 < (M.mass 0 + M.stiffness M.topMode) / 2
      rw [topMode_stiffness]
      have hm : M.mass 0 = 0 := by simp [mass]
      rw [hm, zero_add]
      exact half_pos hp
  · exact ⟨M.growingState dt, M.growing_gauss ho 0, M.growing_energy_pos ho,
      M.growing_escape ho, M.growing_energy_escape ho⟩

/-- Kontrola energii, naturalnie niewrażliwa na dodanie potencjału z jądra. -/
def EnergyStable (dt : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ (s : State n) (k : ℕ),
    let sk := (opticalYeeStep dt M.ne M.np)^[k] s
    opticalEnergy M.ne M.np sk.1 sk.2 ≤ C * opticalEnergy M.ne M.np s.1 s.2

theorem energy_stable_iff (dt : ℝ) : M.EnergyStable dt ↔ dt ^ 2 * M.lambdaMax < 4 := by
  constructor
  · rintro ⟨C, _, hC⟩
    by_contra! h
    obtain ⟨s, _, _, _, he⟩ := M.unstable_of_not_subcritical h
    obtain ⟨k, hk⟩ := (he.eventually (eventually_gt_atTop (C * opticalEnergy M.ne M.np s.1 s.2))).exists
    exact (not_lt.mpr (hC s k)) hk
  · intro h
    have hp : 0 < 1 - dt ^ 2 * M.lambdaMax / 4 := by linarith
    refine ⟨(1 - dt ^ 2 * M.lambdaMax / 4)⁻¹, inv_pos.mpr hp, fun s k => ?_⟩
    simpa only [div_eq_inv_mul] using M.subcritical_energy h s k

theorem gauss_orbits_bounded_iff (dt : ℝ) :
    (∀ s : State n, (∀ x, opticalGauss M.ne s.2 x = 0) → ∃ C : ℝ, ∀ k : ℕ,
      let sk := (opticalYeeStep dt M.ne M.np)^[k] s
      opticalEnergy M.ne M.np sk.1 sk.2 ≤ C) ↔ dt ^ 2 * M.lambdaMax < 4 := by
  constructor
  · intro hb
    by_contra! h
    obtain ⟨s, hg, _, _, he⟩ := M.unstable_of_not_subcritical h
    obtain ⟨C, hC⟩ := hb s hg
    obtain ⟨k, hk⟩ := (he.eventually (eventually_gt_atTop C)).exists
    exact (not_lt.mpr (hC k)) hk
  · intro h s _
    exact ⟨_, M.subcritical_energy h s⟩

/-- Przekroczenie progu można wykazać jednym polem próbnym bez wyznaczania widma. -/
theorem over_iff_trial (dt : ℝ) :
    4 < dt ^ 2 * M.lambdaMax ↔
      ∃ P : LinkArray n, 4 * M.mass P < dt ^ 2 * M.stiffness P := by
  constructor
  · intro h
    exact ⟨M.topMode, by rwa [topMode_mass, topMode_stiffness, mul_one]⟩
  · rintro ⟨P, hp⟩
    by_contra! h
    have hm : 0 ≤ M.mass P := by rw [← M.norm_weight_sq]; exact sq_nonneg _
    refine hp.not_ge ((mul_le_mul_of_nonneg_left (M.rayleigh_bound P) (sq_nonneg dt)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hm

end Medium
end SeedCore.V5.B5CFL
