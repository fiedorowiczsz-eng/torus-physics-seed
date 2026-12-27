import SeedCore.V5.Green.B8Potential
import SeedCore.V5.Green.B8SpinEnergy

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

abbrev Initial := DiracSpinor × EM
abbrev Observed := DiracSpinor × Pol × EM

def observe (p : Y) (u : Initial) : Observed := (u.1,u.2.1,transport p u.2)

def exactState (m : ℝ) (k : K) (u : Initial) (s : ℝ) : Initial :=
  (flow (dGen m (freq k)) s u.1,flow (mGen (freq k)) s u.2)

def gridState (m r : ℝ) (N : ℕ) (k : K) (u : Initial) (t : ℝ) (n : ℕ) : Initial :=
  ((dStep m r N k t)^[n] u.1, (mStep (sim N k) t)^[n] (average N k u.2))

def exactAt (m : ℝ) (k : K) (u : Initial) (s : ℝ) :=
  observe (freq k) (exactState m k u s)

def gridAt (m r : ℝ) (N : ℕ) (k : K) (u : Initial) (t : ℝ) (n : ℕ) :=
  observe (sim N k) (gridState m r N k u t n)

def factor (c : ℝ) := 2 + Real.sqrt (6/(1-3*c^2))
def mass (c : ℝ) (k : K) (u : Initial) := factor c * ‖observe (freq k) u‖

variable {N n : ℕ} {c t T : ℝ}

theorem factor_two (c : ℝ) : 2 ≤ factor c := le_add_of_nonneg_right (Real.sqrt_nonneg _)
theorem mass_nonneg (c : ℝ) (k : K) (u : Initial) : 0 ≤ mass c k u :=
  mul_nonneg (le_trans (by norm_num) (factor_two _)) (norm_nonneg _)

theorem mass_base (c : ℝ) (k : K) (u : Initial) : ‖observe (freq k) u‖ ≤ mass c k u :=
  le_mul_of_one_le_left (norm_nonneg _) (le_trans (by norm_num) (factor_two _))

theorem mass_spin (c : ℝ) (k : K) (u : Initial) : 2 * ‖u.1‖ ≤ mass c k u :=
  mul_le_mul (factor_two _) (norm_fst_le (observe (freq k) u)) (norm_nonneg _)
    (le_trans (by norm_num) (factor_two _))

theorem mass_a (c : ℝ) (k : K) (u : Initial) : ‖u.2.1‖ ≤ mass c k u :=
  (norm_fst_le (observe (freq k) u).2).trans
    ((norm_snd_le (observe (freq k) u)).trans (mass_base _ _ _))

theorem mass_eb (c : ℝ) (k : K) (u : Initial) : ‖transport (freq k) u.2‖ ≤ mass c k u :=
  (norm_snd_le (observe (freq k) u).2).trans
    ((norm_snd_le (observe (freq k) u)).trans (mass_base _ _ _))

theorem mass_budget (hc : 3*c^2 < 1) (k : K) (u : Initial) :
    budget c k u.2 ≤ mass c k u := by
  refine (budget_bound hc k u.2).trans ?_
  exact mul_le_mul (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
    ((norm_snd_le (observe (freq k) u).2).trans (norm_snd_le _)) (norm_nonneg _)
    (le_trans (by norm_num) (factor_two _))

theorem spin_grid (m r c t : ℝ) (N : ℕ) (k : K) (u : Initial) (i : ℕ) :
    ‖(gridAt m r N k u t i).1‖ ≤ mass c k u :=
  (spin_bound (spin_power _ _ _ _ _ _ _)).trans (mass_spin _ _ _)

theorem em_grid (h : CFL c N t) (m r : ℝ) (k : K) (u : Initial) (i : ℕ) :
    ‖(gridAt m r N k u t i).2.2‖ ≤ mass c k u :=
  (stable_norm h k u.2 i).trans (mass_budget h.2.1 _ _)

theorem em_exact (hc : 3*c^2 < 1) (m : ℝ) (k : K) (u : Initial) (s : ℝ) :
    ‖(exactAt m k u s).2.2‖ ≤ mass c k u :=
  (limit_stable hc k u.2 s).trans (mass_budget hc _ _)

theorem state_bound {k : K} {u : Initial} {z : Observed} (hc : 3*c^2 < 1) (ht : 0 ≤ T)
    (hs : ‖z.1‖ ≤ mass c k u) (ha : ‖z.2.1‖ ≤ ‖u.2.1‖ + T * budget c k u.2)
    (he : ‖z.2.2‖ ≤ mass c k u) : ‖z‖ ≤ (1+T) * mass c k u := by
  have hh : mass c k u ≤ (1+T) * mass c k u :=
    le_mul_of_one_le_left (mass_nonneg _ _ _) (le_add_of_nonneg_right ht)
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le (hs.trans hh) (max_le (ha.trans ?_) (he.trans hh))
  rw [add_mul,one_mul]
  exact add_le_add (mass_a _ _ _) (mul_le_mul_of_nonneg_left (mass_budget hc _ _) ht)

theorem grid_bound (h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T) (m r : ℝ) (k : K) (u : Initial) :
    ‖gridAt m r N k u t n‖ ≤ (1+T)*mass c k u :=
  state_bound h.2.1 ((abs_nonneg _).trans (clock hn)) (spin_grid _ _ _ _ _ _ _ _)
    (potential_grid h k u.2 hn) (em_grid h _ _ _ _ _)

theorem exact_bound (hc : 3*c^2 < 1) (ht : |t| ≤ T) (m : ℝ) (k : K) (u : Initial) :
    ‖exactAt m k u t‖ ≤ (1+T)*mass c k u :=
  state_bound hc ((abs_nonneg _).trans ht)
    ((spin_bound (dirac_norm _ _ _ _)).trans (mass_spin _ _ _))
    (potential_limit hc k u.2 ht) (em_exact hc m k u t)

end SeedCore.V5.B8Energy
