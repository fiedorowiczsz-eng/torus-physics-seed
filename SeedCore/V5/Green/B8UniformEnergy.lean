import SeedCore.V5.Green.B8Sampling
import SeedCore.V5.Green.B8FieldEnergy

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

/-!
The CFL condition is used once for all frequencies at once, with
no loss of powers of the mesh width in this stability estimate.
-/

theorem wave_bound (N : ℕ) (k : K) (t : ℝ) :
    (t/2)^2 * waveSq (sim N k) ≤ 3 * (t/meshH N)^2 := by
  have hh := hpos N
  have h (a : Fin 3) : (t/2)^2 * (sim N k a)^2 ≤ (t/meshH N)^2 := by
    rw [sim,← mul_pow,show t/2 * (2 * Real.sin (angle N k a / 2) / meshH N) =
      t/meshH N * Real.sin (angle N k a/2) by ring,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)
  rw [waveSq,Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2]

variable {c t : ℝ} {N : ℕ}

theorem field_nonneg (p : Y) (v : EM) : 0 ≤ field p v :=
  (sq_nonneg _).trans (ebNorm_bounds (transport p v)).1

theorem upper (p : Y) (t : ℝ) (v : EM) : shadow p t v ≤ field p v :=
  sub_le_self _ (mul_nonneg (sq_nonneg _) (power_nonneg _))

theorem lower (h : CFL c N t) (k : K) (v : EM) :
    (1-3*c^2) * field (sim N k) v ≤ shadow (sim N k) t v := by
  have he : power v.2 ≤ field (sim N k) v :=
    le_add_of_nonneg_right (power_nonneg (rotor (sim N k) v.1))
  rw [shadow,sub_mul,one_mul]
  apply sub_le_sub_left
  calc
    _ ≤ (t/2)^2 * (waveSq (sim N k) * power v.2) :=
      mul_le_mul_of_nonneg_left (cross_bound _ _) (sq_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul ((wave_bound _ _ _).trans h.lattice.1) he
      (power_nonneg _) (by positivity)

theorem face_power (N : ℕ) (k : K) (v : Pol) : power (face N k v) ≤ power v :=
  Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (face_le N k v a) 2

theorem average_field (N : ℕ) (k : K) (v : EM) :
    field (sim N k) (average N k v) ≤ field (freq k) v := by
  rw [field,field,average_transport]
  exact add_le_add (face_power N k v.2) (face_power N k (rotor (freq k) v.1))

theorem shadow_iterate (p : Y) (t : ℝ) (v : EM) (n : ℕ) :
    shadow p t ((mStep p t)^[n] v) = shadow p t v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',shadow_preserved,ih]

theorem stable (h : CFL c N t) (k : K) (v : EM) (n : ℕ) :
    field (sim N k) ((mStep (sim N k) t)^[n] (average N k v)) ≤
      field (freq k) v / (1-3*c^2) := by
  rw [le_div_iff₀ (sub_pos.mpr h.2.1),mul_comm]
  refine (lower h _ _).trans ?_
  rw [shadow_iterate]
  exact (upper _ _ _).trans (average_field _ _ _)

def budget (c : ℝ) (k : K) (v : EM) := Real.sqrt (field (freq k) v / (1-3*c^2))

theorem stable_norm (h : CFL c N t) (k : K) (v : EM) (n : ℕ) :
    ‖transport (sim N k) ((mStep (sim N k) t)^[n] (average N k v))‖ ≤ budget c k v :=
  Real.le_sqrt_of_sq_le ((ebNorm_bounds _).1.trans (stable h k v n))

theorem limit_stable (hc : 3*c^2 < 1) (k : K) (v : EM) (s : ℝ) :
    ‖transport (freq k) (flow (mGen (freq k)) s v)‖ ≤ budget c k v := by
  refine Real.le_sqrt_of_sq_le ((ebNorm_bounds _).1.trans ?_)
  rw [field_flow,field_isometry]
  exact le_div_self (field_nonneg _ _) (sub_pos.mpr hc) (sub_le_self _ (by positivity))

end SeedCore.V5.B8Energy
