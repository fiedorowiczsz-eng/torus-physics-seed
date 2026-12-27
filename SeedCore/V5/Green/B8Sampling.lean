import SeedCore.V5.Green.B8Transport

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
Oriented edge and face averages at all frequencies. These Fourier multipliers
commute with the discrete curl and divergence, including singular sinc factors.
-/

def weight (N : ℕ) (k : K) (a : Fin 3) : ℝ := Real.sinc (angle N k a / 2)

def edge (N : ℕ) (k : K) (v : Pol) : Pol := fun a => weight N k a • v a

def face (N : ℕ) (k : K) (v : Pol) : Pol :=
  fun a => (weight N k (a+1) * weight N k (a+2)) • v a

def average (N : ℕ) (k : K) (u : EM) : EM := (edge N k u.1,face N k u.2)

theorem weight_le (N : ℕ) (k : K) (a : Fin 3) : |weight N k a| ≤ 1 :=
  Real.abs_sinc_le_one _

theorem rotor_edge (N : ℕ) (k : K) (v : Pol) :
    rotor (sim N k) (edge N k v) = face N k (rotor (freq k) v) := by
  funext a
  simp only [edge,face,rotor_apply,sim_sinc,weight,smul_sub,smul_smul]
  congr 2 <;> ring

theorem average_transport (N : ℕ) (k : K) (u : EM) :
    transport (sim N k) (average N k u) =
      (face N k u.2,face N k (rotor (freq k) u.1)) := by
  rw [transport_apply,average,rotor_edge]

theorem divergence_face (N : ℕ) (k : K) (v : Pol) :
    longitudinal (sim N k) (face N k v) =
    ((∏ a, weight N k a : ℝ) : ℂ) * longitudinal (freq k) v := by
  simp only [longitudinal,face,sim_sinc,weight,Complex.real_smul,Complex.ofReal_mul,
    Fin.prod_univ_three,Fin.sum_univ_three,Fin.add_def]
  norm_num
  ring

theorem edge_le (N : ℕ) (k : K) (v : Pol) (a : Fin 3) : ‖edge N k v a‖ ≤ ‖v a‖ := by
  rw [edge,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le _ _ _)

theorem face_le (N : ℕ) (k : K) (v : Pol) (a : Fin 3) : ‖face N k v a‖ ≤ ‖v a‖ := by
  rw [face,norm_smul,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (weight_le _ _ _)).trans (weight_le _ _ _))

theorem average_bound (N : ℕ) (k : K) (u : EM) : ‖average N k u‖ ≤ ‖u‖ := by
  rw [average, Prod.norm_def, Prod.norm_def]
  exact max_le_max ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    (edge_le _ _ _ a).trans (norm_le_pi_norm _ a))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    (face_le _ _ _ a).trans (norm_le_pi_norm _ a))

theorem weight_tends (k : K) (a : Fin 3) :
    Tendsto (fun N => weight N k a) atTop (𝓝 1) := by
  simpa only [zero_mul,zero_div,Real.sinc_zero,Function.comp_def,angle,weight] using
    (Real.continuous_sinc.tendsto _).comp ((hlim.mul_const (freq k a)).div_const 2)

theorem average_tends (k : K) (u : EM) :
    Tendsto (fun N => average N k u) atTop (𝓝 u) := by
  have he : Tendsto (fun N => edge N k u.1) atTop (𝓝 u.1) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    simpa only [edge,one_smul] using (weight_tends k a).smul_const (u.1 a)
  have hf : Tendsto (fun N => face N k u.2) atTop (𝓝 u.2) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    simpa only [face,mul_one,one_smul] using
      ((weight_tends k (a+1)).mul (weight_tends k (a+2))).smul_const (u.2 a)
  exact he.prodMk_nhds hf

end SeedCore.V5.B8Energy
