import SeedCore.V5.Green.B8Oscillator
import SeedCore.V5.Green.B8Phase
import SeedCore.V5.Green.B8Longitudinal

/-!
The transverse component can be observed independently of the longitudinal
charge preparation. The latter cancels *identically* between the two schemes.
This detects the true finite-step phase even when the spatial error vanishes.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Filter Topology
open SeedCore.L6_VariantB.Fourier.VariantB

namespace Oscillator

def w (N : ℕ) := sim N (km 0) 0

theorem freq_limit : Tendsto w atTop (𝓝 (2*Real.pi)) := by
  have he : freq (km 0) 0 = 2*Real.pi := by simp [km,axis,freq]
  rw [← he]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (f := fun N => ‖w N - freq (km 0) 0‖) (fun _ => norm_nonneg _)
    (fun N => ?_) (show Tendsto (fun N => ‖freq (km 0)‖ ^ 3 / 24 * meshH N ^ 2)
      atTop (𝓝 0) from ?_)
  · rw [Real.norm_eq_abs]
    exact m_sim_sub N (km 0) 0
  · simpa only [mul_zero] using hlim_sq.const_mul (‖freq (km 0)‖ ^ 3 / 24)

theorem angle_eq {ω d : ℝ} (h : |ω * |d| / 2| ≤ 1) :
    Real.cos (Clock.angle ω |d|) = 1 - (ω*d)^2/2 := by
  have hs := Real.sin_arcsin (abs_le.mp h).1 (abs_le.mp h).2
  have hc := Real.sin_sq_add_cos_sq (Real.arcsin (ω * |d| / 2))
  rw [hs,div_pow,mul_pow,sq_abs] at hc
  rw [Clock.angle,Real.cos_two_mul]
  linarith

theorem longitudinal_eq (N : ℕ) (d : ℝ) (k : ℕ) (i : Fin 4) (hi : i ≠ 0) :
    fieldStep full N (emN N) d k i = full.fieldN N (emN N) (k*d) i := by
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ b =>
    let p := sim N (km b.succ)
    have hp (a : Fin 3) (ha : a ≠ b) : p a = 0 := by simp [p,sim,km,axis,freq,angle,ha]
    let v := amps (δ N) b.succ
    have h₀ : v.1 = 0 := by simp [v,amps]
    have hr : rotor p v.2 = 0 := supported_on_axis p _ b hp
      (fun a h => by simp [v,amps,Ne.symm h])
    have ha : curlSq p v.1 = 0 := by simp [← rotor_square,h₀]
    have he : curlSq p v.2 = 0 := by simp [← rotor_square,hr]
    change (mStep p d)^[k] v = flow (mGen p) (k*d) v
    rw [affine_kernel p _ ha he]
    apply Prod.ext
    · exact (longitudinal_formula b hp (δ N) (k*d)).symm
    · have hq : ebGen p (transport p v) = 0 := by
        rw [transport_apply,ebGen_apply]
        simp only [h₀,map_zero,hr,neg_zero]
        rfl
      have hh := field_flow p v (k*d)
      rw [flow_of_kernel _ _ hq,transport_apply,transport_apply] at hh
      exact (Prod.mk.inj hh).1.symm

def offset (N : ℕ) (d : ℝ) (k : ℕ) :=
  Real.cos (k*Clock.angle (w N) |d|) - Real.cos (k*(w N*|d|))

theorem pure_residual (N : ℕ) (d : ℝ) (k : ℕ) (hw : 0 < w N) (hd : |w N * |d| / 2| ≤ 1)
    (y : Y) (hy : y 0 = 0) :
    let v := fieldStep full N (emN N) d k
    let u := full.fieldN N (emN N) (k*d)
    atLink (km 0) (v 0).1 1 y - atLink (km 0) (u 0).1 1 y = offset N d k := by
  have hp (a : Fin 3) (ha : a ≠ 0) : sim N (km 0) a = 0 := by simp [sim,km,axis,freq,angle,ha]
  have hφ : phase (km 0) y = 1 := by
    change phase (axis 0 1) y = 1
    rw [phase_axis,hy,mul_zero]
    simp [rot]
  have hx : Real.cos (w N*(k*d)) = Real.cos (k*(w N*|d|)) := by
    rw [mul_left_comm]
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,mul_neg,Real.cos_neg]
  dsimp only [atLink]
  rw [hφ,mul_one,mul_one]
  have hy₀ : (fieldStep full N (emN N) d k 0).1 1 = (Real.cos (k*Clock.angle (w N) |d|) : ℂ) :=
    yee_formula hp (δ N) d _ (angle_eq hd) k
  have hy₁ : (full.fieldN N (emN N) (k*d) 0).1 1 = (Real.cos (w N*(k*d)) : ℂ) :=
    transverse_formula hp hw (δ N) (k*d)
  rw [hy₀,hy₁,Complex.ofReal_re,Complex.ofReal_re,hx]
  rfl

theorem both_residuals (N : ℕ) (d : ℝ) (k : ℕ) (hw : 0 < w N) (hd : |w N * |d| / 2| ≤ 1) :
    let v := fun i => (fieldStep full N (emN N) d k i).1
    let u := fun i => (full.fieldN N (emN N) (k*d) i).1
    across N km v (physCoord N 0) 1 - across N km u (physCoord N 0) 1 = offset N d k ∧
    averaged N km v (physCoord N 0) 1 - averaged N km u (physCoord N 0) 1 = offset N d k := by
  have hy : physCoord N 0 0 = 0 := by simp [physCoord, uniformDims]
  have hm : mid N 1 (physCoord N 0) 0 = 0 := by simp [mid,hy]
  dsimp only
  constructor
  · rw [across,across,sumLink,sumLink,← Finset.sum_sub_distrib,Finset.sum_eq_single 0]
    · exact pure_residual N d k hw hd _ hm
    · intro i _ hi
      rw [longitudinal_eq _ _ _ i hi,sub_self]
    · simp
  · rw [averaged,averaged,← Finset.sum_sub_distrib,Finset.sum_eq_single 0]
    · rw [show angle N (km 0) 1 = 0 by simp [km,axis,freq,angle],zero_div,Real.cos_zero,
        one_mul,one_mul]
      exact pure_residual N d k hw hd _ hy
    · intro i _ hi
      rw [longitudinal_eq _ _ _ i hi,sub_self]
    · simp

theorem observable (m r : ℝ) (N : ℕ) (d : ℝ) (k : ℕ) (hw : 0 < w N) (hd : |w N * |d| / 2| ≤ 1)
    (center : Bool) :
    (Read center N (discrete full m r N (emN N) d k) 0).2.1 1 -
    (Read center N (full.lattice m r N (emN N) (k*d/meshH N)) 0).2.1 1 = offset N d k := by
  rw [intertwining,Data.lattice]
  cases center
  · rw [show Read false = readState from rfl, read_pack,read_grid]
    exact (both_residuals N d k hw hd).1
  · rw [show Read true = centeredRead from rfl,centered_pack,read_average]
    exact (both_residuals N d k hw hd).2

def Focused (m r : ℝ) (T t : ℕ → ℝ) (center : Bool) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k : ℕ, (k:ℝ) * |t N| ≤ T N →
    dist (Read center N (full.lattice m r N (emN N) (k*t N / meshH N)) 0).2
      (full.limit m (k*t N) (physCoord N 0)).2 < ε

theorem focused_raw (m r : ℝ) (T t : ℕ → ℝ)
    (h : Tendsto (fun N => T N*meshH N) atTop (𝓝 0)) :
    Focused m r T t false := by
  intro ε he
  obtain ⟨j,hj⟩ := full.growing m r emN (fun _ => C)
    ((eventually_ge_atTop 7).mono fun N hx => em_bound N hx) T h ε he
  filter_upwards [eventually_ge_atTop j] with N hN k hk
  have hh := hj N hN (k*t N) (clock hk) 0
  rw [Prod.dist_eq,max_lt_iff] at hh
  exact hh.2

theorem focused_centered (m r : ℝ) (T t : ℕ → ℝ)
    (h : Tendsto (fun N => T N*meshH N^2) atTop (𝓝 0)) :
    Focused m r T t true := by
  intro ε he
  obtain ⟨j,hj⟩ := full.growing_maxwell m r emN (fun _ => C)
    ((eventually_ge_atTop 7).mono fun N hx => em_bound N hx) T h ε he
  filter_upwards [eventually_ge_atTop j] with N hN k hk
  exact (hj N hN (k*t N) (clock hk) 0).2

theorem temporal_necessary (m r : ℝ) (T t : ℕ → ℝ) (center : Bool) (hT : ∀ N, 0 ≤ T N)
    (ht : ∀ N, 0 < |t N|) (hz : Tendsto (fun N => |t N|) atTop (𝓝 0))
    (hf : Focused m r T t center)
    (hw : TickWindow T t (Read center) (fullSteps m r t) (full.limit m)) :
    Tendsto (fun N => T N*t N^2) atTop (𝓝 0) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hdef := Clock.angle_defect freq_limit hp hz ht
  have hu : Tendsto (fun N => |w N * |t N| / 2|) atTop (𝓝 0) := by
    simpa using ((freq_limit.mul hz).div_const 2).abs
  suffices hh : Tendsto (fun N => T N*|t N| ^ 2) atTop (𝓝 0) by simpa only [sq_abs] using hh
  refine Clock.necessary freq_limit hp hz ht hT hdef (by positivity) ?_
  intro ε he
  filter_upwards [eventually_ge_atTop 2, freq_limit.eventually (lt_mem_nhds hp),
    hu.eventually (ge_mem_nhds zero_lt_one), hf _ (half_pos he), hw _ (half_pos he)]
    with N hN h₁ h₂ h₃ h₄ k hk
  have hs := h₄ k hk 0
  rw [full_eq m r t N hN,Prod.dist_eq,max_lt_iff] at hs
  have hl := (dist_triangle _ _ _).trans_lt
    ((add_lt_add hs.2 ((dist_comm _ _).trans_lt (h₃ k hk))).trans_eq (add_halves ε))
  rw [Prod.dist_eq,max_lt_iff] at hl
  have heq := (dist_pi_lt_iff he).mp hl.1 1
  rw [Real.dist_eq,observable m r N (t N) k h₁ h₂] at heq
  exact heq

end Oscillator
end SeedCore.V5.B8Time
