import SeedCore.V5.Green.B8Transport
import Mathlib.Analysis.ODE.ExistUnique

/-!
Physical oscillator selected by the transverse component of variant B.
The matrix coefficients are derived from the split step; the reference
oscillation is derived from the flow, independently.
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

theorem oscillator (G : EM →L[ℂ] EM) (v : EM) (s w : ℝ) (hw : 0 < w)
    (hs : G (G v) = (-(w^2)) • v) :
    flow G s v = Real.cos (w*s) • v + Real.sin (w*s) • (w⁻¹ • G v) := by
  let f : ℝ → EM := fun t => Real.cos (w*t) • v + Real.sin (w*t) • (w⁻¹ • G v)
  have fd (t : ℝ) : HasDerivAt f (G (f t)) t := by
    have d := (hasDerivAt_id' t).const_mul w
    refine ((d.cos.smul_const v).add (d.sin.smul_const (w⁻¹ • G v))).congr_deriv ?_
    dsimp only [f,id_eq]
    have sm (a : ℝ) (x : EM) : G (a • x) = a • G x := (G.restrictScalars ℝ).map_smul a x
    rw [map_add,sm,sm,sm,hs,add_comm]
    simp only [smul_smul]
    congr 1 <;> congr 1 <;> field_simp
  have h := ODE_solution_unique_univ (s := fun _ => Set.univ)
    (v := fun _ => G) (f := fun t => flow G t v) (g := f) (t₀ := 0)
    (fun _ => G.lipschitzWith.lipschitzOnWith)
    (fun t => ⟨flow_deriv G t v, trivial⟩) (fun t => ⟨fd t, trivial⟩)
    (by simp [f])
  exact congrFun h s

theorem transverse_curl {p : Y} (hp : ∀ a, a ≠ 0 → p a = 0) (u : Pol)
    (a : Fin 3) (ha : a ≠ 0) :
    curlSq p u a = p 0 ^ 2 • u a := by
  rw [curlSq,Finset.sum_eq_single 0]
  · rw [hp a ha,Complex.ofReal_zero,zero_mul,sub_zero,Complex.real_smul,Complex.ofReal_pow]
    ring
  · intro b _ h
    rw [hp b h,Complex.ofReal_zero,zero_mul]
  · simp

theorem maximal {p : Y} (hp : ∀ a, a ≠ 0 → p a = 0) (u : Pol) (h : u 0 = 0) :
    curlSq p u = (p 0 ^ 2) • u := by
  funext a
  by_cases ha : a = 0
  · rw [ha,curlSq,Pi.smul_apply,h,smul_zero]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b = 0
    · rw [hb,h,mul_zero,sub_self,mul_zero]
    · rw [hp _ hb,Complex.ofReal_zero,zero_mul]
  · exact transverse_curl hp u _ ha

theorem transverse_formula {p : Y} (hp : ∀ a, a ≠ 0 → p a = 0) (h : 0 < p 0) (c s : ℝ) :
    (flow (mGen p) s (amps c 0)).1 1 = (Real.cos (p 0*s) : ℂ) := by
  have ha := maximal hp (amps c 0).1 (by simp [amps])
  have he := maximal hp (amps c 0).2 (by simp [amps])
  have hv : curlSq p (-(amps c 0).2) = -curlSq p (amps c 0).2 := by
    simp [← rotor_square]
  have hw : mGen p (mGen p (amps c 0)) = (-(p 0^2)) • (amps c 0) := by
    apply Prod.ext
    · change -curlSq p (amps c 0).1 = (-(p 0^2)) • (amps c 0).1
      rw [ha,neg_smul]
    · change curlSq p (-(amps c 0).2) = (-(p 0^2)) • (amps c 0).2
      rw [hv,he,neg_smul]
  rw [oscillator _ _ _ _ h hw]
  simp [mGen_apply,mRhs,amps,Complex.real_smul]

theorem longitudinal_formula {p : Y} (b : Fin 3) (hp : ∀ a, a ≠ b → p a = 0)
    (c s : ℝ) :
    (flow (mGen p) s (amps c b.succ)).1 = (amps c b.succ).1 - s • (amps c b.succ).2 := by
  let v := amps c b.succ
  let G := mGen p
  have ha : v.1 = 0 := by simp [v,amps]
  have he : rotor p v.2 = 0 := supported_on_axis p _ b hp
    (fun a h => by simp [v,amps,Ne.symm h])
  have hs : G (G v) = 0 := by
    apply Prod.ext
    · change -curlSq p v.1 = 0
      simp [← rotor_square,ha]
    · change curlSq p (-v.2) = 0
      simp [← rotor_square,he]
  have hu (z : ℝ) : HasDerivAt (fun t => flow G t v - t • G v) 0 z := by
    refine ((flow_deriv G z v).sub ((hasDerivAt_id' z).smul_const (G v))).congr_deriv ?_
    rw [one_smul,← flow_map,flow_of_kernel G _ hs,sub_self]
  have hh := is_const_of_deriv_eq_zero (fun z => (hu z).differentiableAt)
    (fun z => (hu z).deriv) s 0
  simp only [flow_zero,zero_smul,sub_zero] at hh
  have h := sub_eq_iff_eq_add.mp hh
  change (flow G s v).1 = v.1 - s • v.2
  rw [h]
  change v.1 + s • (-v.2) = _
  rw [smul_neg,sub_eq_add_neg]

theorem second_step {p : Y} (hp : ∀ a, a ≠ 0 → p a = 0) (t : ℝ) (v : EM) :
    (mStep p t (mStep p t v)).1 1 + v.1 1 =
      (2*(1 - (p 0 * t)^2/2)) • (mStep p t v).1 1 := by
  have h (u : Pol) := transverse_curl hp u 1 (by decide)
  simp only [mStep,mE,mHalf,Pi.sub_apply,Pi.smul_apply,h,Pi.add_apply]
  module

theorem cos_recurrence (θ : ℝ) (k : ℕ) :
    Real.cos ((k+2:ℝ)*θ) + Real.cos (k*θ) = 2*Real.cos θ * Real.cos ((k+1:ℝ)*θ) := by
  have hu : (k+2:ℝ)*θ = ((k+1:ℝ)*θ)+θ := by ring
  conv => lhs; rhs; arg 1; rw [show (k:ℝ)*θ = (k+1:ℝ)*θ-θ by ring]
  rw [hu,Real.cos_add,Real.cos_sub]
  ring

theorem yee_formula {p : Y} (hp : ∀ a, a ≠ 0 → p a = 0) (c t θ : ℝ)
    (ht : Real.cos θ = 1 - (p 0 * t)^2/2) (k : ℕ) :
    ((mStep p t)^[k] (amps c 0)).1 1 = (Real.cos (k*θ) : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [amps]
  | one =>
    rw [Function.iterate_one,Nat.cast_one,one_mul,ht]
    have h (u : Pol) := transverse_curl hp u 1 (by decide)
    simp only [mStep,mE,mHalf,Pi.sub_apply,Pi.smul_apply,h,Pi.add_apply]
    norm_num [amps,Complex.real_smul]
    ring
  | more k h₀ h₁ =>
    rw [Function.iterate_succ_apply'] at h₁
    apply add_right_cancel (b := ((mStep p t)^[k] (amps c 0)).1 1)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',second_step hp,
      h₀,h₁,← ht,Complex.real_smul,← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    exact congrArg Complex.ofReal (cos_recurrence θ k).symm

end Oscillator
end SeedCore.V5.B8Time
