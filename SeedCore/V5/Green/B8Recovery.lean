import SeedCore.V5.Green.B8RealData
import SeedCore.V5.Green.B8FourierRead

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
The readout uses just one real electromagnetic grid. It needs no knowledge
of its initial coefficients. The last component of the result is B/i,
so multiplying it by i gives the physical curl in Fourier convention.
-/

def coefficients (N : ℕ) (s : State (uniformDims N)) (k : K) : Initial :=
  (dft N k (fun x => (readState N s x).1),
    (fun a => linkRead N k a (fun x => (readState N s x).2.1 a)),
    (fun a => linkRead N k a (fun x => (readState N s x).2.2 a)))

def recover (N : ℕ) (s : State (uniformDims N)) (k : K) : Observed :=
  if k ∈ band N then observe (sim N k) (coefficients N s k) else 0

theorem coefficients_synthesis {w : Data3} (hw : RealData w) (N : ℕ) (i : Index N) :
    coefficients N (synthesis N w) i.val = w i.val := by
  have ha (k : K) : (w (-k)).2.1 = star (w k).2.1 := by rw [hw k]; rfl
  have he (k : K) : (w (-k)).2.2 = star (w k).2.2 := by rw [hw k]; rfl
  simp only [coefficients,synthesis,read_pack]
  exact Prod.ext (extract i (fun j => (w j.val).1))
    (Prod.ext (funext (link_extract i (fun k => (w k).2.1) ha))
      (funext (link_extract i (fun k => (w k).2.2) he)))

theorem recovery {w : Data3} (hw : RealData w) (m r : ℝ) (N : ℕ) (t : ℝ) (n : ℕ) :
    recover N (scheme m r N w t n) = approx m r N w t n := by
  funext k
  rw [recover,approx,evolve]
  by_cases hk : k ∈ band N
  · rw [ite_eq_left hk,ite_eq_left hk]
    exact congrArg (observe (sim N k))
      (coefficients_synthesis (real_grid hw m r N t n) N ⟨k,hk⟩)
  rw [ite_eq_right hk,ite_eq_right hk]

def Transverse (w : Data3) := ∀ k, longitudinal (freq k) (w k).2.2 = 0

theorem gauss {w : Data3} (hw : Transverse w) (m r : ℝ) (N : ℕ) (t : ℝ)
    (n : ℕ) (bg : X N → ℝ) :
    let z := scheme m r N w t n
    gaussDW 0 bg z.1 z.2.2 = 0 := by
  intro z
  refine ((invariants m r N t (start N w) n).2.2 bg).trans ?_
  funext x
  unfold Transverse at hw
  simp only [gaussDW,zero_mul,sub_zero,start,synthesis,pack,onLink_divergence,
    average,divergence_face,hw,mul_zero,Complex.zero_re,Finset.sum_const_zero,Pi.zero_apply]

theorem after_recovery {w : Data3} (hw : RealData w) (ht : Transverse w) (m r : ℝ)
    (N : ℕ) (t : ℝ) (n : ℕ) (k : K) :
    let f := recover N (scheme m r N w t n) k
    longitudinal (sim N k) f.2.2.1 = 0 ∧ longitudinal (sim N k) f.2.2.2 = 0 := by
  dsimp only
  rw [recovery hw,approx]
  split
  · exact ⟨by rw [electric_div,ht k,mul_zero],magnetic_div _ _⟩
  simp [longitudinal]

end SeedCore.V5.B8Energy
