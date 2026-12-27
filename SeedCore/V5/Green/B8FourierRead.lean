import SeedCore.V5.Green.B8Projected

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
Extract the actual Fourier data from a single grid. Orthogonality
comes from the finite torus. Real links are sampled at edge centers.
-/
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_zero)

variable {N : ℕ}

def dft {E : Type} [AddCommGroup E] [Module ℂ E] (N : ℕ) (k : K) (f : X N → E) :=
  ((Fintype.card (X N) : ℂ)⁻¹) • (∑ x, star (phase k (physCoord N x)) • f x)

theorem orthogonal (i j : Index N) :
    (∑ x : X N, star (phase i.val (physCoord N x)) * phase j.val (physCoord N x)) =
    if j = i then (Fintype.card (X N) : ℂ) else 0 := by
  have he (x : X N) :
      star (phase i.val (physCoord N x)) * phase j.val (physCoord N x) =
        B8Green.phase (j.val-i.val) (B8Green.node N x) := by
    rw [mul_comm,B8Green.phase_sub]
    rfl
  simp_rw [he]
  split
  next h =>
    subst j
    simp [B8Green.phase,B8Green.momentum,rot_zero]
  next h =>
    apply B8Green.grid_phase_sum_zero
    rw [B8Green.residue_sub,sub_ne_zero]
    exact fun ht => h (injection j i ht)

theorem extract {E : Type} [AddCommGroup E] [Module ℂ E] (i : Index N)
    (u : Index N → E) :
    dft N i.val (fun x => ∑ j : Index N, phase j.val (physCoord N x) • u j) = u i := by
  have hn : (Fintype.card (X N) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold dft
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,← Finset.mul_sum,orthogonal]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte,inv_mul_cancel₀ hn,one_smul]
  · intro j _ hj
    rw [ite_eq_right hj,mul_zero,zero_smul]
  · simp

def opp (N : ℕ) : Index N ≃ Index N where
  toFun i := ⟨-i.val,(mem_neg _ _).mpr i.property⟩
  invFun i := ⟨-i.val,(mem_neg _ _).mpr i.property⟩
  left_inv i := Subtype.ext (neg_neg i.val)
  right_inv i := Subtype.ext (neg_neg i.val)

theorem phase_opposite (k : K) (y : Y) : phase (-k) y = star (phase k y) := by
  have he := B8Green.phase_sub 0 k y
  rw [zero_sub,show B8Green.phase 0 y = 1 by
    simp [B8Green.phase,B8Green.momentum,rot_zero],one_mul] at he
  exact he

theorem real_expansion (v : K → Pol) (h : ∀ k, v (-k) = star (v k)) (y : Y)
    (a : Fin 3) :
    (sumLink (Subtype.val : Index N → K) (fun j => v j.val) a y : ℂ) =
    ∑ j : Index N, phase j.val y * v j.val a := by
  let z (j : Index N) := phase j.val y * v j.val a
  have he (j : Index N) : z (opp N j) = star (z j) := by
    change phase (-j.val) y * v (-j.val) a = _
    unfold z
    rw [phase_opposite,h,Pi.star_apply,star_mul,mul_comm]
  have hs : star (∑ i, z i) = ∑ i, z i := by
    rw [star_sum]
    simp_rw [← he]
    exact Equiv.sum_comp (opp N) z
  have hr : sumLink (Subtype.val : Index N → K) (fun j => v j.val) a y = (∑ i, z i).re := by
    rw [sumLink,Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (mul_comm _ _)
  rw [hr]
  exact Complex.conj_eq_iff_re.mp hs

def linkRead (N : ℕ) (k : K) (a : Fin 3) (f : X N → ℝ) :=
  star (rot (angle N k a / 2)) * dft N k (fun x => (f x : ℂ))

theorem link_extract (i : Index N) (v : K → Pol) (h : ∀ k, v (-k) = star (v k)) (a : Fin 3) :
    linkRead N i.val a (fun x =>
      across N (Subtype.val : Index N → K) (fun j => v j.val) (physCoord N x) a) = v i.val a := by
  have he (x : X N) :
      (across N (Subtype.val : Index N → K) (fun j => v j.val) (physCoord N x) a : ℂ) =
      ∑ j : Index N, phase j.val (physCoord N x) • (rot (angle N j.val a / 2) * v j.val a) := by
    rw [across,real_expansion _ h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [phase_mid,smul_eq_mul]
    ring
  unfold linkRead
  simp_rw [he]
  rw [extract i (fun j => rot (angle N j.val a / 2) * v j.val a),← mul_assoc,rot_star_mul_self,one_mul]

end SeedCore.V5.B8Energy
