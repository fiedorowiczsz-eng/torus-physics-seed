import SeedCore.V5.Unification.UniData
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

variable {ι : Type} {n : Fin 3 → ℕ}

theorem phase_affine (q : ℝ) (U : Links n) (A D : LinkArray n) (a : Fin 3) (x : Sites n)
    (s : ℝ) :
    parallelLink q U (A + s • D) a x =
      turn 1 ((-q * D a x) * s) * parallelLink q U A a x := by
  rw [parallelLink, parallelLink, turn_one, Matrix.smul_mul, one_mul, smul_smul]
  simp only [gridLink, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← phase_neg]
  rw [← fourierPhase_eq, show -(q * (A a x + s * D a x)) =
    (-q * D a x * s) + -(q * A a x) by ring]
  simp only [fourierPhase,Complex.ofReal_add,add_mul,Complex.exp_add]

variable [∀ a, NeZero (n a)]

theorem bond_A_deriv (r q : ℝ) (U : Links n) (X : DoubletField n) (A D : LinkArray n)
    (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun s : ℝ => (bondAt r (parallelLink q U (A + s • D)) X a x).re)
      (-(D a x * (q * jrNumberCurrent r (parallelLink q U A) X a x))) 0 := by
  let V := parallelLink q U A
  let k := -q * D a x
  have ht : HasDerivAt
      (fun t => (jrBond r a (turn 1 t * V a x) (X x) (X (after a x))).re)
      (jrCurrent 1 r V X a x) (k * 0) := by
    rw [mul_zero, jrCurrent_eval]
    exact jrBond_turn_deriv 1 r a (V a x) (X x) (X (after a x))
  simp only [bondAt, phase_affine]
  refine (ht.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul k)).congr_deriv ?_
  unfold jrNumberCurrent
  dsimp only [V,k]
  ring

theorem matter_A_deriv (d : Model ι) (w : Config n ι) (i : ι) (D : LinkArray n) :
    HasDerivAt (fun s : ℝ => matterTerm d (w.1,w.2.1 + s • D,w.2.2) i)
      (-(∑ a, ∑ x, D a x * (d.Q i * jrNumberCurrent d.c.r
          (linksAt d w i) (w.2.2 i) a x))) 0 := by
  let C := ∑ x, (jrInner (w.2.2 i x)
    (onsiteY d.mode (d.y i) (w.1.2 x) (w.2.2 i x))).re
  have he (A : LinkArray n) : matterTerm d (w.1,A,w.2.2) i =
      jrEnergy d.c.m d.c.r 0 (parallelLink (d.Q i) w.1.1 A) (asMatrices w.1.2) (w.2.2 i) + C := by
    simp only [matterTerm,spinH,op,Pi.add_apply, jrInner_add, Complex.add_re,
      Finset.sum_add_distrib, linksAt, jrEnergy, C]
  simp only [he,jrEnergy_decomp, ← Finset.sum_neg_distrib]
  exact ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      bond_A_deriv d.c.r (d.Q i) w.1.1 (w.2.2 i) w.2.1 D a x).const_add _).add_const C

variable [Fintype ι]

theorem abelian_work (d : Model ι) (w : Config n ι) (D : LinkArray n) :
    HasDerivAt (fun s : ℝ => vEnergy d (w.1,w.2.1 + s • D,w.2.2))
      (-(∑ a, ∑ x, D a x * currentR d w a x)) 0 := by
  have hv := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    matter_A_deriv d w i D).const_mul d.weight).const_add (bosonic d.c (bare w))
  refine hv.congr_deriv ?_
  simp only [Finset.sum_neg_distrib, mul_neg, currentR]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

end SeedCore.V5.Product
