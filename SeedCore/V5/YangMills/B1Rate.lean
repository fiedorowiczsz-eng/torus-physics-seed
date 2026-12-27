import SeedCore.V5.YangMills.B1Comparison

/-!
Comparison of actual directional derivatives. A curve of group elements
is enough in the link direction. For the Higgs variation the real line
is taken in the traceless Hermitian subspace used by the ODE.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Bridge

variable {n : Fin 3 → ℕ}

def replaceU (s : Phase n) (U : Links n) : Phase n :=
  ((U,s.1.2),s.2)

def replaceΦ (s : Phase n) (Φ : Scalar n) : Phase n :=
  ((s.1.1,Φ,s.1.2.2),s.2)

theorem left_tangent (s : Phase n) (K : Electric n) {γ : ℝ → Links n}
    (h : B1Restrict.LeftPath s.1.1 (unpack K) γ) :
    HasDerivAt (fun t => (replaceU s (γ t)).1) (-(tangent s.1 (K,0))) 0 := by
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro x
    have hh := mrate.mpr (h.2.2 a x)
    refine hh.congr_deriv ?_
    change Complex.I • ((K a x).val * s.1.1 a x) = -linkSpeed (s.1.1 a x) (K a x)
    rw [linkSpeed,neg_smul,neg_neg]
  · change HasDerivAt (fun _ : ℝ => s.1.2) (-(0,0)) 0
    change HasDerivAt (fun _ : ℝ => s.1.2) (-(0 : Scalar n × DoubletField n)) 0
    rw [neg_zero]
    exact hasDerivAt_const 0 _

theorem scalar_tangent (s : Phase n) (D : Scalar n) :
    HasDerivAt (fun t : ℝ => (replaceΦ s (s.1.2.1 + t • D)).1)
      (tangent s.1 (0,D)) 0 := by
  have he : tangent s.1 (0,D) = (0,D,0) := by
    simp [tangent_apply,linkSpeed]
    rfl
  rw [he]
  refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add s.1.2.1

theorem changed (Φ D : Scalar n) (t : ℝ) :
    asMatrices (Φ + t • D) = B1Restrict.changeHiggs (asMatrices Φ) (asMatrices D) t := by
  funext x
  simp only [asMatrices,Pi.add_apply,Pi.smul_apply,Submodule.coe_add,Submodule.coe_smul,
    B1Restrict.changeHiggs,Complex.coe_smul]

variable [∀ a, NeZero (n a)]

abbrev energy (c : Couplings) := B1Restrict.fullEnergy (n := n) c.lam c.v c.m c.r c.gY 1

theorem left_rate (c : Couplings) (s : Phase n) (K : Electric n)
    {γ : ℝ → Links n} (h : B1Restrict.LeftPath s.1.1 (unpack K) γ) :
    HasDerivAt (fun t => energy c (γ t) (unpack s.2.1)
      (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2)
      (B1Restrict.edgePair (unpack K) (unpack (force c s.1).1)) 0 := by
  have ht := left_tangent s K h
  have he : (replaceU s (γ 0)).1 = s.1 := by rw [h.1]; rfl
  have hd := ((potential_deriv c (replaceU s (γ 0)).1).comp_hasDerivAt 0 ht).const_add
    (kinetic s.2)
  change HasDerivAt (fun t => hamiltonian c (replaceU s (γ t)))
    (fderiv ℝ (potential c) (replaceU s (γ 0)).1 (-(tangent s.1 (K,0)))) 0 at hd
  rw [he,map_neg,← force_pair,metric_comm,electric_pair] at hd
  have hw (t) := energy_eq c (replaceU s (γ t)) (h.2.1 t)
  simp_rw [hw] at hd
  exact hd

theorem scalar_rate (c : Couplings) (s : Phase n) (hs : physical s.1.1) (D : Scalar n) :
    HasDerivAt (fun t => energy c s.1.1 (unpack s.2.1)
      (B1Restrict.changeHiggs (asMatrices s.1.2.1) (asMatrices D) t)
      (asMatrices s.2.2) s.1.2.2)
      (-B1Restrict.sitePair (asMatrices D) (asMatrices (force c s.1).2)) 0 := by
  let z := fun t : ℝ => replaceΦ s (s.1.2.1 + t • D)
  have he : (z 0).1 = s.1 := by simp [z,replaceΦ]
  have hd := ((potential_deriv c (z 0).1).comp_hasDerivAt 0 (scalar_tangent s D)).const_add
    (kinetic s.2)
  change HasDerivAt (fun t => hamiltonian c (z t))
    (fderiv ℝ (potential c) (z 0).1 (tangent s.1 (0,D))) 0 at hd
  rw [he] at hd
  have hg (t) : hamiltonian c (z t) = energy c s.1.1 (unpack s.2.1)
      (B1Restrict.changeHiggs (asMatrices s.1.2.1) (asMatrices D) t)
      (asMatrices s.2.2) s.1.2.2 := by
    rw [energy_eq c (z t) hs,← changed]
    rfl
  simp_rw [hg] at hd
  rw [← scalar_pair,metric_comm,force_pair,neg_neg]
  exact hd

end SeedCore.V5.B1Bridge
