import SeedCore.V5.YangMills.B1YMDynamics
import SeedCore.V5.YangMills.B1RestrictLift

/-!
Comparison between the colored ODE and the variational description.
Three unoriented squares per site equal the ordered-pair trace action.
The diagonal terms vanish on the group. Off the group we do not equate
the ambient derivatives of the two extensions.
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

def unpack (E : Electric n) : Links n := fun a => asMatrices (E a)
def physical (U : Links n) := ∀ a x, IsSU2Mat (U a x)

theorem unpack_alg (E : Electric n) : B1Restrict.AlgLinks (unpack E) :=
  fun a x => (E a x).property

theorem scalar_alg (Φ : Scalar n) : B1Restrict.AlgSites (asMatrices Φ) :=
  fun x => (Φ x).property

theorem kinetic_eq (p : Mom n) : kinetic p = B1Restrict.kinetic (unpack p.1) (asMatrices p.2) := by
  rw [kinetic,metric_apply,momentumForm,add_div]
  rfl

theorem kin_pair (E : Electric n) (D : Scalar n) (p : Mom n) :
    metric (E,D) p = B1Restrict.edgePair (unpack E) (unpack p.1) +
      B1Restrict.sitePair (asMatrices D) (asMatrices p.2) := rfl

theorem electric_pair (E : Electric n) (p : Mom n) :
    metric (E,0) p = B1Restrict.edgePair (unpack E) (unpack p.1) := by
  rw [kin_pair]
  simp [B1Restrict.sitePair,B1Restrict.colourPair,asMatrices]

theorem scalar_pair (D : Scalar n) (p : Mom n) :
    metric (0,D) p = B1Restrict.sitePair (asMatrices D) (asMatrices p.2) := by
  rw [kin_pair]
  simp [B1Restrict.edgePair,B1Restrict.sitePair,B1Restrict.colourPair,unpack,asMatrices]

theorem weak_derivative {p : ℝ → Mom n} {v : Mom n} {s : ℝ} :
    HasDerivAt p v s ↔ ∀ w : Mom n, HasDerivAt (fun t => metric w (p t)) (metric w v) s := by
  constructor
  · intro h w
    exact (metric w).hasFDerivAt.comp_hasDerivAt s h
  · intro h
    let e := (Module.finBasis ℝ (Mom n)).equivFun.toContinuousLinearEquiv
    have he : HasDerivAt (fun t => e (p t)) (e v) s := by
      refine hasDerivAt_pi.mpr fun i => ?_
      let f : Mom n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
      have hh := h (momentumDual.symm f)
      have heq (b : Mom n) : metric (momentumDual.symm f) b = e b i := by
        change momentumDual (momentumDual.symm f) b = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
        rfl
      simp only [heq] at hh
      exact hh
    have hh := e.symm.hasFDerivAt.comp_hasDerivAt s he
    change HasDerivAt (fun t => e.symm (e (p t))) (e.symm (e v)) s at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh

theorem mrate {U : ℝ → Mat2} {V : Mat2} {s : ℝ} :
    HasDerivAt U V s ↔ B1Restrict.MRate U V s := by
  constructor
  · exact fun h => entry_rate h
  · intro h
    let e : Mat2 ≃L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
      (show Mat2 ≃ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) from
        { toFun := fun A i j => A i j
          invFun := fun f => Matrix.of f
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv
    have he : HasDerivAt (fun t => e (U t)) (e V) s :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
    have hh := (e.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s he
    change HasDerivAt (fun t => e.symm (e (U t))) (e.symm (e V)) s at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh

variable [∀ a, NeZero (n a)]

theorem square_swap (U : Links n) (a b : Fin 3) (x : Sites n) :
    wilsonPlaquetteAction U a b x = wilsonPlaquetteAction U b a x := by
  have he : plaquette U a b x = (plaquette U b a x)ᴴ := by
    simp only [plaquette,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,mul_assoc]
  simp [wilsonPlaquetteAction,wilsonActionMat,he,Matrix.trace_conjTranspose]

theorem square_diag {U : Links n} (h : physical U) (a : Fin 3) (x : Sites n) :
    wilsonPlaquetteAction U a a x = 0 := by
  have hU (i : Fin 3) (y : Sites n) : IsUnitaryMat (U i y) := ⟨(h i y).1,(h i y).2.1⟩
  apply (wilsonActionMat_eq_zero_iff (plaquette_unitary hU a a x)).mpr
  rw [plaquette,mul_assoc _ (U a (after a x)),(hU _ _).2,mul_one,(hU _ _).2]

theorem faces_eq {U : Links n} (h : physical U) :
    B1Restrict.faceSum (wilsonPlaquetteAction U) = 4 * wilson U := by
  unfold B1Restrict.faceSum wilson
  simp only [Fin.sum_univ_three,show (0:Fin 3)+1 = 1 by decide,show (1:Fin 3)+1 = 2 by decide,
    show (2:Fin 3)+1 = 0 by decide,square_diag h,Finset.sum_const_zero,← Finset.sum_div]
  have hs (a b : Fin 3) : (∑ x, wilsonPlaquetteAction U a b x) =
      ∑ x, wilsonPlaquetteAction U b a x := Finset.sum_congr rfl fun x _ => square_swap _ _ _ _
  rw [hs 0 2,hs 1 0,hs 2 1]
  ring

theorem wilson_eq {U : Links n} (h : physical U) :
    wilson U = B1Restrict.wilsonEnergy 1 U := by
  rw [B1Restrict.wilsonEnergy,faces_eq h]
  ring

theorem spatial_eq (U : Links n) (Φ : Scalar n) :
    spatial U Φ = B1Restrict.higgsSpatial U (asMatrices Φ) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  have hd : (covariantDiff U Φ a x)ᴴ = covariantDiff U Φ a x := by
    simp only [covariantDiff,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
      herm,mul_assoc]
  rw [hd]
  rfl

theorem energy_eq (c : Couplings) (s : Phase n) (h : physical s.1.1) :
    hamiltonian c s = B1Restrict.fullEnergy c.lam c.v c.m c.r c.gY 1
      s.1.1 (unpack s.2.1) (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2 := by
  rw [hamiltonian,kinetic_eq,potential,bosonic,wilson_eq h,spatial_eq,
    B1Restrict.fullEnergy,B1Restrict.fullEnergyWith,B1Restrict.higgsMatter]
  simp only [add_assoc]
  rfl

end SeedCore.V5.B1Bridge
