import SeedCore.V5.Charge.ChargeCColour
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pojedynczy liniowy obraz ma pewien wektor rzędu najwyżej jeden

Niech A i B będą dwoma składowymi koloru dowolnego liniowego
przekształcenia z przestrzeni Diraca do jednego dubletu JR. Jeżeli A ma
jądro, wystarczy wektor z jądra. W przeciwnym razie B A⁻¹ ma wektor
własny nad ℂ. Otrzymujemy spinor niezerowy na wejściu, którego obraz
leży na jednej linii koloru. Dopuszczamy także zerowy obraz.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix

theorem mix_column (u : SeedPair) (p : DiracSpinor) :
    mix u p 0 0 = u.1 • p ∧ mix u p 0 1 = u.2 • p := by
  simp [mix_as_iso,actSpinor_apply,frame,SeedCore.L0_SU2Characterization.U]

theorem normalized_column (z : ℂ) (p : DiracSpinor) :
    ∃ (u : SeedPair) (v : DiracSpinor), normSq u = 1 ∧ mix u v 0 = ![p,z • p] := by
  let r := Real.sqrt (1 + ‖z‖^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hs : r^2 = 1 + ‖z‖^2 := Real.sq_sqrt (by positivity)
  let u : SeedPair := ((r : ℂ)⁻¹, z * (r : ℂ)⁻¹)
  have hne := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨u,(r : ℂ) • p,?_,?_⟩
  · simp only [u,normSq,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    field_simp
    linarith
  · funext i
    fin_cases i
    · exact (mix_column u ((r : ℂ) • p)).1.trans (inv_smul_smul₀ hne p)
    · refine (mix_column u ((r : ℂ) • p)).2.trans ?_
      change (z * (r : ℂ)⁻¹) • (r : ℂ) • p = z • p
      rw [mul_smul, inv_smul_smul₀ hne]

theorem pencil_pure (L : DiracSpinor →ₗ[ℂ] IsoSpinor) :
    ∃ p : DiracSpinor, p ≠ 0 ∧ ∃ (u : SeedPair) (v : DiracSpinor),
      normSq u = 1 ∧ L p = mix u v 0 := by
  let A : SpinEnd := (LinearMap.proj 0).comp L
  let B : SpinEnd := (LinearMap.proj 1).comp L
  by_cases ha : Function.Injective A
  · let e := LinearEquiv.ofBijective A ⟨ha,LinearMap.surjective_of_injective ha⟩
    let C : SpinEnd := B.comp e.symm.toLinearMap
    obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue C
    obtain ⟨w,hw⟩ := hz.exists_hasEigenvector
    have hne := (Module.End.hasEigenvector_iff.mp hw).2
    obtain ⟨u,v,hu,hv⟩ := normalized_column z w
    refine ⟨e.symm w,fun h => hne (e.symm.injective (h.trans (map_zero e.symm).symm)),u,v,hu,?_⟩
    rw [hv]
    funext i
    fin_cases i
    · exact e.apply_symm_apply w
    · exact hw.apply_eq_smul
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at ha
    push Not at ha
    obtain ⟨p,hp,hn⟩ := ha
    let u : SeedPair := (0,1)
    refine ⟨p,hn,u,L p 1,by simp [u,normSq],?_⟩
    funext i
    fin_cases i
    · exact (show L p 0 = 0 from hp).trans
        (((mix_column u (L p 1)).1.trans (zero_smul ℂ _)).symm)
    · exact ((mix_column u (L p 1)).2.trans (one_smul ℂ _)).symm

end SeedCore.V5.ChargeC
