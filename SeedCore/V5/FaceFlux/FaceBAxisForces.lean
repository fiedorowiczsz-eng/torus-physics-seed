import SeedCore.V5.FaceFlux.FaceBAxis
import SeedCore.V5.FaceFlux.FaceBLocal
import SeedCore.V5.YangMills.B1RestrictForces
import SeedCore.V5.YangMills.B1RestrictHiggs

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Warunki poprzeczne i radialne w pełnym układzie. Na osi usunięcie
Wilsona eliminuje warunek płaskości. Nie eliminuje źródeł od materii.
Używamy dokładnie predykatów currentAligned i scalarBalanced z 36A.
-/

open SeedCore.V5

variable {n : Fin 3 → ℕ} {u : SeedPair}

def axialState (u : SeedPair) (ψ : DoubletField n) (A E F : LinkArray n) : Extended n :=
  (((embed u 1 A,fun _ => fromSeed u,ψ),axial u E,0),axial u F)

theorem axial_physical (hu : normSq u = 1) (ψ : DoubletField n) (A E F : LinkArray n) :
    Physical (axialState u ψ A E F).1 := fun a x => (embed_stabilizes hu 1 A a x).1

theorem axis_pair (u : SeedPair) (K : Color) :
    trPair (fromSeed u).val K.val = B1Restrict.axis u K.val := by rw [trPair_comm]; rfl

variable [∀ a, NeZero (n a)]

def axialFields (u : SeedPair) (ψ : DoubletField n) (A : LinkArray n) : Fields n :=
  (embed u 1 A,fun _ => fromSeed u,ψ)

def realForce (u : SeedPair) (c : Couplings) (ψ : DoubletField n) (A F : LinkArray n) :
    LinkArray n := cyclicForce F - jrChargeCurrent u c.r 1 (embed u 1 A) ψ

theorem covariantDiff_axis (hu : normSq u = 1) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    covariantDiff (embed u 1 A) (fun _ => fromSeed u) a x = 0 :=
  sub_eq_zero.mpr (embed_stabilizes hu 1 A a x).2

theorem electric_residual (s : Side) (hu : normSq u = 1) (c : Couplings)
    (ψ : DoubletField n) (A F : LinkArray n) (a : Fin 3) (x : Sites n) (K : Color) :
    trPair ((acceleration s c (axialFields u ψ A) (axial u F)).1 a x).val K.val -
      trPair (axial u (realForce u c ψ A F) a x).val K.val =
    jrCurrent K.val c.r (embed u 1 A) ψ a x -
      B1Restrict.axis u K.val * jrCurrent (blochHiggs u) c.r (embed u 1 A) ψ a x := by
  rw [← electricLocal_eq]
  have hz (M : Mat2) : trPair 0 M = 0 := by simp [trPair]
  simp only [electricLocal,axialFields,curlAdj_axis s hu,linkResponse,covariantDiff_axis hu,hz,
    add_zero]
  simp only [axial,realForce,jrCharge_eq_axis hu,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Submodule.coe_smul,trPair_smul_left,axis_pair]
  ring

theorem higgs_residual (s : Side) (hu : normSq u = 1) (c : Couplings)
    (ψ : DoubletField n) (A F : LinkArray n) (x : Sites n) (K : Color) :
    trPair ((acceleration s c (axialFields u ψ A) (axial u F)).2 x).val K.val =
      -B1Restrict.scalarResidual u c.lam c.v c.gY ψ x K.val := by
  rw [← scalarLocal_eq]
  have hz : trPair 0 K.val = 0 := by simp [trPair]
  have hl : adjointLaplacian (embed u 1 A) (fun _ => fromSeed u) x = 0 := by
    simp [adjointLaplacian,covariantDiff_axis hu]
  rw [higgsRHS,axialFields]
  change trPair (adjointLaplacian _ (fun _ => fromSeed u) x) K.val -
    4*c.lam*(trPair (fromSeed u).val (fromSeed u).val - c.v^2) *
      trPair (fromSeed u).val K.val - yukawaSource c (ψ x) K = _
  rw [hl,hz,seed_length hu,axis_pair,B1Restrict.scalarResidual]
  change 0 - _ - (c.gY * B1Restrict.axialSource K.val (ψ x)) = _
  ring

theorem axial_acceleration_iff (s : Side) (hu : normSq u = 1) (c : Couplings)
    (ψ : DoubletField n) (A F : LinkArray n) :
    acceleration s c (axialFields u ψ A) (axial u F) =
      (axial u (realForce u c ψ A F),0) ↔
    B1Restrict.currentAligned u c.r (embed u 1 A) ψ ∧
      B1Restrict.scalarBalanced u c.lam c.v c.gY ψ := by
  constructor
  · intro h
    constructor
    · intro a x M hM
      have he := electric_residual s hu c ψ A F a x ⟨M,hM⟩
      rw [h,sub_self] at he
      exact sub_eq_zero.mp he.symm
    · intro x M hM
      have he := higgs_residual s hu c ψ A F x ⟨M,hM⟩
      rw [h] at he
      have hz : trPair 0 M = 0 := by simp [trPair]
      exact neg_eq_zero.mp (he.symm.trans hz)
  · rintro ⟨hj,hφ⟩
    refine Prod.ext ?_ ?_
    · funext a x
      apply color_ext
      intro K
      exact sub_eq_zero.mp ((electric_residual s hu c ψ A F a x K).trans
        (sub_eq_zero.mpr (hj a x K.val K.property)))
    · funext x
      apply color_ext
      intro K
      have he := higgs_residual s hu c ψ A F x K
      rw [hφ x K.val K.property,neg_zero] at he
      exact he.trans (by simp [trPair])

end SeedCore.V5.FaceB
