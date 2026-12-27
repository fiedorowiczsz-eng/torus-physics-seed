import SeedCore.V5.FaceFlux.FaceBCancellation
import SeedCore.V5.FaceFlux.FaceBLocal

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
Przykład trwałej kompensacji. Wkłady lokalne obu ścian są niezerowe
w każdym węźle i w każdej chwili rzeczywistego rozwiązania. Zerują się
nawzajem, a pełna siła na każdej krawędzi również znika.
-/

open SeedCore.V5.B1YM.Tilt

def orientation (s : Side) : Color := match s with
  | .right => turned
  | .left => -turned

theorem flip_orientation (s : Side) : carry xLinkᴴ (orientation s) = -orientation s := by
  cases s <;> simp only [orientation,map_neg,xLink_turned]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem stationary_pull (s : Side) (x : Sites n) :
    pull (firstFrame s) (doubleLinks n) (twoFaces n) 0 x = orientation s ∧
    pull (firstFrame s) (doubleLinks n) (twoFaces n) 1 x = -orientation s ∧
    pull (secondFrame s) (doubleLinks n) (twoFaces n) 0 x = -orientation s ∧
    pull (secondFrame s) (doubleLinks n) (twoFaces n) 1 x = orientation s := by
  obtain ⟨h0,h1⟩ := doubleLoops x
  have ha : plaquette (doubleLinks n) 0 (0+1) x = badLoopᴴ := h0
  have hb : plaquette (doubleLinks n) 1 (1+1) x = badLoop := h1
  simp only [pull,ha,hb]
  cases s <;> simp [firstFrame,secondFrame,twoFaces,orientation,carry_one,turned_flip.1,
    turned_flip.2]

theorem stationary_force (s : Side) :
    curlAdj s (doubleLinks n) (twoFaces n) = 0 := by
  let U := doubleLinks n
  let A := pull (firstFrame s) U (twoFaces n)
  let B := pull (secondFrame s) U (twoFaces n)
  have ha (x : Sites n) : A 0 x = orientation s := (stationary_pull s x).1
  have hb (x : Sites n) : A 1 x = -orientation s := (stationary_pull s x).2.1
  have hc (x : Sites n) : B 0 x = -orientation s := (stationary_pull s x).2.2.1
  have hd (x : Sites n) : B 1 x = orientation s := (stationary_pull s x).2.2.2
  have hx (x : Sites n) : A 2 x = 0 := by simp [A,pull,twoFaces]
  have hy (x : Sites n) : B 2 x = 0 := by simp [B,pull,twoFaces]
  rw [curlAdj,sub_eq_zero]
  funext a x
  fin_cases a
  · change A 0 x + carry quarterᴴ (A 2 (before 2 x)) =
      B 2 x + carry xLinkᴴ (B 0 (before 1 x))
    rw [ha,hx,map_zero,hy,hc,map_neg,flip_orientation,neg_neg,add_zero,zero_add]
  · change A 1 x + carry quarterᴴ (A 0 (before 0 x)) =
      B 0 x + carry quarterᴴ (B 1 (before 2 x))
    rw [hb,ha,hc,hd]
  · change A 2 x + carry xLinkᴴ (A 1 (before 1 x)) =
      B 1 x + carry quarterᴴ (B 2 (before 0 x))
    rw [hx,hb,map_neg,flip_orientation,neg_neg,hd,hy,map_zero,zero_add,add_zero]

theorem rest_drive (s : Side) (c : Couplings) (U : Links n) (B : Faces n)
    (h : curlAdj s U B = 0) : drive s c (rest U B) = 0 := by
  have hf : fieldsSpeed c (U,0,0) 0 = 0 := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · funext a x
      simp [fieldsSpeed,linkSpeed]
    · simp [fieldsSpeed,vacuum_dirac]
  have he : acceleration s c (U,0,0) B = 0 := by
    refine Prod.ext ?_ ?_
    · funext a x
      apply color_ext
      intro K
      rw [← electricLocal_eq]
      simp [electricLocal,h,linkResponse,covariantDiff,trPair,vacuum_current]
    · funext x
      apply color_ext
      intro K
      rw [← scalarLocal_eq]
      simp [higgsRHS,adjointLaplacian,covariantDiff,trPair,vacuum_yukawa]
  refine Prod.ext (Prod.ext hf he) ?_
  change -curl s U 0 = 0
  rw [curl_zero,neg_zero]

theorem cancellation_solution (s : Side) (c : Couplings) :
    ∃ z : ℝ → Extended n, z 0 = rest (doubleLinks n) (twoFaces n) ∧ Equations s c z ∧
      ∀ t, Physical (z t).1 ∧ GaussLaw (z t).1 ∧
        ∀ x, defect s (plaquette (z t).1.1.1 0 1 x) ((z t).2 0 x) ≠ 0 ∧
          defect s (plaquette (z t).1.1.1 1 2 x) ((z t).2 1 x) ≠ 0 ∧
          source s (z t).1.1.1 (z t).2 x = 0 := by
  refine ⟨fun _ => rest (doubleLinks n) (twoFaces n),rfl,(equations_iff s c _).mpr ?_,
    fun _ => ⟨doubleLinks_su2,rest_law _ _,exact_cancellation s⟩⟩
  intro t
  rw [rest_drive s c _ _ (stationary_force s)]
  exact hasDerivAt_const _ _

end SeedCore.V5.FaceB
