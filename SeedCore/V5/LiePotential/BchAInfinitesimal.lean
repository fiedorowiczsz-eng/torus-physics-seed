import SeedCore.V5.LiePotential.BchAAction
import SeedCore.V5.YangMills.B1YMProbes

/-!
# Generator jednoparametrowej zmiany ram

Różniczkujemy konkretną rodzinę h ↦ th na potencjałach, spinorze,
Higgsie i jego pędzie. To pochodna rzeczywistego działania, niezależna
od wyborów gałęzi na grupie zwartej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Axis

open SeedCore.L5_JRCurrent (turn turn_hopf)
open SeedCore.L5_EmbeddedJRMaxwell (derivative_prod_iff)
open SeedCore.V5.B1Restrict (affine_derivative)
variable {n : Fin 3 → ℕ} {u : SeedPair}

def direction (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) : Scalar n :=
  fun x => (-q * h x) • fromSeed u

theorem turn_scaled (r : ℝ) (K : Color) :
    HasDerivAt (fun t : ℝ => turn K.val (r*t)) (Complex.I • (r • K).val) 0 := by
  have he : HasDerivAt (turn K.val) (Complex.I • K.val) (r*0) := by
    rw [mul_zero]
    exact turn_derivative _
  refine (he.scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul r)).congr_deriv ?_
  rw [mul_one,Submodule.coe_smul,smul_comm r]

theorem frame_rate (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (x : Sites n) :
    HasDerivAt (fun t : ℝ => (axialGauge hu q (t • h)).val x)
      (Complex.I • (direction u q h x).val) 0 := by
  have he : (fun t : ℝ => (axialGauge hu q (t • h)).val x) =
      fun t : ℝ => turn (fromSeed u).val ((-q*h x)*t) := by
    funext t
    change hopfRot (-(q * (t * h x))) u = turn (blochHiggs u) _
    rw [turn_hopf hu,show -(q * (t * h x)) = -q * h x * t by ring]
  rw [he]
  exact turn_scaled _ _

variable [∀ i, NeZero (n i)]

def spatialGradient (h : Sites n → ℝ) : LinkArray n :=
  fun i x => h (after i x) - h x

def generator (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) (z : State n) : State n :=
  let K := direction u q h
  ((spatialGradient h,fun x => bracket (K x) (z.1.2 x)),
    Complex.I • spinAction K z.2.1,0,fun x => bracket (K x) (z.2.2.2 x))

theorem links_rate (h : Sites n → ℝ) (A : LinkArray n) :
    HasDerivAt (fun t : ℝ => gaugeLinks (t • h) A) (spatialGradient h) 0 := by
  have he : (fun t : ℝ => gaugeLinks (t • h) A) =
      fun t : ℝ => A + t • spatialGradient h := by
    funext t i x
    simp only [gaugeLinks,spatialGradient,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sub]
  rw [he]
  exact affine_derivative _ _ _

theorem generator_rate (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (z : State n) :
    HasDerivAt (fun t : ℝ => act hu q (t • h) z) (generator u q h z) 0 := by
  let g := fun t : ℝ => axialGauge hu q (t • h)
  let K := direction u q h
  have h0 (x : Sites n) : (g 0).val x = 1 := by
    simp [g,axialGauge,SeedCore.L5_HopfEmbedding.residual,hopfRot]
  have hr (Z : Scalar n) : HasDerivAt (fun t => moveHiggs (g t) Z)
      (fun x => bracket (K x) (Z x)) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    exact adj_rate (fun t => (g t).unitary x) (h0 x) (frame_rate hu q h x) (Z x)
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · exact (derivative_prod_iff _ _ _).mpr ⟨links_rate h z.1.1,hr z.1.2⟩
  · refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
    · exact hasDerivAt_pi.mpr fun x => orbit_spin_rate (frame_rate hu q h x) (z.2.1 x)
    · exact (derivative_prod_iff _ _ _).mpr
        ⟨hasDerivAt_const (0 : ℝ) z.2.2.1,hr z.2.2.2⟩

theorem act_differential (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (z X : State n) :
    HasDerivAt (fun t : ℝ => act hu q h (z + t • X)) (push (axialGauge hu q h) X) 0 := by
  simp only [act_affine]
  exact affine_derivative _ _ _

end Axis

end SeedCore.V5.BchA
