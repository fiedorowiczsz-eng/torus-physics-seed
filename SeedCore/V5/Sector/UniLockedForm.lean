import SeedCore.V5.Sector.LockU
import SeedCore.V5.Unification.UniHamilton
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

end SeedCore.V5.Product

namespace SeedCore.V5.QuartetForm

open SeedCore.V5.Product SeedCore.V5.LockU

variable {n : Fin 3 → ℕ} {s : World n Four} {X Y : Dir n Four}

def turn (k : Mirror) : Dir n Four →L[ℝ] Dir n Four :=
  ((momMap k).prodMap (momMap k)).prodMap
    ((ContinuousLinearMap.id ℝ (LinkArray n × LinkArray n)).prodMap (spinMapF k))

theorem turn_apply (k : Mirror) (X : Dir n Four) :
    turn k X = ((momMap k X.1.1,momMap k X.1.2),X.2.1,spinMapF k X.2.2) := rfl

theorem turn_twice (k : Mirror) (X : Dir n Four) : turn k (turn k X) = X := by
  simp only [turn_apply,momMap_twice,spinMapF_twice]

theorem turn_comm (X : Dir n Four) : turn .z (turn .x X) = turn .x (turn .z X) := by
  have he (E : Electric n) : electricMap .z (electricMap .x E) = electricMap .x (electricMap .z E) :=
    funext fun _ => funext fun _ => rotateC_commute _
  simp only [turn_apply,momMap_apply,he,scalarMap_commute,spinMapF_commute]

theorem turn_tangent (k : Mirror) (s : World n Four) (X : Dir n Four) :
    embedDir (symmetry k s) (turn k X) = symmetry k (embedDir s X) := by
  exact Prod.ext (Prod.ext (Prod.ext
    (funext fun a => funext fun x => linkSpeed_transform k (s.1.1.1 a x) (X.1.1.1 a x)) rfl) rfl) rfl

theorem turn_bracket (k : Mirror) (p q : Mom n) :
    frameBracket (momMap k p) (momMap k q) = momMap k (frameBracket p q) := by
  refine Prod.ext (funext fun a => funext fun x => ?_) (map_zero (scalarMap k)).symm
  exact bracket_gauge (sigma_unitary k) (p.1 a x) (q.1 a x)

theorem turn_area (k : Mirror) (v w : Four → DoubletField n) :
    (∑ i, spinArea (spinMapF k v i) (spinMapF k w i)) = ∑ i, spinArea (v i) (w i) := by
  rw [← Equiv.sum_comp (flavour k) (fun i => spinArea (v i) (w i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [spinArea_apply,spinMapF_apply,jrInner_unitary (spinMat_unitary k i)]

/-- Both generators of the fixed sector preserve the symplectic form.
This does not require the energy coefficients to be symmetric. -/
theorem symplectic (k : Mirror) (d : Model Four) (s : World n Four) (X Y : Dir n Four) :
    form d (symmetry k s) (turn k X) (turn k Y) = form d s X Y := by
  simp only [form,turn_apply,symmetry_apply,turn_bracket,metric_transform,turn_area]

def Invariant (X : Dir n Four) := ∀ k, turn k X = X

theorem link_zero (h : Invariant X) : X.1.1.1 = 0 := by
  funext a x
  apply zero_of_rotateC
  intro k
  exact congrArg (fun T : Dir n Four => T.1.1.1 a x) (h k)

end SeedCore.V5.QuartetForm
