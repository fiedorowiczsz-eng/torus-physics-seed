import SeedCore.V5.EYMH.B4MetricSeed
import SeedCore.L5_OpticalMaxwellLattice

/-!
Interface to the Cartesian Yee lattice.  Sample the isotropic radius on
links and plaquettes separately.  This identifies the constitutive factors
inside the discrete divergence and curl.  It does not assert a continuum limit.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open SeedCore.L5_UnifiedEYMHPlebanski SeedCore.L5_OpticalMaxwellLattice
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge

variable {n : Fin 3 → ℕ} {A B R : ℝ → ℝ}

def linkWeights (p : Profile) (qE : LinkArray n) : LinkArray n :=
  fun a x => (p.index (qE a x)).radial

def faceWeights (p : Profile) (qP : PlaqWeight n) : PlaqWeight n :=
  fun a b x => (p.index (qP a b x)).tangent

def linkD (A R : ℝ → ℝ) (qE E : LinkArray n) : LinkArray n :=
  fun a x => plebanskiEps (isoLapse A R (qE a x)) (isoPsi R (qE a x)) * E a x

theorem IsotropicAt.inverse_weight {q : ℝ} (h : IsotropicAt A B R q) :
    ((inRadius A B R).index q).tangent⁻¹ =
      plebanskiMuInv (isoLapse A R q) (isoPsi R q) := by
  have hp := congrArg Vec.th (h.seed_laws.2.1 ⟨0, 1, 0⟩)
  simpa only [Medium.invAct, Medium.act, scalar, mul_one] using hp

variable [∀ a, NeZero (n a)]

def faceH (A R : ℝ → ℝ) (qP : PlaqWeight n) (W : LinkArray n) : PlaqWeight n :=
  fun a b x => plebanskiMuInv (isoLapse A R (qP a b x)) (isoPsi R (qP a b x)) *
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux W a b x

theorem sampled_gauss {qE : LinkArray n} (he : ∀ a x, IsotropicAt A B R (qE a x))
    (E : LinkArray n) :
    opticalGauss (linkWeights (inRadius A B R) qE) E = divergence (linkD A R qE E) := by
  unfold opticalGauss
  apply congrArg divergence
  funext a x
  dsimp only [linkWeights, linkD]
  rw [(he a x).seed_laws.1]
  rfl

theorem sampled_curl {qP : PlaqWeight n} (hp : ∀ a b x, IsotropicAt A B R (qP a b x))
    (W : LinkArray n) :
    opticalCurlB (faceWeights (inRadius A B R) qP) W =
      fun a x => ∑ b : Fin 3, (faceH A R qP W a b x - faceH A R qP W a b (before b x)) := by
  have h (a b : Fin 3) (y : Sites n) :
      SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux W a b y /
        faceWeights (inRadius A B R) qP a b y = faceH A R qP W a b y := by
    rw [div_eq_mul_inv, mul_comm, faceWeights, (hp a b y).inverse_weight]
    rfl
  funext a x
  unfold opticalCurlB
  exact Finset.sum_congr rfl fun b _ => congrArg₂ (· - ·) (h a b x) (h a b (before b x))

theorem sampled_yee_gauss {qE : LinkArray n} {qP : PlaqWeight n}
    (he : ∀ a x, IsotropicAt A B R (qE a x)) (hs : ∀ a b x, qP a b x = qP b a x)
    (dt : ℝ) (s : LinkArray n × LinkArray n) (x : Sites n) :
    divergence (linkD A R qE
      (opticalYeeStep dt (linkWeights (inRadius A B R) qE)
        (faceWeights (inRadius A B R) qP) s).2) x = divergence (linkD A R qE s.2) x := by
  rw [← sampled_gauss he, ← sampled_gauss he]
  apply opticalYeeStep_gauss_exact
  · intro a y
    have hg := (he a y).good
    exact (optics_pos hg.2.1 hg.2.2.1 hg.2.2.2 hg.1).1.ne'
  · intro a b y
    unfold faceWeights
    rw [hs a b y]

end SeedCore.V5.B4Metric
