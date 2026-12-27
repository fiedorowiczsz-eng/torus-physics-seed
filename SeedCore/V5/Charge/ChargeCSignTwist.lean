import SeedCore.V5.Charge.ChargeCAllHiggs
import SeedCore.V5.Charge.ChargeCSharp

/-!
# Nieliniowe sprzężenie znaku Higgsa z fazą fermionów

Wyznacznik lewego bloku Weyla jest niezmiennikiem SU(2), a przy
fazie z mnoży się przez z². Zmieniamy znak Higgsa wyłącznie dla
czysto lewych spinorów z wyznacznikiem 1. Na tej warstwie energia
Yukawy jest zerowa w obu trybach. Sprzężenie zwykłej fazy przez
otrzymaną inwolucję daje autentyczne działanie grupowe.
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
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

def leftMinor (X : IsoSpinor) : ℂ :=
  (X 0).1.1 * (X 1).1.2 - (X 0).1.2 * (X 1).1.1

theorem leftMinor_colour (G : Mat2) (X : IsoSpinor) :
    leftMinor (isoActSpinor G X) = G.det * leftMinor X := by
  simp [leftMinor,actSpinor_apply,Matrix.det_fin_two]
  ring

theorem leftMinor_scale (c : ℂ) (X : IsoSpinor) :
    leftMinor (c • X) = c^2 * leftMinor X := by
  simp [leftMinor]
  ring

def LeftOnly (X : IsoSpinor) : Prop := ∀ j, (X j).2 = 0

theorem LeftOnly.colour {X : IsoSpinor} (h : LeftOnly X) (G : Mat2) :
    LeftOnly (isoActSpinor G X) := by
  intro j
  simp [actSpinor_apply,h _]

theorem leftOnly_iff {G : Mat2} (hg : IsSU2Mat G) (X : IsoSpinor) :
    LeftOnly (isoActSpinor G X) ↔ LeftOnly X := by
  refine ⟨fun h => ?_,fun h => h.colour G⟩
  have he := h.colour Gᴴ
  rwa [← actSpinor_mul,hg.1,actSpinor_one] at he

theorem LeftOnly.yukawa {X : IsoSpinor} (h : LeftOnly X)
    (b : Mode) (y : ℝ) (A : Color) : jrInner X (onsiteY b y A X) = 0 := by
  cases b <;> simp [onsiteY,jrInner,diracInner,pairInner,
    actSpinor_apply,onSpin,massOp,axial,betaSpin,h _]

def SignedLayer (X : IsoSpinor) : Prop := leftMinor X = 1 ∧ LeftOnly X

theorem signedLayer_iff {G : Mat2} (hg : IsSU2Mat G) (X : IsoSpinor) :
    SignedLayer (isoActSpinor G X) ↔ SignedLayer X := by
  simp only [SignedLayer,leftMinor_colour,hg.2.2,one_mul,leftOnly_iff hg]

open scoped Classical in
def signChange (W : Fibre Unit) : Fibre Unit :=
  (if SignedLayer (W.2 ()) then -W.1 else W.1,W.2)

theorem signChange_twice (W : Fibre Unit) : signChange (signChange W) = W := by
  by_cases h : SignedLayer (W.2 ()) <;> simp [signChange,h]

theorem signChange_colour {G : Mat2} (hg : IsSU2Mat G) (W : Fibre Unit) :
    signChange (jointColour hg W) = jointColour hg (signChange W) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  by_cases h : SignedLayer (W.2 ()) <;>
    simp [signChange,jointColour,signedLayer_iff hg,h,adj]

variable {n : Fin 3 → ℕ} {d : Model Unit}

def signTwist (d : Model Unit) : JointAction n Unit :=
  fun z t W => signChange (jointPhase d z t (signChange W))

theorem signTwist_start (d : Model Unit) (z : Sites n) (W : Fibre Unit) :
    signTwist d z 0 W = W := by
  rw [signTwist,joint_phase_start,signChange_twice]

theorem signTwist_add (d : Model Unit) (z : Sites n) (s t : ℝ) (W : Fibre Unit) :
    signTwist d z (s+t) W = signTwist d z s (signTwist d z t W) := by
  simp only [signTwist,signChange_twice]
  refine congrArg signChange (Prod.ext rfl (funext fun i => ?_))
  simp only [jointPhase,(phase_character (d.Q i)).add,mul_smul]

theorem signTwist_commutes (d : Model Unit) : JointCommutes (signTwist (n := n) d) := by
  intro z t G hg W
  have he (V : Fibre Unit) :
      jointPhase d z t (jointColour hg V) = jointColour hg (jointPhase d z t V) :=
    Prod.ext rfl (funext fun i => (act_scale G (phase (d.Q i) t) (V.2 i)).symm)
  rw [signTwist,signChange_colour hg,he,signChange_colour hg]
  rfl

theorem signTwist_flip (hq : d.Q () ≠ 0) (z : Sites n) (A : Color) :
    (signTwist d z (Real.pi / 2 / d.Q ()) (A,fun _ => balancedWeyl 1 0)).1 = -A := by
  have hs : SignedLayer (balancedWeyl 1 0) := by
    refine ⟨by simp [leftMinor,balancedWeyl],fun j => ?_⟩
    fin_cases j <;> simp [balancedWeyl]
  have hp : phase (d.Q ()) (Real.pi / 2 / d.Q ()) = Complex.I := by
    simp [phase,mul_div_cancel₀ _ hq,fourierPhase_eq,rot]
  have hn : ¬ SignedLayer (Complex.I • balancedWeyl 1 0) := by
    intro h
    have e := h.1
    rw [leftMinor_scale,hs.1,Complex.I_sq] at e
    norm_num at e
  simp [signTwist,signChange,jointPhase,hs,hp,hn]

end SeedCore.V5.ChargeC
