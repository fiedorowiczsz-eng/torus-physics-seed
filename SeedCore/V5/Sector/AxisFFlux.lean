import SeedCore.V5.Sector.AxisFLift
import SeedCore.V5.YangMills.B1RestrictDeparture

/-!
# Wzbudzenie strumienia w rzeczywistym podniesieniu przepływu

W drugiej pochodnej przy starcie z A = 0 i dowolnym E obie energie zwarte
dają identyczną odpowiedź. Dowód używa tylko gradientu magnetycznego
w tym jednym punkcie. Nie zakłada redukcji do Maxwella w przyszłości.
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
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

open SeedCore.L4_DiracWilsonConservation (flux_zero magnetic_zero)

variable [∀ a, NeZero (n a)] {u : SeedPair} {hu : normSq u = 1} {c : Couplings}
variable {q : ℝ} {W : Links n → ℝ} {s : Phase n} {z : ℝ → Phase n}

/-- Strumień wybranej ściany przy wyborze A(0)=0. -/
def face (u : SeedPair) (z : ℝ → Phase n) (a b : Fin 3) (x : Sites n) (t : ℝ) : ℝ :=
  flux (readA u 0 z t) a b x

def sourceCurl (u : SeedPair) (c : Couplings) (q : ℝ) (s : Phase n) :=
  flux (jrChargeCurrent u c.r q s.1.1 s.1.2.2)

theorem wilson_gradient_zero (hu : normSq u = 1) (hq : q ≠ 0) :
    ActionGradient (n := n) u q (wilsonEnergy q) 0 0 := by
  have hh := wilson_gradient (n := n) hu hq 0
  have hf : flux (0 : LinkArray n) = 0 := funext fun a => funext fun b => funext (flux_zero a b)
  have he : magnetic (n := n) 0 = 0 := funext fun a => funext (magnetic_zero a)
  rwa [(wilsonMagnetic_eq_iff hq _).mpr hf, he] at hh

theorem cap_gradient_zero (hu : normSq u = 1) (hq : q ≠ 0) :
    ActionGradient (n := n) u q (capEnergy q) 0 0 := by
  have hh := cap_gradient (n := n) hu hq 0
  have hf : halfBranch (n := n) q 0 := by
    intro a b x
    rw [flux_zero, mul_zero, abs_zero]
    positivity
  have he : magnetic (n := n) 0 = 0 := funext fun a => funext (magnetic_zero a)
  rwa [(capMagnetic_iff hq _).mpr hf, he] at hh

theorem FullSector.face_rate (h : FullSector hu c W q s z) (a b : Fin 3)
    (x : Sites n) (t : ℝ) :
    HasDerivAt (face u z a b x) (-flux (readE u z t) a b x) t := by
  have hd := flux_derivative (A := readA u 0 z) (D := -readE u z t)
    (liftedPotential_rate 0 h.continuous_E t) a b x
  rw [flux_neg, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply] at hd
  exact hd

theorem FullSector.face_acceleration (h : FullSector hu c W q s z) (hq : q ≠ 0)
    (hW : ActionGradient u q W 0 0) (hU : embed u q 0 = s.1.1)
    (a b : Fin 3) (x : Sites n) :
    HasDerivAt (deriv (face u z a b x)) (sourceCurl u c q s a b x) 0 := by
  have hg : ActionGradient u q W (readA u 0 z 0) 0 := by rwa [readA_start]
  have hh := (forceTests_iff hu hq _ _ _ _ _ _).mp
    (canonical_force hu (h.on_axis hU) 0 hg)
  have he (i y) : HasDerivAt (fun t => readE u z t i y)
      (-(jrChargeCurrent u c.r q s.1.1 s.1.2.2 i y)) 0 := by
    simpa only [readA_start, h.start, hU, Pi.zero_apply, zero_sub] using hh.1 i y
  have hd := (flux_derivative (A := readE u z)
    (D := -jrChargeCurrent u c.r q s.1.1 s.1.2.2) he a b x).neg
  have hder : deriv (face u z a b x) = fun t => -flux (readE u z t) a b x :=
    funext fun t => (h.face_rate a b x t).deriv
  rw [hder]
  simpa only [sourceCurl, flux_neg, Pi.neg_apply, neg_neg] using! hd

/-- Niezanikająca druga pochodna wyklucza nawet mały płaski przedział. -/
theorem FullSector.immediate (h : FullSector hu c W q s z) (hq : q ≠ 0)
    (hW : ActionGradient u q W 0 0) (hU : embed u q 0 = s.1.1)
    {a b : Fin 3} {x : Sites n} (hj : sourceCurl u c q s a b x ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, 0 < t ∧ t < δ ∧ face u z a b x t ≠ 0 := by
  apply positive_departure (f := face u z a b x) _ _ hδ
  · rw [face, readA_start, flux_zero]
  · intro l hl hz
    have hc (t : ℝ) (ht : t ∈ Set.Icc 0 l) : deriv (face u z a b x) t = 0 := by
      rw [(h.face_rate a b x t).deriv]
      exact stationary_test hl ht (h.face_rate a b x t) hz
    exact hj (stationary_test hl ⟨le_rfl, hl.le⟩ (h.face_acceleration hq hW hU a b x) hc)

end SeedCore.V5.AxisF
