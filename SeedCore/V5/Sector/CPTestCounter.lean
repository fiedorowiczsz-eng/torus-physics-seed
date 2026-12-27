import SeedCore.V5.Sector.CPTestAlignment
import SeedCore.V5.Sector.CPTestFlow
import SeedCore.V5.Sector.CPTestSpatial

/-!
# Wspólny kontrprzykład dla C, parzystości z H i translacji

Pole jednorodne. Gałąź D ma energię ujemną, P = C D dodatnią. Dwie
chiralności w każdym kolorze są proporcjonalne. Pełny Gauss jest spełniony
nawet przy E = 0. Mimo to nie znika poprzeczny prąd pochodzący z przeskoku.
Poniższa trajektoria rozwiązuje L5, nie pełne równania nieabelowe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing

variable {n : Fin 3 → ℕ} {u : SeedPair}

/-- Wektor własny β o wartości własnej −1. -/
def down (z : ℂ) : DiracSpinor := ((0,z),(0,-z))

theorem C_down (z : ℂ) : chargeConj (down z) = ((star z,0),(star z,0)) := by
  simp [down, chargeConj, kramersAntipode]

theorem down_overlap (z : ℂ) : diracInner (chargeConj (down z)) (down z) = 0 := by
  simp [C_overlap, down, canonicalWedge]

theorem down_bond (r : ℝ) (z : ℂ) :
    mixedCoeff r 0 (chargeConj (down z)) (down z) = -2 * Complex.I * z ^ 2 := by
  rw [C_down]
  simp [mixedCoeff, diracInner, pairInner, hop, pauli, linearStep, down]
  ring

def restD (m t : ℝ) : DiracField n := restNegPsi m (0,1) t

theorem restD_apply (m t : ℝ) (x : Sites n) : restD m t x = down (rot (m*t)) := by
  simp [down, restD, restNegPsi]

theorem restD_density (m t : ℝ) (x : Sites n) :
    diracDensity (restD m t x) = 2 ∧ diracDensity (C (restD m t) x) = 2 := by
  rw [C_density, restD_apply]
  norm_num [diracDensity, normSq, down, rot_norm_sq_eq_one]

def orbit (m t : ℝ) : State2 n := ((restD m t, C (restD m t)),0,0)

variable [∀ a, NeZero (n a)]

theorem spin_components {m r q : ℝ} {D : ℝ → DiracField n}
    (hs : SpinSol m r q (fun _ => 0) D) (t : ℝ) (x : Sites n) :
    SpinDeriv (fun s => D s x) ((-Complex.I) • diracWilsonH m r q 0 (D t) x) t :=
  SpinDeriv.iff_vector.mpr (hasDerivAt_pi.mp (hs t) x)

/-- Każda swobodna gałąź i jej sprzężenie dają rozwiązanie z A = E = 0. -/
theorem free_pair {m r q : ℝ} {D : ℝ → DiracField n}
    (hs : SpinSol m r q (fun _ => 0) D) :
    DiracMaxwellTwoSpecies m r q D (fun s => C (D s)) (fun _ => 0) (fun _ => 0) := by
  refine ⟨spin_components hs,spin_components (C_spinSol hs),?_,?_⟩
  · intro t a x
    simp only [Pi.zero_apply,neg_zero]
    exact hasDerivAt_const _ _
  · intro t a x
    simp only [magnetic_zero,C_charge_current,Pi.zero_apply,mul_zero,sub_zero]
    exact hasDerivAt_const _ _

theorem orbit_solution (m r q : ℝ) : TwoFlow (n := n) m r q (orbit m) := by
  have hd := (restFrame_negative_witness (n := n) m r q (0,1)).1
  have hs : SpinSol m r q (fun _ => 0) (restD (n := n) m) :=
    fun t => hasDerivAt_pi.mpr fun x => SpinDeriv.iff_vector.mp (hd.1 t x)
  exact free_pair hs

theorem orbit_fixed (m t : ℝ) :
    parityAxis (orbit (n := n) m t) = orbit m t ∧
    ∀ d : Sites n, trans d (orbit m t) = orbit m t := by
  have hz : parityLinks (0 : LinkArray n) = 0 := by funext a x; simp [parityLinks]
  have hd : -paritySpinor (restD (n := n) m t) = restD m t := by
    funext x
    simp [paritySpinor, restD_apply, down]
  have hp : paritySpinor (C (restD (n := n) m t)) = C (restD m t) := by
    funext x
    simp [paritySpinor, C, restD_apply, C_down]
  exact ⟨by simp only [orbit, parityAxis, axisTurn, spatial, hz, hd, hp],fun _ => rfl⟩

omit [∀ a, NeZero (n a)] in
theorem orbit_densityAligned (hu : normSq u = 1) (m t : ℝ) :
    densityAligned u (join u (C (restD (n := n) m t)) (restD m t)) := by
  rw [densityAligned_iff hu]
  intro x
  rw [C, restD_apply, down_overlap]

theorem orbit_gauss (hu : normSq u = 1) (m t q : ℝ) (A : LinkArray n) :
    gaussLaw q 0 (embed u q A) (axisLinks u 0) (constantHiggs u) 0
      (join u (C (restD m t)) (restD m t)) := by
  intro x K hK
  rw [colourDivergence_axis hu, join, colour_mixed hu hK, C_density,
    C, restD_apply, down_overlap]
  simp [colourPair, divergence, diff]

omit [∀ a, NeZero (n a)] in
theorem orbit_balanced (hu : normSq u = 1) (m t gY : ℝ) :
    scalarBalanced u 0 1 gY
      (join u (C (restD (n := n) m t)) (restD m t)) := by
  rw [C_scalarBalanced_iff hu]
  intro x
  have ha (z : ℂ) : diracInner (down z) (axial (down z)) = 0 := by
    simp [down, axial, diracInner, pairInner]
  rw [restD_apply, ha]
  simp

/-- Przeszkoda nie zależy od potencjału, masy, Wilsona, wielkości
kraty ani wyboru jednostkowej ramy. -/
theorem orbit_not_currentAligned (hu : normSq u = 1) (m r q t : ℝ) (A : LinkArray n) :
    ¬currentAligned u r (embed u q A)
      (join u (C (restD m t)) (restD m t)) := by
  rw [C_currentAligned_iff hu]
  intro h
  have hb := h 0 0
  rw [C, restD_apply, restD_apply, down_bond] at hb
  have hz : rot (m*t) ≠ 0 := by
    intro he
    have hr := rot_star_mul_self (m*t)
    rw [he, mul_zero] at hr
    exact zero_ne_one hr
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero _ hz) hb

/-- Symetrie nakładają się nawet wtedy, gdy dla q ≠ 0 pełny Gauss
w każdym węźle jest spełniony przy zerowym tle i zerowym polu elektrycznym. -/
theorem simultaneous_obstruction (hu : normSq u = 1) (m r q : ℝ) :
    ∃ z : ℝ → State2 n, TwoFlow m r q z ∧ ∀ t,
      (z t).1.2 = C (z t).1.1 ∧ parityAxis (z t) = z t ∧
      (∀ d, trans d (z t) = z t) ∧
      (∀ x, diracDensity ((z t).1.1 x) = 2 ∧ diracDensity ((z t).1.2 x) = 2) ∧
      gaussLaw q 0 (embed u q (z t).2.1) (axisLinks u (z t).2.2) (constantHiggs u) 0
        (join u (z t).1.2 (z t).1.1) ∧
      densityAligned u (join u (z t).1.2 (z t).1.1) ∧
      scalarBalanced u 0 1 0 (join u (z t).1.2 (z t).1.1) ∧
      ¬currentAligned u r (embed u q (z t).2.1) (join u (z t).1.2 (z t).1.1) :=
  ⟨orbit m,orbit_solution m r q,fun t =>
    ⟨rfl,(orbit_fixed m t).1,(orbit_fixed m t).2,restD_density m t,
      orbit_gauss hu m t q 0,orbit_densityAligned hu m t,orbit_balanced hu m t 0,
      orbit_not_currentAligned hu m r q t 0⟩⟩

end SeedCore.V5.CPTest
