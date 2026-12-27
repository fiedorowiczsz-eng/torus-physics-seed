import SeedCore.V5.YangMills.B1RestrictCube
import SeedCore.V5.YangMills.B1RestrictCapFlow
import SeedCore.V5.YangMills.B1RestrictCentre
import SeedCore.V5.YangMills.B1RestrictPrincipalLift

/-!
# Kostka jako rzeczywiste rozwiązanie trzech zwartych modeli

Stałe łącza, próżnia, brak pędu elektrycznego i statyczny Higgs spełniają
pełne wariacje wszystkich trzech działań. Mimo zerowych średnich kąta
lokalny defekt Bianchiego wyklucza zgodną drogę L5.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


open Real (pi)

namespace Cube

variable {u : SeedPair} {q : ℝ}

theorem wilson_zero (hq : q ≠ 0) : wilsonMagnetic q (potential q) = 0 := by
  have he : sineFlux q (potential q) = field (1 / q) := by
    funext a b x
    have hh : Real.sin (q * flux (potential q) a b x) = Real.sin (field (pi / 2) a b x) :=
      congrArg Real.Angle.sin (wrapped hq a b x)
    rw [sineFlux,wilsonSlope,hh,field,field]
    rcases field_values a b x with h | h | h <;> rw [h] <;> simp
    rw [neg_div,one_div]
  rw [wilsonMagnetic,he,div_zero]

theorem cap_zero (hq : q ≠ 0) : capMagnetic q (potential q) = 0 := by
  have he : capFaces q (potential q) = field (pi / 2 / q) := by
    funext a b x
    have hs : Real.sin (q * flux (potential q) a b x) = Real.sin (field (pi / 2) a b x) :=
      congrArg Real.Angle.sin (wrapped hq a b x)
    have hc : Real.cos (q * flux (potential q) a b x) = Real.cos (field (pi / 2) a b x) :=
      congrArg Real.Angle.cos (wrapped hq a b x)
    have hh : capSlope (q * flux (potential q) a b x) = field (pi / 2) a b x := by
      rw [capSlope,hs,hc,← capSlope,capSlope_exact (bound a b x)]
    rw [capFaces,hh,field,field,mul_div_assoc]
  rw [capMagnetic,he,div_zero]

theorem common (hu : normSq u = 1) (hq : q ≠ 0) (lam m r gY : ℝ) :
    let A := potential q
    axisCanonical u lam 1 m r gY q 0 (fun _ => A) 0 ∧
    principalCanonical u lam 1 m r gY q 0 (fun _ => A) 0 ∧
    capCanonical u lam 1 m r gY q 0 (fun _ => A) 0 ∧
    gaussLaw q 0 (embed u q A) 0 (constantHiggs u) 0 0 := by
  have hw := (wilson_vacuum_iff hu hq lam m r gY _).mpr (wilson_zero hq)
  obtain ⟨ho,_,_,hp⟩ := topology hu hq
  have h₁ := wilson_gradient hu hq (potential q)
  have h₂ := principal_chart_gradient hu hq ho
  have h₃ := cap_gradient hu hq (potential q)
  rw [wilson_zero hq] at h₁
  rw [hp] at h₂
  rw [cap_zero hq] at h₃
  have hm := (axis_tests_iff hu hq continuous_const (M := fun _ => 0) (fun _ => h₁)).mp hw
  refine ⟨hw,?_,?_,?_⟩
  · exact (axis_tests_iff hu hq continuous_const (M := fun _ => 0) (fun _ => h₂)).mpr hm
  · exact (axis_tests_iff hu hq continuous_const (M := fun _ => 0) (fun _ => h₃)).mpr hm
  · intro x K _
    simp [colourDivergence, colourPair, colourDensity, jrInner, diracInner, pairInner]

theorem no_open (hu : normSq u = 1) (hq : q ≠ 0) :
    ¬∃ A : LinkArray side, embed u q A = embed u q (potential q) ∧ openBranch q A := by
  rw [open_representative_iff hu hq (embed_stabilizes hu q (potential q))]
  exact fun ha => (topology hu hq).2.2.1 ha.2.1

theorem no_solution (hu : normSq u = 1) (hq : q ≠ 0) (m r gY : ℝ) :
    ¬∃ P : ℝ → LinkArray side, (∀ t, embed u q (P t) = embed u q (potential q)) ∧
      embeddedJRMaxwell u m r gY q 0 P 0 := by
  rintro ⟨P,he,hd⟩
  have hp : principalCanonical u 1 1 m r gY q 0 P 0 := by
    unfold principalCanonical onAxis
    rw [funext he]
    exact (common hu hq 1 m r gY).2.1
  exact no_open hu hq ⟨P 0,he 0,((principal_lift_iff hu hq hd).mp hp).1 0⟩

end Cube

end SeedCore.V5.B1Restrict
