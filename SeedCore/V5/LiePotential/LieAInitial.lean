import SeedCore.V5.LiePotential.LieAFixed
import SeedCore.V5.LiePotential.LieAInvariant

/-!
# Niezmienniczość osi z warunku tylko w chwili początkowej

Ta sama symetria działa na Hamiltonianie ograniczonym. Jednoznaczność
ruchu ograniczonego wymusza zanik obu poprzecznych składowych prądu.
Dla gY = 0 w minimum potencjału trajektoria ograniczona daje więc
rozwiązanie także wśród wszystkich trajektorii pełnego układu.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (densityAligned currentAligned scalarBalanced spinPair
  gauss_axis_iff gaussLaw axisSite axisLinks constantHiggs)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {q : ℝ} {y : ℝ → JRState n}

namespace Grading

variable (T : Grading n c)

def reducedSymmetry (u : SeedPair) (s : JRState n) : JRState n :=
  (T.spinSymmetry u s.1, s.2)

theorem reduced_symmetry (hu : normSq u = 1) (hd : Reduced c u q y) :
    Reduced c u q (fun t => T.reducedSymmetry u (y t)) := by
  have hh := (hamilton_axis_iff hu c q (fun t => (y t).1) (fun t => (y t).2.1)
    (fun t => (y t).2.2)).mpr hd
  apply (hamilton_axis_iff hu c q (fun t => T.spinSymmetry u (y t).1) (fun t => (y t).2.1)
    (fun t => (y t).2.2)).mp
  intro t
  obtain ⟨v,V,Z,hψ,ha,he,hs,hf⟩ := hh t
  refine ⟨T.spinSymmetry u v,V,Z,
    (T.spinSymmetry u).hasFDerivAt.comp_hasDerivAt t hψ,ha,he,?_,?_⟩
  · intro X
    obtain ⟨D,rfl⟩ := (show Function.Involutive (T.spinSymmetry u) from
      T.spin_involution hu).surjective X
    have hX : spinPair (T.spinSymmetry u D) (Complex.I • T.spinSymmetry u v) =
        spinPair D (Complex.I • v) := by
      simp only [spinPair, Pi.smul_apply, jrInner_smul, T.spin_inner hu]
    simp only [← map_smul, ← map_add, T.axis_energy hu, hX]
    exact hs D
  · intro D F
    simp only [T.axis_energy hu]
    exact hf D F

theorem reduced_fixed (hu : normSq u = 1) (hd : Reduced c u q y)
    (h₀ : T.spinSymmetry u (y 0).1 = (y 0).1) (t : ℝ) :
    T.spinSymmetry u (y t).1 = (y t).1 := by
  have he := (reduced_global hu c q (y 0)).unique
    ⟨show T.reducedSymmetry u (y 0) = y 0 from Prod.ext h₀ rfl,
      T.reduced_symmetry hu hd⟩ ⟨rfl,hd⟩
  exact congrArg Prod.fst (congrFun he t)

theorem fixed_lift_iff (hu : normSq u = 1) (hd : Reduced c u q y)
    (h₀ : T.spinSymmetry u (y 0).1 = (y 0).1) :
    orbit c q (axisLift u (y 0)) = (fun t => axisLift u (y t)) ↔
      ∀ t, scalarBalanced u c.lam c.v c.gY (y t).1 := by
  constructor
  · intro h
    exact ((orbit_lift_iff hu hd).mp h).2
  · intro hs
    exact hd.lift_orbit hu
      (fun t => (T.aligned hu (T.reduced_fixed hu hd h₀ t) q _).2) hs rfl

/-- Symetria i bilans w minimum wystarczają bez hipotez czasowych,
także dla danych z obiema gałęziami i dowolnym rzeczywistym strumieniem. -/
theorem initial_data (hu : normSq u = 1) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (q : ℝ) (s : JRState n)
    (h₀ : T.spinSymmetry u s.1 = s.1) :
    ∃ z : ℝ → JRState n, z 0 = s ∧ Reduced c u q z ∧
      orbit c q (axisLift u s) = (fun t => axisLift u (z t)) ∧
      ∀ t, T.spinSymmetry u (z t).1 = (z t).1 ∧ densityAligned u (z t).1 ∧
        currentAligned u c.r (embed u q (z t).2.1) (z t).1 ∧
        scalarBalanced u c.lam c.v c.gY (z t).1 := by
  obtain ⟨z,⟨hz,hd⟩,_⟩ := reduced_global hu c q s
  have hi : T.spinSymmetry u (z 0).1 = (z 0).1 := by rw [hz]; exact h₀
  refine ⟨z,hz,hd,?_,?_⟩
  · rw [← hz, T.fixed_lift_iff hu hd hi]
    exact fun _ => balance_at_minimum (c := c) hu hg hv _
  · intro t
    have ht := T.reduced_fixed hu hd hi t
    obtain ⟨hρ,hj⟩ := T.aligned hu ht q (z t).2.1
    exact ⟨ht,hρ,hj,balance_at_minimum (c := c) hu hg hv _⟩

/-- Przy zgodnym Gaussie na starcie propagują się również wszystkie
trzy testy 36A. Tutaj q ≠ 0 dla równoważności z pełnym rozkładem 36A. -/
theorem fixed_gauss (hu : normSq u = 1) (hq : q ≠ 0) (hd : Reduced c u q y)
    (h₀ : T.spinSymmetry u (y 0).1 = (y 0).1)
    (b : Sites n → ℝ) (hG : jrGauss u q b (y 0) = 0) (t : ℝ) :
    gaussLaw q (axisSite u b) (embed u q (y t).2.1) (axisLinks u (y t).2.2)
      (constantHiggs u) 0 (y t).1 :=
  (gauss_axis_iff hu hq b _ _ _).mpr ⟨(hd.gauss hu b t 0).trans hG,
    (T.aligned hu (T.reduced_fixed hu hd h₀ t) q (y t).2.1).1⟩

end Grading
end SeedCore.V5.LieA
