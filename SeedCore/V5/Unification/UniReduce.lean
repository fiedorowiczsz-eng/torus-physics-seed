import SeedCore.V5.Unification.UniPullback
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

open SeedCore.V5.B1Restrict (linkPair linkPair_separates)

variable {n : Fin 3 → ℕ}

theorem symplectic_join (P D Q F : DiracField n) :
    spinArea (join pole P D) (join pole Q F) = signedArea P Q + signedArea D F := by
  simp only [spinArea_apply,join,jrInner_mix pole_unit,Complex.add_im,
    Finset.sum_add_distrib,signedArea,mul_add]

theorem signedArea_nondeg {P D Q F : DiracField n}
    (h : ∀ U V, signedArea P U + signedArea D V = signedArea Q U + signedArea F V) :
    P = Q ∧ D = F := by
  have he : join pole P D = join pole Q F := by
    apply spinArea_ext
    intro W
    obtain ⟨⟨U,V⟩,rfl⟩ := (fieldEquiv pole_unit).surjective W
    change spinArea (join pole P D) (join pole U V) =
      spinArea (join pole Q F) (join pole U V)
    rw [symplectic_join,symplectic_join,h]
  exact Prod.mk.inj ((fieldEquiv pole_unit).injective (a₁ := (P,D)) (a₂ := (Q,F)) he)

theorem realPair_ext {f g : Sites n → ℝ} (h : ∀ p, realPair f p = realPair g p) : f = g := by
  classical
  funext x
  simpa [realPair] using h (fun y => if y = x then 1 else 0)

theorem reduced_nondeg {X Y : RadialState n}
    (h : ∀ V, reducedForm X V = reducedForm Y V) : X = Y := by
  have hs : X.1 = Y.1 := by
    refine Prod.ext_iff.mpr (signedArea_nondeg fun p d => ?_)
    simpa [reducedForm,realPair,linkPair] using h ((p,d),0,0)
  have he : X.2.1.2 = Y.2.1.2 := by
    apply linkPair_separates
    intro A
    have hz (p : LinkArray n) : linkPair 0 p = 0 := by simp [linkPair]
    simpa [reducedForm,hs,realPair,hz] using h (0,(A,0),0)
  have ha : X.2.1.1 = Y.2.1.1 := by
    apply linkPair_separates
    intro E
    simpa [reducedForm,hs,he,realPair] using h (0,(0,E),0)
  have hp : X.2.2.1 = Y.2.2.1 := by
    apply realPair_ext
    intro φ
    have hz (p : Sites n → ℝ) : realPair p 0 = 0 := by simp [realPair]
    simpa [reducedForm,hs,he,ha,hz] using h (0,0,0,φ)
  have hm : X.2.2.2 = Y.2.2.2 := by
    apply realPair_ext
    intro πh
    simpa [reducedForm,hs,he,ha,hp] using h (0,0,πh,0)
  exact Prod.ext hs (Prod.ext (Prod.ext ha he) (Prod.ext hp hm))

theorem toDir_injective : Function.Injective (toDir (n := n)) := by
  intro X Y h
  let c : Couplings := zeroMass 0 le_rfl
  apply reduced_nondeg
  intro V
  rw [← pullback c .chiral 1 0,← pullback c .chiral 1 0 Y,h]

variable [∀ a, NeZero (n a)]

def ReducedEquation (c : Couplings) (b : Mode) (q : ℝ) (s X : RadialState n) : Prop :=
  ∀ Y : RadialState n, HasDerivAt
    (fun t : ℝ => energy (quartet c b q) (toWorld (s + t • Y))) (reducedForm X Y) 0

/-- When the full generator is tangent at s, it is the lift of the
unique generator for the pulled-back energy and form. -/
theorem reduced_generator (c : Couplings) (b : Mode) (q : ℝ) (s X : RadialState n)
    (ht : generator (quartet c b q) (toWorld s) = toDir X) :
    ∀ Z : RadialState n, ReducedEquation c b q s Z ↔ Z = X := by
  have he : ReducedEquation c b q s X := by
    intro Y
    have hu : toWorld (s + (0 : ℝ) • Y) = toWorld s := by simp
    have hd := lifted_rate s Y
    have hv : HasDerivAt (fun t : ℝ => toWorld (s + t • Y))
        (embedDir (toWorld (s + (0 : ℝ) • Y)) (toDir Y)) 0 := by rw [hu]; exact hd
    have hw := directional_energy (quartet c b q) hv
    rw [hu,ht,pullback] at hw
    exact hw
  intro Z
  exact ⟨fun hz => reduced_nondeg fun Y => (hz Y).unique (he Y),fun h => h.symm ▸ he⟩

end SeedCore.V5.Product
