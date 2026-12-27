import SeedCore.V5.Sector.CPTestEmbed
import SeedCore.V5.Sector.CPTestEscape

/-!
# Wspólny punkt stały i ucieczka z osi w dynamice 36A

Start od neutralnej pary P = C D. Przez cały ruch zachodzą parzystość
z H, każda translacja, pełny Gauss bez tła i dodatniość liczby materii.
Mimo to pochodna poprzecznego pędu wynosi 4q w chwili początkowej.
Nie ma dodatniego przedziału, na którym łącza pozostałyby osiowe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1General (motion total regular_cap regular_wilson regular_correction
  rescale correction conjugacy scale_total global_zero)
open SeedCore.V5.B1Bridge (units dilate)
open SeedCore.V5.B1Restrict (wilsonEnergy capEnergy faceSum)
open SeedCore.V5.B1Bridge (axisState axis_physical G G_iff)
open SeedCore.V5.B1Restrict (axisLinks axisSite axis_square ad_axis_back
  gaussLaw densityAligned currentAligned scalarBalanced constantHiggs)
open SeedCore.L5_DiracMaxwellTwoSpecies (State2)
open scoped Fin.CommRing

open Filter
open scoped Topology
open SeedCore.V5.B1Bridge (unpack)
open SeedCore.V5.B1Restrict (edgePair edgeTest transverse ActionGradient startsAtPole
  wilson_gradient cap_gradient)
open SeedCore.V5.B1Change (Invariant)
open SeedCore.V5.B1General (full_dynamics)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {W : Links n → ℝ} {q : ℝ}

theorem FacesOnly.gauge (h : FacesOnly W) : Invariant W := by
  intro g U
  exact h _ _ fun a b => ⟨Equiv.refl _,
    wilsonPlaquetteAction_gauge_invariant g.val g.unitary U a b⟩

namespace Escape

def start (n : Fin 3 → ℕ) (q : ℝ) : Data n := push pole_unit q (orbit 0 0)

omit [∀ a, NeZero (n a)] in
theorem starts {z : ℝ → Phase n} (h : z 0 = (start n q).val) :
    startsAtPole q spin (fun t => (z t).1.1) (fun t => unpack (z t).2.1)
      (fun t => asMatrices (z t).1.2.1) (fun t => asMatrices (z t).2.2)
      (fun t => (z t).1.2.2) := by
  simp only [startsAtPole,h]
  refine ⟨rfl,?_,rfl,rfl,initial_spin 0⟩
  change axisLinks pole (0 : LinkArray n) = 0
  funext a x
  simp [axisLinks,axisSite]

theorem start_gauss (q : ℝ) : ∀ x, G q (start n q).val x = 0 :=
  (push_gauss pole_unit q (orbit 0 0)).mpr (orbit_gauss pole_unit 0 0 q 0)

theorem start_positive (q : ℝ) : 0 < number (start n q).val.1.2.2 := by
  refine Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty
  change 0 < jrDensity (mix pole (C (restD 0 0) x) (restD 0 0 x))
  rw [jrDensity_mix pole_unit,(restD_density 0 0 x).1,(restD_density 0 0 x).2]
  norm_num

structure Escaping (c : Couplings) (W : Links n → ℝ) (q : ℝ) (z : ℝ → Data n) : Prop where
  initial : z 0 = start n q
  solves : motion c W q (fun t => (z t).val)
  unique : ∀ y : ℝ → Phase n, y 0 = (start n q).val → motion c W q y → y = fun t => (z t).val
  fixed : ∀ t, spaceH pole_unit (z t) = z t
  translated : ∀ d t, (YMShift.pull d).onData (z t) = z t
  gauss : ∀ t x, G q (z t).val x = 0
  positive : ∀ t, 0 < number (z t).val.1.2.2
  rate : ∀ x, HasDerivAt (fun t => edgePair (edgeTest 0 x transverse)
    (unpack (z t).val.2.1)) (q * 4) 0
  electric : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬∃ E, unpack (z t).val.2.1 = axisLinks pole E
  links : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ ¬∃ A, (z t).val.1.1 = embed pole q A

theorem escape {c : Couplings} (hg : c.gY = 0) (hq : q ≠ 0) (hW : C11 W)
    (hf : FacesOnly W) {Z : LinkArray n} (hw : ActionGradient pole q W 0 Z) :
    ∃ z, Escaping c W q z := by
  obtain ⟨y,h₀,hm,hu,_,hn,hG,_⟩ :=
    full_dynamics hW hf.gauge hq c 0 (start n q).val (start n q).property
  have hp := ((conjugacy hq (regular_correction hW q)).mp hm).1
  let z : ℝ → Data n := fun t => ⟨y t,hp t⟩
  have hi : z 0 = start n q := Subtype.ext h₀
  have hd : motion c W q (fun t => (z t).val) := hm
  have hs := starts h₀
  refine ⟨z,hi,hd,hu,?_,?_,fun t x => (hG t x).trans (start_gauss q x),
    fun t => (hn t).symm ▸ start_positive q,transverse_speed hw hm hs,
    (pair_leaves hq hw hm hs).1,(pair_leaves hq hw hm hs).2⟩
  · apply (full_spaceH hq hW hf pole_unit hg).fixed hW hq hd
    rw [hi,start,push_parityAxis,(orbit_fixed 0 0).1]
  · intro d
    apply (full_translation hq hW hf c d).fixed hW hq hd
    rw [hi,start,push_translation,(orbit_fixed 0 0).2 d]

/-- Ten sam stan początkowy obala obie proponowane redukcje przez symetrię. -/
theorem wilson_and_cap {c : Couplings} (hg : c.gY = 0) (hq : q ≠ 0) :
    (∃ z, Escaping (n := n) c (wilsonEnergy q) q z) ∧
    (∃ z, Escaping (n := n) c (capEnergy q) q z) :=
  ⟨escape hg hq (regular_wilson q) (faces_wilson q) (wilson_gradient pole_unit hq 0),
    escape hg hq (regular_cap q) (faces_cap q) (cap_gradient pole_unit hq 0)⟩

end Escape
end SeedCore.V5.CPTest
