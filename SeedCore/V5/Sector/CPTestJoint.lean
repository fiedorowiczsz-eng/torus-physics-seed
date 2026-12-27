import SeedCore.V5.Sector.CPTestCombined
import SeedCore.V5.Sector.CPTestIntersect

/-!
# Półokres z H oraz parzystość z H jednocześnie

Przy gY = 0 obie symetrie zachowują cały ruch nieabelowy z danymi
warstwowymi. Pełny Gauss jest zerowy, a mimo to ruch opuszcza oś.
Przy dowolnym gY ten sam argument działa dla samego półokresu z H.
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
open SeedCore.V5.B1Restrict (ActionGradient wilson_gradient cap_gradient)
open SeedCore.V5.B1General (full_dynamics)

namespace Joint

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {W : Links n → ℝ} {q : ℝ}

structure Breaks (hu : normSq u = 1) (i : Fin 3) (c : Couplings)
    (W : Links n → ℝ) (q : ℝ) (z : ℝ → Data n) : Prop where
  initial : z 0 = push hu q (striped n i)
  solves : motion c W q (fun t => (z t).val)
  unique : ∀ y : ℝ → Phase n, y 0 = (push hu q (striped n i)).val →
    motion c W q y → y = fun t => (z t).val
  shifted : ∀ t, shiftH hu (half n i) (z t) = z t
  inverted : c.gY = 0 → ∀ t, spaceH hu (z t) = z t
  constraint : ∀ t x, G q (z t).val x = 0
  electric : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬∃ E, unpack (z t).val.2.1 = axisLinks u E
  links : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ ¬∃ A, (z t).val.1.1 = embed u q A

theorem escape (hu : normSq u = 1) (i : Fin 3) (he : Even (n i)) (c : Couplings)
    (hq : q ≠ 0) (hW : C11 W) (hf : FacesOnly W)
    {Z : LinkArray n} (hw : ActionGradient u q W 0 Z) :
    ∃ z, Breaks hu i c W q z := by
  let s := push hu q (striped n i)
  obtain ⟨y,h₀,hm,huq,_,_,hG,_⟩ := full_dynamics hW hf.gauge hq c 0 s.val s.property
  have hp := ((conjugacy hq (regular_correction hW q)).mp hm).1
  let z : ℝ → Data n := fun t => ⟨y t,hp t⟩
  have hi : z 0 = push hu q (striped n i) := Subtype.ext h₀
  have hd : motion c W q (fun t => (z t).val) := hm
  have hU : (y 0).1.1 = embed u q 0 := by rw [h₀]; rfl
  have hE : unpack (y 0).2.1 = axisLinks u 0 := by rw [h₀]; rfl
  have hH : asMatrices (y 0).1.2.1 = constantHiggs u := by rw [h₀]; rfl
  have hj : ¬currentAligned u c.r (y 0).1.1 (y 0).1.2.2 := by
    rw [h₀]
    exact bands_not_aligned hu i c.r q 0
  have hb := Escape.breaks_axis hu hq hw hm hU hE hH hj
  refine ⟨z,hi,hd,huq,?_,?_,?_,hb.1,hb.2⟩
  · apply (full_shiftH hq hW hf c hu (half n i)).fixed hW hq hd
    rw [hi,push_halfAxis,striped,bands_fixed i he]
  · intro hg
    apply (full_spaceH hq hW hf hu hg).fixed hW hq hd
    rw [hi,push_parityAxis,striped_parity i he]
  · exact fun t x => (hG t x).trans ((push_gauss hu q (striped n i)).mpr
      (striped_gauss hu i q) x)

theorem wilson_and_cap (hu : normSq u = 1) (i : Fin 3) (he : Even (n i))
    (c : Couplings) (hq : q ≠ 0) :
    (∃ z, Breaks (n := n) hu i c (wilsonEnergy q) q z) ∧
    (∃ z, Breaks (n := n) hu i c (capEnergy q) q z) :=
  ⟨escape hu i he c hq (regular_wilson q) (faces_wilson q) (wilson_gradient hu hq 0),
    escape hu i he c hq (regular_cap q) (faces_cap q) (cap_gradient hu hq 0)⟩

end Joint
end SeedCore.V5.CPTest
