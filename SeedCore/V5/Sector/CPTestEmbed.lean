import SeedCore.V5.Sector.CPTestSymmetries
import SeedCore.V5.Sector.CPTestQuarter

/-!
# Zgodność symetrii przy osadzeniu

Dla wszystkich pól L5, również przy niezerowym rzeczywistym A i E,
osadzenie 36A przeplata trzy konkretne odwzorowania. Każdy punkt stały
poniższych symetrii L5 daje więc punkt stały rzeczywistych przekształceń
w pełnej przestrzeni fizycznych danych SU(2).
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

variable {n : Fin 3 → ℕ} {u : SeedPair}

def push (hu : normSq u = 1) (q : ℝ) (s : State2 n) : Data n :=
  ⟨axisState u q (join u s.1.2 s.1.1) s.2.1 s.2.2,axis_physical hu _ _ _ _⟩

theorem turn_link (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    blochHiggs u * embed u q A a x * (blochHiggs u)ᴴ = embed u q A a x := by
  obtain ⟨hs,he⟩ := embed_stabilizes hu q A a x
  have hc := congrArg (· * embed u q A a x) he
  rw [Matrix.mul_assoc _ _ (embed u q A a x),hs.1,Matrix.mul_one] at hc
  rw [blochHiggs_hermitian,← hc,Matrix.mul_assoc,axis_square hu,Matrix.mul_one]

theorem turn_scalar (hu : normSq u = 1) :
    adj (axis_unitary hu) (fromSeed u) = fromSeed u := by
  apply Subtype.ext
  change blochHiggs u * blochHiggs u * (blochHiggs u)ᴴ = blochHiggs u
  rw [axis_square hu,blochHiggs_hermitian,Matrix.one_mul]

theorem turn_E (hu : normSq u = 1) (E : LinkArray n) (a : Fin 3) (x : Sites n) :
    blochHiggs u * axisLinks u E a x * (blochHiggs u)ᴴ = axisLinks u E a x := by
  rw [axisLinks,axisSite,Matrix.mul_smul,Matrix.smul_mul,axis_square hu,
    Matrix.one_mul,blochHiggs_hermitian]

theorem push_turn (hu : normSq u = 1) (q : ℝ) (s : State2 n) :
    turnH hu (push hu q s) = push hu q (axisTurn s) := by
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · exact funext fun a => funext (turn_link hu q s.2.1 a)
  · exact funext fun _ => turn_scalar hu
  · exact funext fun x => axis_on_mix hu (s.1.2 x) (s.1.1 x)
  · exact funext fun a => funext fun x => Subtype.ext (turn_E hu s.2.2 a x)
  · exact funext fun _ => map_zero (adjMap (axis_unitary hu))

variable [∀ a, NeZero (n a)]

theorem push_translation (hu : normSq u = 1) (q : ℝ) (d : Sites n) (s : State2 n) :
    (YMShift.pull d).onData (push hu q s) = push hu q (trans d s) := rfl

theorem push_halfAxis (hu : normSq u = 1) (q : ℝ) (i : Fin 3) (s : State2 n) :
    shiftH hu (half n i) (push hu q s) = push hu q (halfAxis i s) := by
  rw [shiftH,Function.comp_apply,push_translation,push_turn,halfAxis]

theorem reflect_U (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    YMParity.links (embed u q A) = embed u q (parityLinks A) := by
  funext a x
  simp only [YMParity.links,embed,hopf_adj hu,parityLinks,mirror,mul_neg]

theorem reflect_E (hu : normSq u = 1) (q : ℝ) (A E : LinkArray n) (a : Fin 3) (x : Sites n) :
    -((embed u q A a (mirror a x))ᴴ * axisLinks u E a (mirror a x) * embed u q A a (mirror a x)) =
      axisLinks u (parityLinks E) a x := by
  rw [axisLinks,axisSite,Matrix.mul_smul,Matrix.smul_mul,ad_axis_back hu]
  simp only [axisLinks,axisSite,parityLinks,mirror,Complex.ofReal_neg,neg_smul]

theorem push_spatial (hu : normSq u = 1) (q : ℝ) (s : State2 n) :
    (YMParity.pull (show (1 : ℝ)*1 = 1 by norm_num)).onData (push hu q s) =
      push hu q (SeedCore.V5.CPTest.spatial s) := by
  apply Subtype.ext
  refine Prod.ext (Prod.ext (reflect_U hu q s.2.1) (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · exact funext fun _ => one_smul ℝ (fromSeed u)
  · funext x
    exact onSpin_mix betaSpin_linear u (s.1.2 (paritySite x)) (s.1.1 (paritySite x))
  · funext a x
    apply Subtype.ext
    simp only [Pull.onData,Pull.act,YMParity.pull,YMParity.mom,YMParity.backward_val]
    exact reflect_E hu q s.2.1 s.2.2 a x
  · exact funext fun _ => one_smul ℝ (0 : Color)

theorem push_parityAxis (hu : normSq u = 1) (q : ℝ) (s : State2 n) :
    spaceH hu (push hu q s) = push hu q (parityAxis s) := by
  rw [spaceH,Function.comp_apply,push_spatial,push_turn,parityAxis]

theorem push_gauss (hu : normSq u = 1) (q : ℝ) (s : State2 n) :
    (∀ x, G q (push hu q s).val x = 0) ↔
      gaussLaw q 0 (embed u q s.2.1) (axisLinks u s.2.2) (constantHiggs u) 0
        (join u s.1.2 s.1.1) :=
  G_iff _ (push hu q s).property

end SeedCore.V5.CPTest
