import SeedCore.V5.Charge.ChargeCForms
import SeedCore.V5.Charge.ChargeCCharacter
import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Ciągłe unitarne działanie (ℝ,+) na jednym dublecie JR

Wyznaczenie dwóch rzeczywistych wag za pomocą dwóch stałych wektorów
testowych. Nie zakładamy postaci wykładniczej ani generatora. Zgodność
z hamiltonianem sprowadzamy do udowodnionej postaci normalnej.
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
open SeedCore.L5_EmbeddedJRMaxwell (jrInner_conj)

/-- Działanie w jednym węźle. Nie utożsamiamy izometrii JR z normą
supremum używaną przez instancje topologiczne na produktach. -/
structure RealAction (R : ℝ → Internal) : Prop where
  start : ∀ X, R 0 X = X
  add : ∀ t s X, R (t+s) X = R t (R s X)
  unitary : ∀ t X Y, jrInner (R t X) (R t Y) = jrInner X Y
  cont : ∀ X, Continuous fun t => R t X

def leftProbe : IsoSpinor := ![((1,0),0),0]
def rightProbe : IsoSpinor := ![(0,(1,0)),0]

theorem left_unit : jrInner leftProbe leftProbe = 1 := by
  simp [jrInner, Fin.sum_univ_two, diracInner, pairInner, leftProbe]

theorem right_unit : jrInner rightProbe rightProbe = 1 := by
  simp [jrInner, Fin.sum_univ_two, diracInner, pairInner, rightProbe]

theorem chiral_left (l d : ℂ) : chiral l d leftProbe = l • leftProbe := by
  funext i
  fin_cases i <;> simp [chiral_apply, leftProbe, onSpin, weylScale]

theorem chiral_right (l d : ℂ) : chiral l d rightProbe = d • rightProbe := by
  funext i
  fin_cases i <;> simp [chiral_apply, rightProbe, onSpin, weylScale]

theorem unit_inner_cancel {X : IsoSpinor} (hX : jrInner X X = 1)
    {z w : ℂ} (e : z • X = w • X) : z = w := by
  simpa only [jrInner_smul,hX,mul_one] using congrArg (jrInner X) e

theorem chiral_unique {l d a b : ℂ} (h : chiral l d = chiral a b) : l = a ∧ d = b := by
  constructor
  · apply unit_inner_cancel left_unit
    rw [← chiral_left l d, ← chiral_left a b, h]
  · apply unit_inner_cancel right_unit
    rw [← chiral_right l d, ← chiral_right a b, h]

variable {R : ℝ → Internal} {m r g : ℝ}

/-- Każda wspólna linia własna daje charakter ciągły. -/
theorem RealAction.character (h : RealAction R) {X : IsoSpinor} (hX : jrInner X X = 1)
    {c : ℝ → ℂ} (hXc : ∀ t, R t X = c t • X) : Character c := by
  constructor
  · apply unit_inner_cancel hX
    rw [← hXc, h.start, one_smul]
  · intro t s
    apply unit_inner_cancel hX
    rw [← hXc, h.add, hXc s, map_smul, hXc, smul_smul, mul_comm]
  · intro t
    have e := h.unitary t X X
    rw [hXc, jrInner_smul, ← jrInner_conj, jrInner_smul, hX, mul_one, mul_comm] at e
    exact e
  · have hc : Continuous (fun Y : IsoSpinor => jrInner X Y) := by
      simp only [jrInner, Fin.sum_univ_two, diracInner, pairInner]
      fun_prop
    simpa only [Function.comp_def, hXc, jrInner_smul, hX, mul_one] using hc.comp (h.cont X)

/-- Działanie dwóch ładunków Weyla. -/
def chiralAction (qL qR : ℝ) (t : ℝ) : Internal := chiral (phase qL t) (phase qR t)

theorem chiralAction_unique {l d a b : ℝ} (h : chiralAction l d = chiralAction a b) :
    l = a ∧ d = b := by
  have he (t : ℝ) := chiral_unique (congrFun h t)
  exact ⟨phase_unique fun t => (he t).1,phase_unique fun t => (he t).2⟩

/-- Istnienie i jednoznaczność rzeczywistych wag dla obu części Weyla.
Zapis R = chiralAction jest równością na całym (ℝ,+). -/
theorem RealAction.classify (h : RealAction R) (hf : ∀ t, NormalForm m r g (R t)) :
    ∃! q : ℝ × ℝ, R = chiralAction q.1 q.2 ∧
      (q.1 = q.2 ∨ (m = 0 ∧ r = 0 ∧ g = 0)) := by
  choose l d hd using hf
  have he (t : ℝ) : R t = chiral (l t) (d t) := LinearMap.ext (hd t).1
  obtain ⟨a,ha,_⟩ := (h.character left_unit (c := l) (by
    intro t; rw [he, chiral_left])).classify
  obtain ⟨b,hb,_⟩ := (h.character right_unit (c := d) (by
    intro t; rw [he, chiral_right])).classify
  have hR : R = chiralAction a b := by
    funext t
    rw [he, ha, hb]
    rfl
  refine ⟨(a,b), ⟨hR,?_⟩, ?_⟩
  · apply or_iff_not_imp_right.mpr
    intro hnd
    exact phase_unique fun t => (ha t).symm.trans (((hd t).2.resolve_right hnd).trans (hb t))
  · intro q hq
    have hw := chiralAction_unique (hq.1.symm.trans hR)
    exact Prod.ext hw.1 hw.2

theorem RealAction.common (h : RealAction R) (hf : ∀ t, NormalForm m r g (R t))
    (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0) : ∃! q : ℝ, R = chiralAction q q := by
  obtain ⟨⟨a,b⟩,⟨he,hd⟩,_⟩ := h.classify hf
  have hab : a = b := hd.resolve_right (by rintro ⟨rfl,rfl,rfl⟩; simp at hnd)
  subst b
  exact ⟨a,he,fun q hq => (chiralAction_unique (hq.symm.trans he)).1⟩

end SeedCore.V5.ChargeC
