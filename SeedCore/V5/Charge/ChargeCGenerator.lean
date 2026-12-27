import SeedCore.V5.Charge.ChargeCAction

/-!
# Generatory i ostrość klasyfikacji chiralnej

Prędkość działania to iQX. Dwie wartości własne Q są rzeczywiste
zarówno przy zadanej hermitowskości, jak i dla generatora otrzymanego
z ciągłego działania unitarnego. Jawne działanie chiralne realizuje
wszystkie wagi w dopuszczonym przypadku.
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

/-- Generator w konwencji działania gaugeSpinor. -/
def Generates (R : ℝ → Internal) (Q : Internal) : Prop :=
  ∀ X, HasDerivAt (fun t => R t X) (Complex.I • Q X) 0

def HermitianCharge (Q : Internal) : Prop :=
  ∀ X Y, star (jrInner X (Q Y)) = jrInner Y (Q X)

theorem Generates.unique {R : ℝ → Internal} {Q P : Internal} (h : Generates R Q)
    (k : Generates R P) : Q = P := by
  apply LinearMap.ext
  exact fun X => (smul_right_inj Complex.I_ne_zero).mp ((h X).unique (k X))

/-- Ustalona postać normalna + hermitowskość wystarczają bez
przyjmowania działania skończonego. -/
theorem real_normal_form {m r g : ℝ} {Q : Internal}
    (hf : NormalForm m r g Q) (hh : HermitianCharge Q) :
    ∃ l d : ℝ, Q = chiral l d ∧ (l = d ∨ (m = 0 ∧ r = 0 ∧ g = 0)) := by
  obtain ⟨l,d,he,hs⟩ := hf
  have hc : Q = chiral l d := LinearMap.ext he
  have hl := hh leftProbe leftProbe
  have hd := hh rightProbe rightProbe
  rw [hc, chiral_left, jrInner_smul, left_unit, mul_one] at hl
  rw [hc, chiral_right, jrInner_smul, right_unit, mul_one] at hd
  refine ⟨l.re,d.re,?_,hs.imp_left (congrArg Complex.re)⟩
  rw [star_fixed_real hl, star_fixed_real hd, hc]

theorem real_scalar_generator {m r g : ℝ} {Q : Internal}
    (hf : NormalForm m r g Q) (hh : HermitianCharge Q) (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0) :
    ∃! q : ℝ, ∀ X, Q X = (q : ℂ) • X := by
  obtain ⟨l,d,he,hs⟩ := real_normal_form hf hh
  have hd : l = d := hs.resolve_right (by rintro ⟨rfl,rfl,rfl⟩; simp at hnd)
  subst d
  refine ⟨l,fun X => ?_,fun q hq => ?_⟩
  · rw [he, chiral_same]
  · have eq := hq leftProbe
    rw [he, chiral_same] at eq
    exact Complex.ofReal_injective (unit_inner_cancel left_unit eq.symm)

theorem chiral_generator (l d : ℝ) :
    Generates (chiralAction l d) (chiral (l : ℂ) (d : ℂ)) := by
  intro X
  apply hasDerivAt_pi.mpr
  intro i
  have hk (q : ℝ) (p : SeedPair) :
      HasDerivAt (fun t => phase q t • p) (Complex.I • ((q : ℂ) • p)) 0 := by
    refine ((phase_rate q 0).smul_const p).congr_deriv ?_
    rw [(phase_character q).start, mul_one, mul_smul]
  exact (hk l (X i).1).prodMk (hk d (X i).2)

theorem chiral_hermitian (l d : ℝ) : HermitianCharge (chiral (l : ℂ) (d : ℂ)) := by
  intro X Y
  simp only [jrInner, chiral_apply, onSpin, weylScale, diracInner, pairInner_smul_right,
    star_sum, star_add, star_mul', pairInner_conj, Complex.star_def, Complex.conj_ofReal]

theorem chiral_action_real (l d : ℝ) : RealAction (chiralAction l d) where
  start X := by
    rw [chiralAction, (phase_character l).start, (phase_character d).start, chiral_same, one_smul]
  add t s X := by
    funext i
    apply Prod.ext <;>
      simp only [chiralAction, chiral_apply, onSpin, weylScale, (phase_character l).add,
        (phase_character d).add, mul_smul]
  unitary t X Y := by
    have hu (q : ℝ) : phase q t * star (phase q t) = 1 := by
      rw [mul_comm,(phase_character q).unitary]
    simp only [chiralAction, chiral_apply, jrInner, onSpin, weylScale, diracInner,
      pairInner_smul_left, pairInner_smul_right, ← mul_assoc, hu, one_mul]
  cont X := continuous_pi fun i =>
    ((phase_character l).cont.smul continuous_const).prodMk
      ((phase_character d).cont.smul continuous_const)

theorem chiral_normal {l d m r g : ℝ}
    (hs : l = d ∨ (m = 0 ∧ r = 0 ∧ g = 0)) (t : ℝ) :
    NormalForm m r g (chiralAction l d t) :=
  ⟨_,_,fun _ => rfl, hs.imp_left fun h => congrArg (fun q => phase q t) h⟩

theorem chiral_trivial (t : ℝ) (X : IsoSpinor) : chiralAction 0 0 t X = X := by
  rw [chiralAction, chiral_same, phase_zero, one_smul]

variable {m r g : ℝ} {R : ℝ → Internal}

/-- Lewe działanie różniczkuje się do iQ na całym dublecie. -/
theorem RealAction.generator (h : RealAction R) (hf : ∀ t, NormalForm m r g (R t)) :
    ∃! Q : Internal, Generates R Q ∧ HermitianCharge Q ∧ NormalForm m r g Q := by
  obtain ⟨⟨a,b⟩,⟨he,hd⟩,_⟩ := h.classify hf
  have hg : Generates R (chiral (a : ℂ) (b : ℂ)) := he.symm ▸ chiral_generator a b
  refine ⟨_,⟨hg,chiral_hermitian a b,?_⟩,fun _ hk => hk.1.unique hg⟩
  exact ⟨(a : ℂ),(b : ℂ),fun _ => rfl,hd.imp_left (congrArg Complex.ofReal)⟩

/-- Równoczesne wyznaczenie grupy oraz rzeczywistego generatora. -/
theorem RealAction.scalar_generator (h : RealAction R)
    (hf : ∀ t, NormalForm m r g (R t)) (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0) :
    ∃! q : ℝ, R = chiralAction q q ∧ Generates R (chiral (q : ℂ) (q : ℂ)) := by
  obtain ⟨q,hq,hu⟩ := h.common hf hnd
  exact ⟨q,⟨hq,hq.symm ▸ chiral_generator q q⟩,fun t ht => hu t ht.1⟩

end SeedCore.V5.ChargeC
