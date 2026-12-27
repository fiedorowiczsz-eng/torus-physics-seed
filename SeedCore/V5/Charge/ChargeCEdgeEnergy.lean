import SeedCore.V5.Charge.ChargeCRealLinear
import SeedCore.V5.Charge.ChargeCRigidity

/-!
# Od niezmienniczości energii JR do rzeczywistej liniowości

Zmieniamy wyłącznie jedno łącze z I na −I. Dla dowolnego węzła
na torusie o co najmniej dwóch punktach istnieje oś, na której obaj
sąsiedzi są różni od tego węzła. Mogą być tym samym węzłem między sobą.
Zerowy potencjał abelowy wystarcza do tego testu.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ}
variable {Φ : Sites n → Mat2} {V : DoubletField n → ℝ}
variable {F : Sites n → IsoSpinor → IsoSpinor}

/-- V zawiera dowolne składniki niezależne od U. Człony niezależne
od materii można wcześniej odjąć po obydwu stronach. -/
def PreservesFamily (m r g : ℝ) (Φ : Sites n → Mat2) (V : DoubletField n → ℝ)
    (F : Sites n → IsoSpinor → IsoSpinor) : Prop :=
  ∀ U : NonAbelianLinks n 2, (∀ a x, IsSU2Mat (U a x)) → ∀ Ψ : DoubletField n,
    jrEnergy m r g U Φ (fun x => F x (Ψ x)) + V (fun x => F x (Ψ x)) =
      jrEnergy m r g U Φ Ψ + V Ψ

theorem nonloop_at {x y : Sites n} (hxy : x ≠ y) (z : Sites n) :
    ∃ a, after a z ≠ z := by
  by_contra! h
  have he (v : Sites n) (a : Fin 3) : after a v = v := by
    have hz := congrFun (h a) a
    rw [after,Function.update_self] at hz
    have hc : (1 : Fin (n a)) = 0 := add_left_cancel (hz.trans (add_zero _).symm)
    funext b
    by_cases hab : b = a
    · subst b
      rw [after,Function.update_self,hc,add_zero]
    · rw [after,Function.update_of_ne hab]
  have hid := constant_on_torus (fun v : Sites n => v) he
  exact hxy ((hid x).trans (hid y).symm)

theorem flip_energy (m r g : ℝ) (Φ : Sites n → Mat2) (Ψ : DoubletField n)
    (a : Fin 3) (x : Sites n) :
    jrEnergy m r g (replaceLink (fun _ _ => 1) a x (-1)) Φ Ψ =
      jrEnergy m r g (fun _ _ => 1) Φ Ψ - 2 * (jrBond r a 1 (Ψ x) (Ψ (after a x))).re := by
  have he : jrBond r a (-1) (Ψ x) (Ψ (after a x)) = -jrBond r a 1 (Ψ x) (Ψ (after a x)) := by
    rw [jrBond,jrBond,act_negative,← neg_one_smul ℂ (isoActSpinor _ _),jrInner_smul,neg_one_mul]
  rw [jrEnergy_replace,bondAt,he,Complex.neg_re]
  ring

theorem PreservesFamily.bond (h : PreservesFamily m r g Φ V F)
    {a : Fin 3} {x : Sites n} (hx : after a x ≠ x) (X Y : IsoSpinor) :
    (jrBond r a 1 (F x X) (F (after a x) Y)).re = (jrBond r a 1 X Y).re := by
  let Ψ := fun z => if z = x then X else Y
  have hU : ∀ b y, IsSU2Mat (replaceLink (n := n) (fun _ _ => 1) a x (-1) b y) := by
    intro b y
    unfold replaceLink
    split_ifs
    · exact negative_su2 identity_su2
    all_goals exact identity_su2
  have h₁ := h _ hU Ψ
  have h₀ := h (fun _ _ => 1) (fun _ _ => identity_su2) Ψ
  rw [flip_energy,flip_energy,show Ψ x = X from ite_eq_left rfl,
    show Ψ (after a x) = Y from ite_eq_right hx] at h₁
  linarith only [h₁,h₀]

theorem PreservesFamily.real_linear (h : PreservesFamily m r g Φ V F)
    {x y : Sites n} (hxy : x ≠ y) (ho : ∀ z, Function.Surjective (F z)) (z : Sites n) :
    ∃! L : IsoSpinor →ₗ[ℝ] IsoSpinor, ∀ X, L X = F z X := by
  obtain ⟨a,ha⟩ := nonloop_at hxy z
  have hb : after a (before a z) ≠ before a z := by
    rw [after_before]
    exact fun e => ha ((congrArg (after a) e).trans (after_before _ _))
  apply real_linear_of_adjoint
  apply real_adjoint_of_hopping (r := r) (a := a) (ho (after a z)) (ho (before a z))
  · intro X Y
    simpa only [jrBond,actSpinor_one] using h.bond ha X Y
  · intro X Y
    have he := h.bond hb Y X
    rw [after_before] at he
    have he' (A B : IsoSpinor) :
        (jrBond r a 1 A B).re = (jrInner B (onSpin (hop r (-1) a) A)).re := by
      rw [← Complex.conj_re (jrBond r a 1 A B),← Complex.star_def,
        jrBond_adj,conjTranspose_one,actSpinor_one]
    rwa [he',he'] at he

theorem PreservesFamily.unitary (h : PreservesFamily m r g Φ V F)
    {x y : Sites n} (hxy : x ≠ y) (ho : ∀ z, Function.Surjective (F z))
    (hn : ∀ z X, jrDensity (F z X) = jrDensity X) (hs : ∀ z, CanonicalAtZero (F z))
    (z : Sites n) : ∀ X Y, jrInner (F z X) (F z Y) = jrInner X Y := by
  obtain ⟨L,hL,_⟩ := h.real_linear hxy ho z
  exact unitary_of_real_linear hL (hn z) (hs z)

end SeedCore.V5.ChargeC
