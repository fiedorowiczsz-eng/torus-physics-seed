import SeedCore.V5.LiePotential.BchAFibres
import SeedCore.V5.LiePotential.BchASpectral
import SeedCore.V5.LiePotential.BchAScope
import SeedCore.V5.YangMills.B1RestrictGaugeVelocity

/-!
# Przeszkoda dla odwracalności, niezależna od topologii i energii

Jeżeli różnica ram na choć jednym łączu jest poza centrum, można przenieść
konfigurację z łączem 1 na konfigurację złożoną wyłącznie z łączy
niecentralnych. Pierwsze włókno zawiera kopię ℝ, drugie jest przeliczalne.
Nie zakładamy działania oddzielnie na każdym łączu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ}

def jump (g : Gauge n) (i : Fin 3) (x : Sites n) : Mat2 :=
  g.val x * (g.val (after i x))ᴴ

def CentralJumps (g : Gauge n) : Prop :=
  ∀ i x, jump g i x = 1 ∨ jump g i x = -1

theorem jump_su2 (g : Gauge n) (i : Fin 3) (x : Sites n) : IsSU2Mat (jump g i x) :=
  su2_mul (g.property x) (su2_dagger (g.property _))

theorem source_with_identity (g : Gauge n) (i : Fin 3) (x : Sites n) :
    ∃ U : Links n, (∀ j y, IsSU2Mat (U j y)) ∧ U i x = 1 ∧
      nonAbelianGaugeTransform g.val U = fun _ _ => jump g i x := by
  let T : Links n := fun _ _ => jump g i x
  let U := nonAbelianGaugeTransform g.dagger.val T
  refine ⟨U, ?_, ?_, ?_⟩
  · intro j y
    exact su2_mul (su2_mul (g.dagger.property y) (jump_su2 g i x))
      (su2_dagger (g.dagger.property _))
  · change (g.val x)ᴴ * (g.val x * (g.val (after i x))ᴴ) * (g.val (after i x))ᴴᴴ = 1
    rw [cancel_dagger (g.unitary x), conjTranspose_conjTranspose, (g.unitary _).1]
  · exact SeedCore.V5.B1Restrict.Gauge.restores g.property T

/-- Każde podniesienie różnowartościowe wymaga różnic ram w centrum.
Zakaz dotyczy także podniesień nieciągłych i łamiących energię. -/
theorem injective_requires_central (hq : q ≠ 0) (g : Gauge n)
    (F : Potential n → Potential n) (hi : Function.Injective F)
    (hl : ∀ A, Lifts q g A (F A)) : CentralJumps g := by
  intro i x
  by_contra! h
  obtain ⟨u,hu,t,ht,hJ⟩ := noncentral_hopf (jump_su2 g i x) h.1 h.2
  obtain ⟨U,hU,hx,he⟩ := source_with_identity g i x
  obtain ⟨L,hL,hp⟩ := continuum_in_fibre hq hU hx
  have hc := (countable_full_fibre (n := n) hu hq ht).preimage (hi.comp hL)
  apply Cardinal.not_countable_real
  apply hc.mono
  intro r _
  change project q (F (L r)) = _
  have hr := hl (L r)
  rw [Lifts, hp r, he, hJ] at hr
  exact hr

theorem no_action_on_potentials (hq : q ≠ 0) {b : Fin 3} (hb : 1 < n b) :
    ¬ ∀ g : Gauge n, ∃ F : Potential n → Potential n, Function.Injective F ∧
      ∀ A, Lifts q g A (F A) := by
  let t := Real.pi / 2
  have hs : Real.sin t ≠ 0 := by simp [t]
  have hw := hopf_su2 north_unit t
  let g : Gauge n := wall b (su2_dagger hw)
  intro h
  obtain ⟨F,hi,hl⟩ := h g
  have hj := injective_requires_central hq g F hi hl b 0
  have he : jump g b 0 = hopfRot t north := by
    simp [jump, g, wall, coord_ne hb]
  rw [he] at hj
  apply rotations_noncommute hs hs
  rcases hj with hpos | hneg
  · rw [hpos]
    exact Commute.one_left _
  · rw [hneg]
    exact (Commute.one_left _).neg_left

end SeedCore.V5.BchA
