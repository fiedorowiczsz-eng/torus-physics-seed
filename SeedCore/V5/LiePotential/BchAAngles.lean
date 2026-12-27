import SeedCore.V5.LiePotential.BchAAxial
import SeedCore.V5.YangMills.B1RestrictVelocity

/-!
# Kąty rzeczywiste a lokalna grupa zwarta

Po zadaniu początkowej gałęzi ciągły ruch potencjału osiowego jest
jednoznaczny. Zamknięta pętla cechowania w U(1) może więc dawać różne
końce w rzeczywistych potencjałach, nawet na orbicie zera.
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

open SeedCore.V5.B1Restrict (continuous_lift_unique)
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair}

theorem shift_zero (A : LinkArray n) : gaugeLinks 0 A = A := by
  funext i x
  simp [gaugeLinks]

theorem axial_path (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0) (A : LinkArray n)
    {h : ℝ → Sites n → ℝ} (hc : Continuous h) (h0 : h 0 = 0)
    {B : ℝ → LinkArray n} (hb : Continuous B)
    (hl : ∀ t, Lifts q (axialGauge hu q (h t)) (axialField u A) (axialField u (B t))) :
    B = fun t => gaugeLinks (h t) (B 0) := by
  have he (t : ℝ) : embed u q (B t) = embed u q (gaugeLinks (h t) A) := by
    have hh := hl t
    rw [Lifts, project_axis hu, project_axis hu] at hh
    exact hh.trans (embed_gauge hu q (h t) A)
  have he0 := he 0
  rw [h0, shift_zero] at he0
  apply continuous_lift_unique hu hq hb
  · exact continuous_pi fun i => continuous_pi fun x =>
      continuous_const.add (((continuous_apply (after i x)).comp hc).sub
        ((continuous_apply x).comp hc))
  · rw [h0, shift_zero]
  · intro t
    rw [he t, ← embed_gauge hu, ← embed_gauge hu, he0]

/-- Obrót na warstwie x_b ≠ 0. Parametr t biegnie od zera do 2π. -/
def winding (b : Fin 3) (q t : ℝ) (x : Sites n) : ℝ :=
  if x b = 0 then 0 else t / q

theorem winding_cont (b : Fin 3) (q : ℝ) : Continuous (winding (n := n) b q) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x b = 0
  · simp only [winding, ite_eq_left hx]
    exact continuous_const
  · simp only [winding, ite_eq_right hx]
    exact continuous_id.div_const q

theorem winding_zero (b : Fin 3) (q : ℝ) : winding (n := n) b q 0 = 0 := by
  funext x
  simp [winding]

theorem winding_closed (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0) (b : Fin 3) :
    axialGauge (n := n) hu q (winding b q (2 * Real.pi)) =
      axialGauge hu q (winding b q 0) := by
  apply Subtype.ext
  funext x
  change hopfRot (-(q * winding b q (2 * Real.pi) x)) u =
    hopfRot (-(q * winding b q 0 x)) u
  by_cases hx : x b = 0
  · simp [winding, hx]
  · apply (hopf_eq_iff_mod hu _ _).mpr
    exact ⟨-1, by simp [winding, hx, mul_div_cancel₀ _ hq]⟩

theorem winding_open {q : ℝ} (hq : q ≠ 0) {b : Fin 3} (hb : 1 < n b) (A : LinkArray n) :
    gaugeLinks (winding b q (2 * Real.pi)) A ≠ A := by
  intro he
  have h := congrFun (congrFun he b) 0
  have hn := div_ne_zero (show 2 * Real.pi ≠ 0 by positivity) hq
  have hx : after b (0 : Sites n) b ≠ 0 := by
    intro hz
    have hh := congrArg Fin.val hz
    simp only [after, Function.update_self, Pi.zero_apply, zero_add, Fin.val_one',
      Nat.mod_eq_of_lt hb, Fin.val_zero] at hh
    exact Nat.one_ne_zero hh
  simp [gaugeLinks, winding, hx, hn] at h

/-- Nie można zinterpretować tego działania jako ciągłej funkcji samego
zwartego g, nawet jeśli wartość nad jedynką wolno wybrać dowolnie. -/
theorem no_circle_choice (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0)
    {b : Fin 3} (hb : 1 < n b) (A : LinkArray n) (F : Gauge n → LinkArray n)
    (hc : Continuous (fun t => F (axialGauge hu q (winding b q t)))) :
    ¬ ∀ h : Sites n → ℝ,
      Lifts q (axialGauge hu q h) (axialField u A) (axialField u (F (axialGauge hu q h))) := by
  intro hl
  have he := axial_path hu hq A (winding_cont b q) (winding_zero b q) hc
    (fun t => hl (winding b q t))
  have hend := congrFun he (2 * Real.pi)
  rw [winding_closed hu hq] at hend
  exact winding_open hq hb _ hend.symm

end SeedCore.V5.BchA
