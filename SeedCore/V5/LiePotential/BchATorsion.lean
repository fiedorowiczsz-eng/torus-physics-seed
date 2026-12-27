import SeedCore.V5.LiePotential.BchAChoice
import SeedCore.V5.LiePotential.BchAConnectivity
import SeedCore.V5.LiePotential.BchAPlate

/-!
# Każdy ciągły wybór dla ustalonego cechowania jest translacją

Nie zakładamy ciągłości względem elementu zwartej grupy. Już dla jednego
niestałego obrotu rzędu dwa nie istnieje ciągła względem potencjału
inwolucja zgodna z rzutem. Dowód działa dla każdego skończonego rzędu.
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
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair} {q : ℝ}

theorem continuous_axial_translation (hu : normSq u = 1) (hq : q ≠ 0)
    (g : Sites n → Circle) (F : LinkArray n → LinkArray n) (hc : Continuous F)
    (hl : ∀ A, Lifts q (circleGauge hu g) (axialField u A) (axialField u (F A)))
    (A : LinkArray n) : F A = A + F 0 := by
  obtain ⟨h,hh⟩ := circle_angles hu hq g
  have he (B : LinkArray n) : embed u q (F B) = embed u q (gaugeLinks h B) := by
    have e := hl B
    rw [Lifts,project_axis hu,project_axis hu,← hh] at e
    exact e.trans (embed_gauge hu q h B)
  have he₀ := (embed_eq_iff_mod hu _ _ _).mp (he 0).symm
  have ha : Continuous (fun t : ℝ => t • A) := continuous_id.smul continuous_const
  have ht : (fun t : ℝ => F (t • A)) = fun t : ℝ => t • A + F 0 := by
    refine continuous_lift_unique hu hq (hc.comp ha) (ha.add continuous_const) (by simp) ?_
    intro t
    rw [he]
    apply (embed_eq_iff_mod hu _ _ _).mpr
    intro i x
    obtain ⟨k,hk⟩ := he₀ i x
    refine ⟨k,?_⟩
    simp only [gaugeLinks,Pi.zero_apply,Pi.add_apply,zero_add] at hk ⊢
    rw [add_sub_add_left_eq_sub,hk]
  simpa only [one_smul] using congrFun ht 1

/-- Wystarczy powrót zera do zera po dodatniej skończonej liczbie kroków. -/
theorem torsion_global (hu : normSq u = 1) (hq : q ≠ 0)
    (g : Sites n → Circle) (F : LinkArray n → LinkArray n) (hc : Continuous F)
    (hl : ∀ A, Lifts q (circleGauge hu g) (axialField u A) (axialField u (F A)))
    {k : ℕ} (hk : k ≠ 0) (hret : F^[k] 0 = 0) : ∀ x, g x = g 0 := by
  have hm (r : ℕ) : F^[r] 0 = (r : ℝ) • F 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply',continuous_axial_translation hu hq g F hc hl,ih,
        Nat.cast_succ,add_smul,one_smul]
  rw [hm] at hret
  have h0 : F 0 = 0 := (smul_eq_zero.mp hret).resolve_left (by exact_mod_cast hk)
  have he := hl 0
  rw [h0] at he
  let G := circleGauge hu g
  apply constant_of_edges
  intro i x
  have hx : (1 : Mat2) = G.val x * (G.val (after i x))ᴴ := by
    simpa [G,project,nonAbelianGaugeTransform,axialField,link_zero] using
      congrFun (congrFun he i) x
  apply embedCircle_injective hu
  change G.val x = G.val (after i x)
  rw [← Matrix.one_mul (G.val (after i x)),hx,Matrix.mul_assoc,(G.unitary _).1,Matrix.mul_one]

def signPhase (b : Fin 3) (x : Sites n) : Circle := if x b = 0 then 1 else -1

theorem signPhase_sq (b : Fin 3) : signPhase (n := n) b * signPhase b = 1 := by
  funext x
  simp only [Pi.mul_apply,signPhase,Pi.one_apply]
  split <;> simp

theorem no_continuous_involution (hu : normSq u = 1) (hq : q ≠ 0) {b : Fin 3}
    (hb : 1 < n b) (F : LinkArray n → LinkArray n) (hf : F (F 0) = 0)
    (hl : ∀ A, Lifts q (circleGauge hu (signPhase b)) (axialField u A) (axialField u (F A))) :
    ¬ Continuous F := by
  intro hc
  have he := torsion_global hu hq _ F hc hl (k := 2) (by decide) hf (after b 0)
  apply Circle.neg_ne_self 1
  simpa [signPhase,coord_ne hb] using he

theorem rawTurn_discontinuous (hq : q ≠ 0) {b : Fin 3} (hb : 1 < n b) :
    ¬ Continuous (rawTurn (n := n) hq (signPhase b)) := by
  refine no_continuous_involution north_unit hq hb _ ?_
    (fun A => (rawTurn_spec north_unit hq _ A).1)
  rw [← rawTurn_mul,signPhase_sq,rawTurn_one]

end SeedCore.V5.BchA
