import SeedCore.V5.YangMills.B1RestrictCapEnergy
import SeedCore.V5.YangMills.B1RestrictBranch

/-!
# Ścisła dynamika regularnego wariantu zwartego

Półprzedział |qF| ≤ π/2 obejmuje punkt sklejenia, bo także tam istnieje
pochodna i zgadza się z pochodną energii kwadratowej. Z progu na energię
początkową wnioskujemy niezmienniczość otwartego wnętrza w obie strony.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {lam v m r gY q : ℝ} {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}

abbrev capCanonical (u : SeedPair) (lam v m r gY q : ℝ) :=
  onAxis (n := n) (capEnergy q) u lam v m r gY q

def capSmall (u : SeedPair) (m r gY q : ℝ) (s : JRState n) : Prop :=
  2 * (2 * q) ^ 2 * energyCeiling u m r gY q s < pi ^ 2

theorem halfBranch_iff (q : ℝ) (B : LinkArray n) :
    halfBranch q B ↔ closedBranch (2 * q) B := by
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun x => ?_
  rw [mul_assoc, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

theorem cap_energy_exact (hu : normSq u = 1) (hq : q ≠ 0)
    (lam v m r gY : ℝ) (P : DoubletField n) (B Z : LinkArray n) :
    axisEnergy (capEnergy q) u lam v m r gY q P B Z =
      jrCoupledEnergy u m r gY q (P,B,Z) + higgsPotential (n := n) lam v (constantHiggs u) ↔
      closedBranch (2 * q) B :=
  (axis_energy_identity hu _ _ _ _ _ _ _ P B Z).trans
    ((capEnergy_iff hu hq B).trans (halfBranch_iff q B))

theorem capSmall_open {P : DoubletField n} {B Z : LinkArray n}
    (hs : capSmall u m r gY q (P,B,Z)) {Y X : LinkArray n}
    (hE : emEnergy Y X ≤ energyCeiling u m r gY q (P,B,Z)) : openBranch (2 * q) Y := by
  intro i j x
  apply (sq_lt_sq₀ (abs_nonneg _) Real.pi_pos.le).mp
  rw [sq_abs, mul_pow]
  apply lt_of_le_of_lt _
    (show 2 * (2 * q) ^ 2 * energyCeiling u m r gY q (P,B,Z) < _ from hs)
  rw [mul_comm (2 : ℝ) ((2 * q) ^ 2), mul_assoc ((2 * q) ^ 2) 2]
  exact mul_le_mul_of_nonneg_left ((flux_square_bound Y X i j x).trans
    (mul_le_mul_of_nonneg_left hE (by norm_num))) (sq_nonneg _)

theorem capSmall_branch (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : capCanonical u lam v m r gY q Ψ A E)
    (hs : capSmall u m r gY q (Ψ 0,A 0,E 0)) : ∀ t, openBranch (2 * q) (A t) := by
  have h₀ : openBranch (2 * q) (A 0) := capSmall_open hs
    (ceiling_dominates hu m r gY q (Ψ 0) (A 0) (E 0))
  apply branch_stays hc h₀
  intro t ht
  have he := axis_energy_constant hu hq hc h t 0
  rw [(cap_energy_exact hu hq lam v m r gY _ _ _).mpr ht,
    (cap_energy_exact hu hq lam v m r gY _ _ _).mpr (closed_of_open h₀), add_left_inj] at he
  refine capSmall_open (X := E t) hs ?_
  have hb := ceiling_dominates hu m r gY q (Ψ t) (A t) (E t)
  unfold energyCeiling at hb ⊢
  rw [he] at hb
  simpa only [jrTotalNorm, axis_norm_constant h t 0] using hb

theorem cap_comparison (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (ho : ∀ t, halfBranch q (A t)) :
    capCanonical u lam v m r gY q Ψ A E ↔
      embeddedJRMaxwell u m r gY q Ψ A E ∧
      (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
      ∀ t, scalarBalanced u lam v gY (Ψ t) := by
  apply axis_tests_iff hu hq hc (M := magnetic)
  intro t
  rw [← (capMagnetic_iff hq _).mpr (ho t)]
  exact cap_gradient hu hq _

theorem cap_lift_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) :
    capCanonical u lam v m r gY q Ψ A E ↔
      (∀ t, halfBranch q (A t)) ∧
      (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
      ∀ t, scalarBalanced u lam v gY (Ψ t) := by
  have hc : Continuous A := continuous_pi fun a => continuous_pi fun x =>
    continuous_iff_continuousAt.mpr fun t => (hd.2.1 t a x).continuousAt
  constructor
  · intro h
    obtain ⟨⟨_,_,he⟩,hj,hs⟩ := (axis_tests_iff hu hq hc (M := capMagnetic q)
      (fun t => cap_gradient hu hq (A t))).mp h
    refine ⟨fun t => (capMagnetic_iff hq _).mp ?_,hj,hs⟩
    funext a x
    exact sub_left_inj.mp ((he t a x).unique (hd.2.2 t a x))
  · rintro ⟨ho,hj,hs⟩
    exact (cap_comparison hu hq hc ho).mpr ⟨hd,hj,hs⟩

theorem cap_reduce_iff (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : capCanonical u lam v m r gY q Ψ A E) :
    embeddedJRMaxwell u m r gY q Ψ A E ↔ ∀ t, halfBranch q (A t) :=
  ⟨fun hd => ((cap_lift_iff hu hq hd).mp h).1,
   fun ho => ((cap_comparison hu hq hc ho).mp h).1⟩

theorem cap_small_iff (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (hs : capSmall u m r gY q (Ψ 0,A 0,E 0)) :
    capCanonical u lam v m r gY q Ψ A E ↔
      embeddedJRMaxwell u m r gY q Ψ A E ∧
      (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
      ∀ t, scalarBalanced u lam v gY (Ψ t) := by
  constructor
  · intro h
    exact (cap_comparison hu hq hc (fun t => (halfBranch_iff q _).mpr (closed_of_open
      (capSmall_branch hu hq hc h hs t)))).mp h
  · intro h
    have ho (t) := capSmall_open hs (jrEM_uniform_bound hu h.1 t)
    exact (cap_comparison hu hq hc (fun t => (halfBranch_iff q _).mpr
      (closed_of_open (ho t)))).mpr h

end SeedCore.V5.B1Restrict
