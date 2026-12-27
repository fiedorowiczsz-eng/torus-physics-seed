import SeedCore.V5.YangMills.B1RestrictStrong
import SeedCore.V5.YangMills.B1RestrictGaugeMotion
import SeedCore.V5.YangMills.B1RestrictBackground

/-!
# Ścisła redukcja w dowolnej statycznej lokalnej ramie

Kryterium globalnej realizacji przenosi się bez zmian na przestrzennie
zmienną oś H(x) = G(x) H G(x)†. Transport na końcach łącza używa dwóch
różnych macierzy G. Identyfikujemy też jedyne możliwe tło w całej algebrze.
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


open scoped Matrix.Norms.Elementwise

namespace Gauge

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {G : GaugeField n 2} {u : SeedPair}
variable {lam v m r gY q : ℝ} {y : ℝ → JRState n} {y₀ : JRState n}
variable {W : GaugeAction n} {s : ℝ → State n} {s₀ : State n} {b : Sites n → ℝ}
variable {B : Sites n → Mat2}

/-- Dane początkowe w zmiennej ramie, bez warunku na późniejsze położenie. -/
def realizesIn (W : GaugeAction n) (G : GaugeField n 2) (u : SeedPair) (lam v m r gY q : ℝ)
    (z : JRState n) (y : ℝ → JRState n) : Prop :=
  ∀ (U F : ℝ → NonAbelianLinks n 2) (H P : ℝ → Sites n → Mat2) (Y : ℝ → DoubletField n),
    (U 0 = nonAbelianGaugeTransform G (embed u q z.2.1) ∧ F 0 = edges G (axisLinks u z.2.2) ∧
      H 0 = sites G (constantHiggs u) ∧ P 0 = sites G 0 ∧ Y 0 = spin G z.1 ∧
      CanonicalFor W lam v m r gY q U F H P Y) ↔
    U = (fun t => nonAbelianGaugeTransform G (embed u q (y t).2.1)) ∧
      F = (fun t => edges G (axisLinks u (y t).2.2)) ∧ H = (fun _ => sites G (constantHiggs u)) ∧
      P = (fun _ => sites G 0) ∧ Y = fun t => spin G (y t).1

def sourceIn (G : GaugeField n 2) (u : SeedPair) (q : ℝ) (B : Sites n → Mat2) (z : JRState n) :
    Prop :=
  gaussLaw q B (nonAbelianGaugeTransform G (embed u q z.2.1)) (edges G (axisLinks u z.2.2))
    (sites G (constantHiggs u)) (sites G 0) (spin G z.1)

theorem realizesIn_iff (hW : Regular.C11 W) (hi : invariant W) (hG : group G) (h₀ : y 0 = y₀) :
    realizesIn W G u lam v m r gY q y₀ y ↔ realizes W u lam v m r gY q y₀ y := by
  rw [realizes_iff hW h₀]
  have he := canonical_iff hi hG lam v m r gY q (fun t => embed u q (y t).2.1)
    (fun t => axisLinks u (y t).2.2) (fun _ => constantHiggs u) (fun _ => 0) (fun t => (y t).1)
  constructor
  · intro h
    exact he.mp ((h _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩).2.2.2.2.2
  · intro ha U F H P Y
    have hh := he.mpr ha
    subst y₀
    constructor
    · rintro ⟨hU,hF,hH,hP,hY,h⟩
      exact Regular.canonical_unique hW h hh hU hF hH hP hY
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl,rfl,hh⟩

theorem sourceIn_iff (hu : normSq u = 1) (hq : q ≠ 0) (hG : group G) (hB : AlgSites B)
    (z : JRState n) : sourceIn G u q B z ↔ B = sites G (requiredBackground u q z.1 z.2.2) := by
  have hh := (gauss_gauge_iff hG.unitary _ _ _ _ _ _ _).mpr
    (required_gauss hu hq z.1 z.2.1 z.2.2)
  have hc := preserves_sites hG (required_alg u q z.1 z.2.2)
  exact ⟨fun h => colour_background_unique hq hB hc h hh,fun he => he.symm ▸ hh⟩

theorem plus_source_iff (hu : normSq u = 1) (hq : q ≠ 0) (hG : group G) (hB : AlgSites B)
    (hf : oneFlowFields m r q b s₀ s) (t : ℝ) :
    sourceIn G u q B (liftState u (s t)) ↔ B = sites G (axisSite u b) := by
  have hh := (gauss_gauge_iff hG.unitary _ _ _ _ _ _ _).mpr (oneFlow_constraints hu hq hf t)
  have hc := preserves_sites hG (axisSite_alg u b)
  exact ⟨fun h => colour_background_unique hq hB hc h hh,fun he => he.symm ▸ hh⟩

theorem wilson_plus_iff (hu : normSq u = 1) (hq : q ≠ 0) (hG : group G) (hB : AlgSites B)
    (hf : oneFlowFields m r q b s₀ s) (lam v : ℝ) :
    (realizesIn (wilsonEnergy q) G u lam v m r 0 q (liftState u s₀) (fun t => liftState u (s t)) ∧
      ∀ t, sourceIn G u q B (liftState u (s t))) ↔
      ((∀ t, flux (s t).2.1 = 0) ∧ (lam = 0 ∨ v ^ 2 = 1)) ∧ B = sites G (axisSite u b) := by
  rw [realizesIn_iff (Regular.wilson_c11 q) (wilson_invariant q) hG
    (y := fun t => liftState u (s t)) (congrArg (liftState u) hf.1),
    wilson_oneFlow_exact_iff hu hq hf]
  simp only [plus_source_iff hu hq hG hB hf, forall_const]

theorem cap_plus_iff (hu : normSq u = 1) (hq : q ≠ 0) (hG : group G) (hB : AlgSites B)
    (hf : oneFlowFields m r q b s₀ s) (lam v : ℝ) :
    (realizesIn (capEnergy q) G u lam v m r 0 q (liftState u s₀) (fun t => liftState u (s t)) ∧
      ∀ t, sourceIn G u q B (liftState u (s t))) ↔
      ((∀ t, halfBranch q (s t).2.1) ∧ (lam = 0 ∨ v ^ 2 = 1)) ∧ B = sites G (axisSite u b) := by
  rw [realizesIn_iff (Regular.cap_c11 q) (cap_invariant q) hG
    (y := fun t => liftState u (s t)) (congrArg (liftState u) hf.1),
    cap_oneFlow_exact_iff hu hq hf]
  simp only [plus_source_iff hu hq hG hB hf, forall_const]

/-- Konkretyzacja zmiany ramy do lokalnego osadzenia z L5. -/
theorem local_form {w : Sites n → SeedPair} (hw : ∀ x, normSq (w x) = 1)
    (q : ℝ) (A E : LinkArray n) (P D : DiracField n) (b : Sites n → ℝ) :
    let T := fun x => frame (w x)
    group T ∧ nonAbelianGaugeTransform T (embed pole q A) = localEmbed w q A ∧
      edges T (axisLinks pole E) = (fun a x => (E a x : ℂ) • blochHiggs (w x)) ∧
      sites T (constantHiggs pole) = (fun x => blochHiggs (w x)) ∧
      sites T (axisSite pole b) = (fun x => (b x : ℂ) • blochHiggs (w x)) ∧
      spin T (join pole P D) = localJoin w P D := by
  intro T
  have hh (x : Sites n) : ad (T x) (blochHiggs pole) = blochHiggs (w x) := by
    rw [ad,pole_matrix,show T x = frame (w x) from rfl,← higgs_in_frame (hw x),
      Matrix.mul_assoc,(frame_su2 (hw x)).2.1,Matrix.mul_one]
  refine ⟨fun x => frame_su2 (hw x),localEmbed_gauge _ _ _,?_,funext hh,?_,localJoin_gauge _ _ _⟩
  · funext a x
    exact (ad_scale _ _ _).symm.trans (congrArg (fun M => (E a x : ℂ) • M) (hh x))
  · funext x
    exact (ad_scale _ _ _).symm.trans (congrArg (fun M => (b x : ℂ) • M) (hh x))

end Gauge

end SeedCore.V5.B1Restrict
