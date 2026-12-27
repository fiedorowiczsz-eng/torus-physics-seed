import SeedCore.V5.YangMills.B1RestrictUnique
import SeedCore.V5.YangMills.B1RestrictCapRegular
import SeedCore.V5.YangMills.B1RestrictCapGlobal
import SeedCore.V5.YangMills.B1RestrictCriterion

/-!
# Ścisła redukcja wśród wszystkich trajektorii pełnego układu

W danych początkowych leżących na osi dopuszczamy pełną ewolucję obu
pędów, Higgsa, łączy i obu linii dubletu. To, że przy spełnieniu kryterium
nie można opuścić osi, wynika z jednoznaczności w otaczającej przestrzeni.
Kryterium w drugą stronę wynika z pełnej wariacji, nie z jednoznaczności.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {lam v m r gY q : ℝ} {y : ℝ → JRState n} {y₀ : JRState n}
variable {W : GaugeAction n} {s : ℝ → State n} {s₀ : State n} {b : Sites n → ℝ}

/-- Tylko dane w chwili zerowej oraz pełne równania. -/
def fullIVP (W : GaugeAction n) (u : SeedPair) (lam v m r gY q : ℝ) (z : JRState n)
    (U F : ℝ → NonAbelianLinks n 2) (Φ P : ℝ → Sites n → Mat2) (Ψ : ℝ → DoubletField n) : Prop :=
  U 0 = embed u q z.2.1 ∧ F 0 = axisLinks u z.2.2 ∧ Φ 0 = constantHiggs u ∧
  P 0 = 0 ∧ Ψ 0 = z.1 ∧ CanonicalFor W lam v m r gY q U F Φ P Ψ

/-- Jawna postać wszystkich pięciu pól. -/
def imagePath (u : SeedPair) (q : ℝ) (y : ℝ → JRState n)
    (U F : ℝ → NonAbelianLinks n 2) (Φ P : ℝ → Sites n → Mat2) (Ψ : ℝ → DoubletField n) : Prop :=
  U = (fun t => embed u q (y t).2.1) ∧ F = (fun t => axisLinks u (y t).2.2) ∧
    Φ = (fun _ => constantHiggs u) ∧ P = 0 ∧ Ψ = fun t => (y t).1

/-- W równoważności kierunek od prawej gwarantuje istnienie,
a kierunek od lewej klasyfikuje wszystkie konkurencyjne trajektorie. -/
def realizes (W : GaugeAction n) (u : SeedPair) (lam v m r gY q : ℝ)
    (z : JRState n) (y : ℝ → JRState n) : Prop :=
  ∀ U F Φ P Ψ, fullIVP W u lam v m r gY q z U F Φ P Ψ ↔
    imagePath u q y U F Φ P Ψ

theorem realizes_iff (hW : Regular.C11 W) (h₀ : y 0 = y₀) :
    realizes W u lam v m r gY q y₀ y ↔
      onAxis W u lam v m r gY q (fun t => (y t).1) (fun t => (y t).2.1)
        (fun t => (y t).2.2) := by
  constructor
  · intro h
    exact ((h _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩).2.2.2.2.2
  · intro ha U F Φ P Ψ
    constructor
    · rintro ⟨hU,hF,hΦ,hP,hΨ,h⟩
      subst y₀
      exact Regular.canonical_unique hW h ha hU hF hΦ hP hΨ
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
      subst y₀
      exact ⟨rfl,rfl,rfl,rfl,rfl,ha⟩

theorem wilson_exact_iff (hu : normSq u = 1) (hq : q ≠ 0) (h₀ : y 0 = y₀)
    (hd : follows u m r gY q y) (lam v : ℝ) :
    realizes (wilsonEnergy q) u lam v m r gY q y₀ y ↔
      (∀ t, flux (y t).2.1 = 0) ∧
      (∀ t, currentAligned u r (embed u q (y t).2.1) (y t).1) ∧
      ∀ t, scalarBalanced u lam v gY (y t).1 :=
  (realizes_iff (Regular.wilson_c11 q) h₀).trans (lift_iff hu hq hd)

theorem cap_exact_iff (hu : normSq u = 1) (hq : q ≠ 0) (h₀ : y 0 = y₀)
    (hd : follows u m r gY q y) (lam v : ℝ) :
    realizes (capEnergy q) u lam v m r gY q y₀ y ↔
      (∀ t, halfBranch q (y t).2.1) ∧
      (∀ t, currentAligned u r (embed u q (y t).2.1) (y t).1) ∧
      ∀ t, scalarBalanced u lam v gY (y t).1 :=
  (realizes_iff (Regular.cap_c11 q) h₀).trans (cap_lift_iff hu hq hd)

/-- Dla oryginalnego Wilsona warunki obejmują całą trajektorię. -/
theorem wilson_oneFlow_exact_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (hf : oneFlowFields m r q b s₀ s) (lam v : ℝ) :
    realizes (wilsonEnergy q) u lam v m r 0 q (liftState u s₀)
      (fun t => liftState u (s t)) ↔
      (∀ t, flux (s t).2.1 = 0) ∧ (lam = 0 ∨ v ^ 2 = 1) :=
  (realizes_iff (Regular.wilson_c11 q) (y := fun t => liftState u (s t))
    (congrArg (liftState u) hf.1)).trans (oneFlow_canonical_iff hu hq hf lam v)

theorem cap_oneFlow_exact_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (hf : oneFlowFields m r q b s₀ s) (lam v : ℝ) :
    realizes (capEnergy q) u lam v m r 0 q (liftState u s₀)
      (fun t => liftState u (s t)) ↔
      (∀ t, halfBranch q (s t).2.1) ∧ (lam = 0 ∨ v ^ 2 = 1) :=
  (realizes_iff (Regular.cap_c11 q) (y := fun t => liftState u (s t))
    (congrArg (liftState u) hf.1)).trans (cap_oneFlow_iff hu hq hf lam v)

/-- Rzeczywista globalna jednoznaczność dla danych początkowych +q
w regularnym działaniu zwartym, bez postulowania stabilizatora w czasie. -/
theorem cap_full_global (hu : normSq u = 1) (hq : q ≠ 0)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : capSmall u m r 0 q (liftState u s₀))
    (hg : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃! s : ℝ → State n, oneFlowFields m r q b s₀ s ∧
      realizes (capEnergy q) u lam v m r 0 q (liftState u s₀) (fun t => liftState u (s t)) ∧
      ∀ t, plusConstraint u q b (s t) := by
  obtain ⟨s,⟨hf,_,hc⟩,_⟩ := cap_global_exact hu hq hv hs hg
  refine ⟨s,⟨hf,?_,hc⟩,?_⟩
  · exact (realizes_iff (Regular.cap_c11 q) (y := fun t => liftState u (s t))
      (congrArg (liftState u) hf.1)).mpr (cap_oneFlow_small hu hq hv hs hf)
  · rintro z ⟨hz,_⟩
    exact (SeedCore.L4_DiracWilsonWellPosed.diracMaxwell_global_well_posed m r q
      s₀.1 s₀.2.1 s₀.2.2).unique ⟨hz.1,hz.2.1⟩ ⟨hf.1,hf.2.1⟩

theorem wilson_full_uniform (hu : normSq u = 1) (hq : q ≠ 0)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : ∀ a, slideState a s₀ = s₀)
    (hg : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃! s : ℝ → State n, oneFlowFields m r q b s₀ s ∧
      realizes (wilsonEnergy q) u lam v m r 0 q (liftState u s₀) (fun t => liftState u (s t)) ∧
      ∀ t, plusConstraint u q b (s t) := by
  obtain ⟨s,⟨hf,_⟩,_⟩ := plus_global hu m r q b s₀ hg
  obtain ⟨hw,hc⟩ := uniform_oneFlow_canonical hu hq hf hv hs
  refine ⟨s,⟨hf,?_,hc⟩,?_⟩
  · exact (realizes_iff (Regular.wilson_c11 q) (y := fun t => liftState u (s t))
      (congrArg (liftState u) hf.1)).mpr hw
  · rintro z ⟨hz,_⟩
    exact (SeedCore.L4_DiracWilsonWellPosed.diracMaxwell_global_well_posed m r q
      s₀.1 s₀.2.1 s₀.2.2).unique ⟨hz.1,hz.2.1⟩ ⟨hf.1,hf.2.1⟩

end SeedCore.V5.B1Restrict
