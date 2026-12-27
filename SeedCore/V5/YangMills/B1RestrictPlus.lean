import SeedCore.V5.YangMills.B1RestrictLift
import SeedCore.V5.YangMills.B1RestrictOneFlow
import SeedCore.V5.YangMills.B1RestrictHomogeneous

/-!
# Dodatnia linia ładunku i wspólne trajektorie

Łączymy wszystkie warunki OneFlow z siłami pełnego modelu. Jawny
przykład ma istotny prąd i wymianę energii w chwili początkowej.
Tło występuje jedynie w więzie Gaussa, zawsze jako osobne źródło.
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

open SeedCore.L4_DiracWilsonWellPosed (coupledInitPsi coupledInitE coupled_energy_exchange_witness)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {lam v m r q : ℝ} {s : ℝ → State n} {s₀ : State n} {b : Sites n → ℝ}

/-- Zwykłe umieszczenie trajektorii dodatniego ładunku w układzie zwartym. -/
def plusCanonical (u : SeedPair) (lam v m r q : ℝ) (s : ℝ → State n) : Prop :=
  axisCanonical u lam v m r 0 q (fun t => join u 0 (s t).1)
    (fun t => (s t).2.1) (fun t => (s t).2.2)

def plusConstraint (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (z : State n) : Prop :=
  gaussLaw q (axisSite u b) (embed u q z.2.1) (axisLinks u z.2.2)
    (constantHiggs u) 0 (join u 0 z.1)

/-- Wszystkie trzy równania Gaussa, dla tego samego tła co w OneFlow. -/
theorem oneFlow_constraints (hu : normSq u = 1) (hq : q ≠ 0)
    (h : oneFlowFields m r q b s₀ s) (t : ℝ) : plusConstraint u q b (s t) :=
  (gauss_pure_iff hu hq b _ _ _).mpr (h.2.2.1 t)

/-- Każda zmiana tła dla ustalonego rozwiązania łamie więzy. -/
theorem oneFlow_background_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (h : oneFlowFields m r q b s₀ s) (c : Sites n → ℝ) (t : ℝ) :
    plusConstraint u q c (s t) ↔ c = b := by
  constructor
  · intro hc
    exact background_unique hu hq c b _ _ _ hc (oneFlow_constraints hu hq h t)
  · rintro rfl
    exact oneFlow_constraints hu hq h t

/-- Przy gY=0 na drugiej linii odpadają wszystkie prądy poprzeczne.
Zostają dokładnie warunki stacjonarności potencjału i zerowości strumieni. -/
theorem oneFlow_canonical_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (h : oneFlowFields m r q b s₀ s) (lam v : ℝ) :
    plusCanonical u lam v m r q s ↔
      (∀ t, flux (s t).2.1 = 0) ∧ (lam = 0 ∨ v ^ 2 = 1) := by
  have hd := (embedded_single_iff hu m r q (fun t => (s t).2.1) (fun t => (s t).2.2)
    (fun t => (s t).1)).mpr h.2.1
  unfold plusCanonical
  rw [lift_iff hu hq hd]
  constructor
  · rintro ⟨hf,_,hs⟩
    exact ⟨hf, (scalarBalanced_zero hu lam v _).mp (hs 0)⟩
  · rintro ⟨hf,hv⟩
    exact ⟨hf, fun _ => currentAligned_pure hu _ _ _ _,
      fun _ => (scalarBalanced_zero hu lam v _).mpr hv⟩

/-- Warunek na dane w chwili 0 wystarczający do ścisłej zgodności z Wilsonem. -/
theorem uniform_oneFlow_canonical (hu : normSq u = 1) (hq : q ≠ 0)
    (h : oneFlowFields m r q b s₀ s) (hv : lam = 0 ∨ v ^ 2 = 1)
    (hs : ∀ a, slideState a s₀ = s₀) :
    plusCanonical u lam v m r q s ∧ ∀ t, plusConstraint u q b (s t) := by
  have hs' (a) : slideState a (s 0) = s 0 := by rw [h.1, hs]
  exact ⟨(oneFlow_canonical_iff hu hq h lam v).mpr
    ⟨fun t => (homogeneous_flat (s := s) h.2.1 hs' t).1,hv⟩, oneFlow_constraints hu hq h⟩

/-- Rzeczywista wymiana energii w dokładnym wspólnym rozwiązaniu.
q = 1, v = 1 i b ≡ 1. Przy usunięciu tła ta sama trajektoria łamie
pełny więz Gaussa w każdej chwili. -/
theorem coupled_common_example (hu : normSq u = 1) (lam m r : ℝ) (n : Fin 3 → ℕ)
    [∀ a, NeZero (n a)] :
    ∃ z : ℝ → State n,
      oneFlowFields m r 1 (fun _ => 1) (coupledInitPsi,0,coupledInitE) z ∧
      plusCanonical u lam 1 m r 1 z ∧
      (∀ t, plusConstraint u 1 (fun _ => 1) (z t)) ∧
      (∀ t, ¬plusConstraint u 1 0 (z t)) ∧
      (∀ x, diracWilsonCurrent r 1 (z 0).2.1 (z 0).1 2 x = 1) ∧
      HasDerivAt (fun t => matterEnergy m r 1 (z t).2.1 (z t).1)
        (Fintype.card (Sites n) : ℝ) 0 ∧
      HasDerivAt (fun t => emEnergy (z t).2.1 (z t).2.2)
        (-(Fintype.card (Sites n) : ℝ)) 0 ∧
      0 < (Fintype.card (Sites n) : ℝ) := by
  obtain ⟨z,⟨h₀,hd,hj,hm,he,hp,_,hg⟩,_⟩ := coupled_energy_exchange_witness (n := n) m r
  let z₀ : State n := (coupledInitPsi,0,coupledInitE)
  have hz : oneFlowFields m r 1 (fun _ => 1) z₀ z := by
    refine ⟨h₀,hd,hg,fun t => ?_,fun t => ?_⟩
    · rw [totalNorm_conserved m r 1 _ _ _ hd t 0, h₀]
    · rw [totalEnergy_conserved m r 1 _ _ _ hd t 0, h₀]
  have hi (a) : slideState a z₀ = z₀ := rfl
  have hv : lam = 0 ∨ (1 : ℝ) ^ 2 = 1 := Or.inr (one_pow _)
  obtain ⟨hy,hc⟩ := uniform_oneFlow_canonical hu one_ne_zero hz hv hi
  refine ⟨z,hz,hy,hc,?_,hj,hm,he,hp⟩
  intro t hh
  have hb := (oneFlow_background_iff hu one_ne_zero hz 0 t).mp hh
  exact zero_ne_one (congrFun hb 0)

end SeedCore.V5.B1Restrict
