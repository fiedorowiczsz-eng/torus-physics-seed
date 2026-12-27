import SeedCore.V5.YangMills.B1RestrictBranch
import SeedCore.V5.YangMills.B1RestrictPlus
import SeedCore.V5.YangMills.B1RestrictDeparture
import SeedCore.V5.YangMills.B1RestrictWard

/-!
# Jedna trajektoria dodatniego ładunku dla energii kąta

Przy małej energii początkowej pełne testy, start i więz Gaussa dają
dokładnie pięć pól OneFlow. Jednoznaczność jest prawdziwa wśród wszystkich
dubletów osadzonych na osi, bez postulowania czystości linii w czasie.
Świadek z warstwą ładunku ma niezerowy strumień w dowolnie małym czasie.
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


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {lam v m r q : ℝ} {s : ℝ → State n} {s₀ : State n} {b : Sites n → ℝ}

/-- Tylko stan początkowy, pełne testy i pełny więz. Brak wbudowanych
praw zachowania energii lub normy. -/
def principalFlow (u : SeedPair) (lam v m r q : ℝ) (b : Sites n → ℝ)
    (y₀ : JRState n) (y : ℝ → JRState n) : Prop :=
  y 0 = y₀ ∧ Continuous (fun t => (y t).2.1) ∧
  principalCanonical u lam v m r 0 q (fun t => (y t).1)
    (fun t => (y t).2.1) (fun t => (y t).2.2) ∧
  ∀ t, gaussLaw q (axisSite u b) (embed u q (y t).2.1) (axisLinks u (y t).2.2)
    (constantHiggs u) 0 (y t).1

theorem principalFlow_dynamics (hu : normSq u = 1) (hq : q ≠ 0)
    {z : JRState n} (hs : initialSmall u m r 0 q z) {y : ℝ → JRState n}
    (hy : principalFlow u lam v m r q b z y) :
    embeddedJRMaxwell u m r 0 q (fun t => (y t).1) (fun t => (y t).2.1) (fun t => (y t).2.2) := by
  have hh : initialSmall u m r 0 q (y 0) := by rwa [hy.1]
  exact ((principal_small_iff hu hq hy.2.1 (Ψ := fun t => (y t).1)
    (E := fun t => (y t).2.2) hh).mp hy.2.2.1).1

set_option maxHeartbeats 600000 in
theorem principal_oneFlow_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : initialSmall u m r 0 q (liftState u s₀))
    (b : Sites n → ℝ) (s : ℝ → State n) :
    principalFlow u lam v m r q b (liftState u s₀) (fun t => liftState u (s t)) ↔
      oneFlowFields m r q b s₀ s := by
  constructor
  · intro h
    have h₀ : s 0 = s₀ := liftState_injective hu h.1
    have hraw := principalFlow_dynamics hu hq hs (y := fun t => liftState u (s t)) h
    simp only [liftState] at hraw
    have hd := (embedded_single_iff hu m r q (fun t => (s t).2.1) (fun t => (s t).2.2)
      (fun t => (s t).1)).mp hraw
    refine ⟨h₀,hd,fun t => (gauss_pure_iff hu hq b (s t).1 (s t).2.1 (s t).2.2).mp
      (h.2.2.2 t),?_,?_⟩
    · intro t
      rw [totalNorm_conserved m r q _ _ _ hd t 0, h₀]
    · intro t
      rw [totalEnergy_conserved m r q _ _ _ hd t 0, h₀]
  · intro h
    have hd := (embedded_single_iff hu m r q (fun t => (s t).2.1) (fun t => (s t).2.2)
      (fun t => (s t).1)).mpr h.2.1
    have hc : Continuous (fun t => (s t).2.1) := continuous_pi fun a => continuous_pi fun x =>
      continuous_iff_continuousAt.mpr fun t => (hd.2.1 t a x).continuousAt
    have hs' : initialSmall u m r 0 q (liftState u (s 0)) := by rwa [h.1]
    refine ⟨congrArg (liftState u) h.1,hc,?_,oneFlow_constraints hu hq h⟩
    exact (principal_small_iff hu hq hc (Ψ := fun t => join u 0 (s t).1)
      (E := fun t => (s t).2.2) hs').mpr
        ⟨hd,fun _ => currentAligned_pure hu _ _ _ _,
          fun _ => (scalarBalanced_zero hu lam v _).mpr hv⟩

/-- Globalna jednoznaczność w sektorze stabilizatora obejmuje także
konkurencyjne rozwiązania z obiema liniami. -/
theorem principal_plus_global (hu : normSq u = 1) (hq : q ≠ 0)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : initialSmall u m r 0 q (liftState u s₀))
    (hg : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃! s : ℝ → State n, oneFlowFields m r q b s₀ s ∧
      ∀ y : ℝ → JRState n, principalFlow u lam v m r q b (liftState u s₀) y ↔
        y = fun t => liftState u (s t) := by
  obtain ⟨s,⟨hf,_⟩,_⟩ := plus_global hu m r q b s₀ hg
  have hp := (principal_oneFlow_iff hu hq hv hs b s).mpr hf
  have he (y : ℝ → JRState n) (hy : principalFlow u lam v m r q b (liftState u s₀) y) :
      y = fun t => liftState u (s t) :=
    (embeddedJRMaxwell_global hu m r 0 q (liftState u s₀)).unique
      ⟨hy.1,principalFlow_dynamics hu hq hs hy⟩ ⟨hp.1,principalFlow_dynamics hu hq hs hp⟩
  refine ⟨s,⟨hf,fun y => ⟨he y, fun hh => hh.symm ▸ hp⟩⟩,?_⟩
  rintro z ⟨hz,_⟩
  funext t
  exact liftState_injective hu
    (congrFun (he _ ((principal_oneFlow_iff hu hq hv hs b z).mpr hz)) t)

/-- Ten sam niejednorodny stan z tłem daje globalną zgodność z pełną
energią kąta i brak zgodności z Wilsonem. -/
theorem principal_nonflat_example (hu : normSq u = 1) (h : 1 < n 0) (lam m r : ℝ) :
    ∃ (q : ℝ) (s : ℝ → State n), 0 < q ∧
      oneFlowFields m r q layerBackground (chargeLayer,0,0) s ∧
      principalFlow u lam 1 m r q layerBackground (liftState u (chargeLayer,0,0))
        (fun t => liftState u (s t)) ∧
      (∀ t, openBranch q (s t).2.1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (s t).2.1 2 0 0 ≠ 0) ∧
      ¬plusCanonical u lam 1 m r q s := by
  let z : State n := (chargeLayer,0,0)
  obtain ⟨q,hq,hs⟩ := small_charge_exists hu m r 0 (liftState u z)
  have hv : lam = 0 ∨ (1 : ℝ) ^ 2 = 1 := Or.inr (one_pow _)
  obtain ⟨s,⟨hf,hu'⟩,_⟩ := principal_plus_global hu hq.ne' hv hs
    (b := layerBackground) (layerBackground_start q)
  have hp := (hu' _).mpr rfl
  have hs' : initialSmall u m r 0 q (liftState u (s 0)) := by rwa [hf.1]
  have hd := principalFlow_dynamics hu hq.ne' hs hp
  refine ⟨q,s,hq,hf,hp,all_angles_small hu hd hs',fun _ hε => layer_immediate hq.ne' h hf hε,?_⟩
  intro hw
  obtain ⟨t,ht⟩ := charged_layer_nonflat hq.ne' h hf
  exact ht (((oneFlow_canonical_iff hu hq.ne' hf lam 1).mp hw).1 t)

end SeedCore.V5.B1Restrict
