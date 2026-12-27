import SeedCore.V5.YangMills.B1RestrictLift
import SeedCore.V5.YangMills.B1RestrictRigidity
import SeedCore.V5.YangMills.B1RestrictFlatLift
import SeedCore.V5.YangMills.B1RestrictWard

/-!
# Ścisła odpowiedź dla zamrożonego Higgsa i łączy w stabilizatorze

Pęd Higgsa oraz składowe poprzeczne elektryczności znikają na mocy
kinematyki. Po wyborze dowolnej gałęzi w chwili zerowej dostajemy jeden
potencjał rzeczywisty z dynamiką Wilsona. Istnienie jakiejkolwiek gałęzi
z dynamiką L5 charakteryzują same plakietki na całej trajektorii.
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
variable {lam v m r gY q : ℝ} {Ψ : ℝ → DoubletField n}
variable {U F : ℝ → NonAbelianLinks n 2} {PiH : ℝ → Sites n → Mat2}
variable {A E : ℝ → LinkArray n}

def inStabilizer (u : SeedPair) (U : ℝ → NonAbelianLinks n 2) : Prop :=
  ∀ t a x, U t a x * blochHiggs u * (U t a x)ᴴ = blochHiggs u

/-- Nie zakładamy postaci pędów żadnego z pól. -/
theorem frozen_momenta (hu : normSq u = 1) (hq : q ≠ 0) {W : GaugeAction n}
    (h : CanonicalFor W lam v m r gY q U F (fun _ => constantHiggs u) PiH Ψ)
    (hU : inStabilizer u U) :
    PiH = 0 ∧ F = fun t => axisLinks u (axisField u (F t)) :=
  ⟨higgs_momentum_forced (u := u) h.higgsVelocity,
    electric_axis_forced hu hq h.group h.electric hU h.linkVelocity⟩

theorem frozen_normal_form (hu : normSq u = 1) (hq : q ≠ 0) {W : GaugeAction n}
    (h : CanonicalFor W lam v m r gY q U F (fun _ => constantHiggs u) PiH Ψ)
    (hU : inStabilizer u U) :
    CanonicalFor W lam v m r gY q U (fun t => axisLinks u (axisField u (F t)))
      (fun _ => constantHiggs u) (fun _ => 0) Ψ := by
  obtain ⟨hp,hf⟩ := frozen_momenta hu hq h hU
  rw [← hf]
  rw [hp] at h
  exact h

theorem axis_constraint_constant (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : axisCanonical u lam v m r gY q Ψ A E) (b : Sites n → ℝ)
    {s : ℝ} (h₀ : constraintAt u q b Ψ A E s) (t : ℝ) :
    constraintAt u q b Ψ A E t := by
  obtain ⟨hw,hj,hs⟩ := (axisCanonical_iff hu hq hc).mp h
  obtain ⟨hd,_,he⟩ := (hamilton_wilson_iff hu hq _ _ _ _ _ _).mp hw
  exact constraint_propagates hu hd hj hs
    (Z := fun y => wilsonMagnetic q (A y)) (fun y => divergence_wilsonMagnetic _ (A y))
    he b h₀ t

/-- Pełne więzy na zamrożonej trajektorii wyrażone przez jedno badanie
w chwili 0. Tło jest niezależnym statycznym źródłem. -/
theorem frozen_gauss (hu : normSq u = 1) (hq : q ≠ 0)
    (h : Canonical lam v m r gY q U F (fun _ => constantHiggs u) PiH Ψ)
    (hU : inStabilizer u U) (b : Sites n → ℝ)
    (h₀ : gaussLaw q (axisSite u b) (U 0) (F 0) (constantHiggs u) (PiH 0) (Ψ 0)) (t : ℝ) :
    gaussLaw q (axisSite u b) (U t) (F t) (constantHiggs u) (PiH t) (Ψ t) := by
  obtain ⟨hp,hf⟩ := frozen_momenta hu hq h hU
  obtain ⟨B,hB⟩ := embed_surjective hu hq (U 0) (fun a x => ⟨h.group 0 a x,hU 0 a x⟩)
  have hc := frozen_normal_form hu hq h hU
  let Z := fun s => axisField u (F s)
  obtain ⟨P,⟨_,hP,he,_⟩,_⟩ := canonical_unroll hu hq (E := Z) hB hc
  have ha : axisCanonical u lam v m r gY q Ψ P Z := by
    unfold axisCanonical onAxis
    rw [funext he]
    exact hc
  have hh (s) : constraintAt u q b Ψ P Z s ↔
      gaussLaw q (axisSite u b) (U s) (F s) (constantHiggs u) (PiH s) (Ψ s) := by
    have hz : F s = axisLinks u (Z s) := congrFun hf s
    rw [constraintAt, he, ← hz, hp, Pi.zero_apply]
  exact (hh t).mp (axis_constraint_constant hu hq hP ha b ((hh 0).mpr h₀) t)

/-- Każdy wybór początkowej gałęzi daje dokładnie jedno podniesienie
z siłą Wilsona. Nie narzucamy równań dla A, E lub Ψ po stronie hipotez. -/
theorem frozen_unroll (hu : normSq u = 1) (hq : q ≠ 0)
    (h : Canonical lam v m r gY q U F (fun _ => constantHiggs u) PiH Ψ)
    (hU : inStabilizer u U) {B : LinkArray n} (hB : embed u q B = U 0) :
    ∃! P : ℝ → LinkArray n, P 0 = B ∧ Continuous P ∧ (∀ t, embed u q (P t) = U t) ∧
      hamiltonPath (compactEnergy u m r gY q) Ψ P (fun t => axisField u (F t)) ∧
      (∀ t, currentAligned u r (U t) (Ψ t)) ∧ ∀ t, scalarBalanced u lam v gY (Ψ t) :=
  canonical_unroll hu hq (E := fun t => axisField u (F t)) hB
    (frozen_normal_form hu hq h hU)

/-- Przy zadanym reprezentancie w chwili zerowej warunki są ostrzejsze
niż przy swobodnym wyborze reprezentanta. -/
theorem frozen_fixed_start_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (h : Canonical lam v m r gY q U F (fun _ => constantHiggs u) PiH Ψ)
    (hU : inStabilizer u U) {B : LinkArray n} (hB : embed u q B = U 0) :
    (∃! P : ℝ → LinkArray n, P 0 = B ∧ (∀ t, embed u q (P t) = U t) ∧
      embeddedJRMaxwell u m r gY q Ψ P (fun t => axisField u (F t))) ↔
      flux B = 0 ∧ ∀ t, compactFlat (U t) := by
  let Z := fun s => axisField u (F s)
  have hc := frozen_normal_form hu hq h hU
  have ha (P : ℝ → LinkArray n) (he : ∀ t, embed u q (P t) = U t) :
      axisCanonical u lam v m r gY q Ψ P Z := by
    unfold axisCanonical onAxis
    rw [funext he]
    exact hc
  constructor
  · rintro ⟨P,⟨hp,he,hd⟩,_⟩
    have hf := ((lift_iff hu hq hd).mp (ha P he)).1
    refine ⟨by rw [← hp, hf],fun t => ?_⟩
    rw [← he]
    exact flat_embeds hu q (hf t)
  · rintro ⟨hf,hu'⟩
    obtain ⟨P,⟨hp,hP,he,_⟩,_⟩ := frozen_unroll hu hq h hU hB
    have hf' : ∀ t, flux (P t) = 0 := (real_flat_path_iff hu hq hP).mpr
      ⟨by rw [hp,hf],fun t => by rw [he]; exact hu' t⟩
    refine ⟨P,⟨hp,he,(reduce_iff hu hq hP (ha P he)).mpr hf'⟩,?_⟩
    rintro Q ⟨hq₀,hQ,hd⟩
    have hcQ : Continuous Q := continuous_pi fun a => continuous_pi fun x =>
      continuous_iff_continuousAt.mpr fun t => (hd.2.1 t a x).continuousAt
    exact continuous_lift_unique hu hq hcQ hP (hq₀.trans hp.symm)
      (fun t => (hQ t).trans (he t).symm)

/-- Najsłabsze geometryczne kryterium w kierunku pełny układ → L5.
Prawa strona jest danymi obserwowalnymi na łączach bez wyboru kąta. -/
theorem frozen_reduction_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (h : Canonical lam v m r gY q U F (fun _ => constantHiggs u) PiH Ψ)
    (hU : inStabilizer u U) :
    (∃ P : ℝ → LinkArray n, (∀ t, embed u q (P t) = U t) ∧
      embeddedJRMaxwell u m r gY q Ψ P (fun t => axisField u (F t))) ↔
      ∀ t, compactFlat (U t) := by
  constructor
  · rintro ⟨P,he,hd⟩ t
    have ha : axisCanonical u lam v m r gY q Ψ P (fun s => axisField u (F s)) := by
      unfold axisCanonical onAxis
      rw [funext he]
      exact frozen_normal_form hu hq h hU
    rw [← he]
    exact flat_embeds hu q (((lift_iff hu hq hd).mp ha).1 t)
  · intro hc
    obtain ⟨B,hB,hf⟩ := (flat_representative_iff hu hq
      (fun a x => ⟨h.group 0 a x,hU 0 a x⟩)).mpr (hc 0)
    obtain ⟨P,⟨_,he,hd⟩,_⟩ := (frozen_fixed_start_iff hu hq h hU hB).mpr ⟨hf,hc⟩
    exact ⟨P,he,hd⟩

end SeedCore.V5.B1Restrict
