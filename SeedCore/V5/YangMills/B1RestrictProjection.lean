import SeedCore.V5.YangMills.B1RestrictNoGo
import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Rzutowanie całych rozwiązań JR–Maxwella

Wyrzucenie rzeczywistej wartości A zachowuje Ψ, U oraz E. Dla pary rozwiązań
o tym samym rzucie startowym ustalamy ścisłe kryterium identyczności rzutów
przez cały czas. Wykorzystujemy jednoznaczność rzeczywistego zagadnienia
początkowego z L5, włącznie z niezerowym sprzężeniem chiralnym.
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

variable {n : Fin 3 → ℕ} {u : SeedPair} {m r gY q : ℝ}

def projected (u : SeedPair) (q : ℝ) (s : JRState n) :
    DoubletField n × NonAbelianLinks n 2 × LinkArray n :=
  (s.1, embed u q s.2.1, s.2.2)

theorem projected_eq {s z : JRState n} :
    projected u q s = projected u q z ↔
      s.1 = z.1 ∧ embed u q s.2.1 = embed u q z.2.1 ∧ s.2.2 = z.2.2 := by
  simp only [projected, Prod.mk.injEq]

theorem embed_translate (hu : normSq u = 1) {A B : LinkArray n}
    (h : embed u q A = embed u q B) (C : LinkArray n) :
    embed u q (C - (A - B)) = embed u q C := by
  apply (embed_eq_iff_mod hu _ _ _).mpr
  intro a x
  obtain ⟨k,hk⟩ := (embed_eq_iff_mod hu _ _ _).mp h a x
  refine ⟨-k, ?_⟩
  simp only [Pi.sub_apply, Int.cast_neg]
  linear_combination -hk

variable [∀ a, NeZero (n a)]

abbrev follows (u : SeedPair) (m r gY q : ℝ) (s : ℝ → JRState n) : Prop :=
  embeddedJRMaxwell u m r gY q (fun t => (s t).1) (fun t => (s t).2.1)
    (fun t => (s t).2.2)

/-- Stałe przesunięcie podniesienia pozostaje rozwiązaniem, jeśli zachowuje
obie obserwowane przez równania wielkości, U i rzeczywisty strumień. -/
theorem follows_translate (hu : normSq u = 1) {s : ℝ → JRState n} (hs : follows u m r gY q s)
    {A B : LinkArray n} (he : embed u q A = embed u q B) (hf : flux A = flux B) :
    follows u m r gY q (fun t => ((s t).1, (s t).2.1 - (A - B), (s t).2.2)) := by
  have hm (C : LinkArray n) : magnetic (C - (A - B)) = magnetic C := by
    rw [magnetic_sub, magnetic_sub, (magnetic_eq_iff _ _).mpr hf, sub_self, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro t x
    simp only [embed_translate hu he]
    exact hs.1 t x
  · intro t a x
    exact (hs.2.1 t a x).sub_const ((A - B) a x)
  · intro t a x
    simp only [hm, embed_translate hu he]
    exact hs.2.2 t a x

/-- Przy zgodnym rzucie startowym ta sama ewolucja pola elektrycznego
wymusza zgodność rzeczywistych strumieni już w chwili początkowej. -/
theorem flux_eq_of_same_electric {s z : ℝ → JRState n}
    (hs : follows u m r gY q s) (hz : follows u m r gY q z)
    (h₀ : projected u q (s 0) = projected u q (z 0))
    (hE : ∀ t, (s t).2.2 = (z t).2.2) : flux (s 0).2.1 = flux (z 0).2.1 := by
  apply (magnetic_eq_iff _ _).mp
  obtain ⟨hp,he,_⟩ := projected_eq.mp h₀
  funext a x
  have h := hs.2.2 0 a x
  simp only [hE, he, hp] at h
  exact sub_left_inj.mp (h.unique (hz.2.2 0 a x))

/-- Elementarny warunek konieczny i wystarczający zgodności całych rzutów.
Zgodność w chwili zerowej wystarcza po dodaniu jednego pola, rzeczywistego F. -/
theorem projected_trajectories_iff (hu : normSq u = 1) {s z : ℝ → JRState n}
    (hs : follows u m r gY q s) (hz : follows u m r gY q z)
    (h₀ : projected u q (s 0) = projected u q (z 0)) :
    (∀ t, projected u q (s t) = projected u q (z t)) ↔ flux (s 0).2.1 = flux (z 0).2.1 := by
  constructor
  · intro h
    exact flux_eq_of_same_electric hs hz h₀ fun t => (projected_eq.mp (h t)).2.2
  · intro hf
    obtain ⟨hp,he,hE⟩ := projected_eq.mp h₀
    let y : ℝ → JRState n :=
      fun t => ((s t).1, (s t).2.1 - ((s 0).2.1 - (z 0).2.1), (s t).2.2)
    have hy : follows u m r gY q y := follows_translate hu hs he hf
    have hy₀ : y 0 = z 0 := by simp only [y, hp, hE, sub_sub_cancel, Prod.mk.eta]
    have hzy : y = z :=
      (embeddedJRMaxwell_global hu m r gY q (z 0)).unique ⟨hy₀,hy⟩ ⟨rfl,hz⟩
    intro t
    rw [← hzy]
    exact projected_eq.mpr ⟨rfl, (embed_translate hu he _).symm, rfl⟩

theorem vacuum_gauss (u : SeedPair) (q : ℝ) (A : LinkArray n) :
    jrGauss u q 0 (0,A,0) = 0 := by
  funext x
  simp [jrGauss, divergence, diff, jrChargeDensity, jrInner, diracInner, pairInner]

/-- Dwa globalne rozwiązania zgodne z Gaussem bez tła, o tej samej energii
startowej i identycznych zwartych danych startowych, dają różne E(t).
Oba mają w chwili zerowej znikające pole elektryczne i materię. -/
theorem two_projected_solutions (hu : normSq u = 1) (m r gY q : ℝ)
    {b : Fin 3} (hb : 1 < n b) :
    ∃ s z : ℝ → JRState n, follows u m r gY q s ∧ follows u m r gY q z ∧
      (s 0).1 = 0 ∧ (s 0).2.2 = 0 ∧ projected u q (s 0) = projected u q (z 0) ∧
      (∀ t, jrGauss u q 0 (s t) = 0 ∧ jrGauss u q 0 (z t) = 0) ∧
      (∀ t, jrCoupledEnergy u m r gY q (s t) = jrCoupledEnergy u m r gY q (z t)) ∧
      ∃ t, (s t).2.2 ≠ (z t).2.2 := by
  obtain ⟨A,he,hW,hm⟩ := neg_lift_pair hu q hb
  obtain ⟨s,⟨hs₀,hs,hsG,_,_,hsW⟩,_⟩ :=
    embeddedJRMaxwell_Cauchy hu m r gY q 0 (0,A,0) (vacuum_gauss u q A)
  obtain ⟨z,⟨hz₀,hz,hzG,_,_,hzW⟩,_⟩ :=
    embeddedJRMaxwell_Cauchy hu m r gY q 0 (0,-A,0) (vacuum_gauss u q (-A))
  have he₀ : projected u q (s 0) = projected u q (z 0) := by
    rw [hs₀, hz₀]
    exact projected_eq.mpr ⟨rfl,he,rfl⟩
  refine ⟨s,z,hs,hz, by rw [hs₀], by rw [hs₀], he₀,
    fun t => ⟨hsG t, hzG t⟩, ?_, ?_⟩
  · intro t
    rw [hsW, hzW]
    simp only [jrCoupledEnergy, he, hW 0]
  · by_contra! h
    have hf := flux_eq_of_same_electric (s := s) (z := z) hs hz he₀ h
    rw [hs₀, hz₀] at hf
    exact hm ((magnetic_eq_iff _ _).mpr hf)

end SeedCore.V5.B1Restrict
