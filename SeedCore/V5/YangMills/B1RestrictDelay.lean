import SeedCore.V5.YangMills.B1RestrictOscillationFlow
import SeedCore.V5.YangMills.B1RestrictLift
import SeedCore.V5.YangMills.B1RestrictDeparture

/-!
# Niewystarczalność bilansu źródeł wyłącznie w chwili zerowej

W całym czasie zachodzą pełny G bez zewnętrznego źródła, równania L5
oraz wariacja ograniczona Wilsona. Na starcie oba brakujące bilanse
są spełnione, po czym układ dowolnie szybko traci osiowość prądu
i przy włączonym sprzężeniu skalarnym traci też równowagę Higgsa.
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


namespace Oscillation

open Real (cos sin)
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {m g ω q : ℝ}

theorem factor_rate (hw : ω ≠ 0) (m g : ℝ) :
    HasDerivAt (fun t => cos (ω * t) * (amplitude m g ω t).im) (-m) 0 := by
  have hh := (hasDerivAt_id' (0 : ℝ)).const_mul ω
  simp only [amplitude_im]
  simpa only [mul_zero,mul_one,Real.sin_zero,Real.cos_zero,zero_div,neg_zero,zero_mul,zero_add,
    div_self hw,one_mul] using! hh.cos.mul ((hh.sin.div_const ω).const_mul (-m))

theorem delayed (hu : normSq u = 1) (hw : ω ≠ 0) (hm : m ≠ 0)
    (lam r g q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧
      ¬currentAligned (n := n) u r (embed u q 0) (state u m g ω t) ∧
      (scalarBalanced (n := n) u lam 1 g (state u m g ω t) ↔ g = 0) := by
  obtain ⟨t,ht,ht',hn⟩ := speed_departure (by simp [amplitude_im]) (factor_rate hw m g)
    (neg_ne_zero.mpr hm) hε
  refine ⟨t,ht,ht',?_,?_⟩
  · exact fun h => hn ((aligned_iff hu _ _ _ _).mp h)
  · rw [state,balanced_iff hu,mul_eq_zero,or_iff_left hn]

theorem full_iff (hu : normSq u = 1) (hq : q ≠ 0) (hw : ω ≠ 0)
    (he : m ^ 2 + g ^ 2 = ω ^ 2) (lam r : ℝ) :
    axisCanonical (n := n) u lam 1 m r g q (state u m g ω) 0 0 ↔ m = 0 := by
  rw [lift_iff hu hq (solution hu hw he r q)]
  constructor
  · intro h
    by_contra hm
    obtain ⟨t,_,_,hn,_⟩ := delayed (n := n) hu hw hm lam r g q zero_lt_one
    exact hn (h.2.1 t)
  · rintro rfl
    refine ⟨fun _ => ?_,fun t => ?_,fun t => ?_⟩
    · funext a b x
      exact flux_zero a b x
    · simp [state,aligned_iff hu,amplitude_im]
    · simp [state,balanced_iff hu,amplitude_im]

theorem initial_tests_insufficient (hu : normSq u = 1) (hq : q ≠ 0) (hm : m ≠ 0)
    (lam r g : ℝ) :
    ∃ Ψ : ℝ → DoubletField n,
      embeddedJRMaxwell u m r g q Ψ 0 0 ∧ hamiltonPath (compactEnergy u m r g q) Ψ 0 0 ∧
      (∀ t, gaussLaw q 0 (embed u q 0) 0 (constantHiggs u) 0 (Ψ t)) ∧
      (∀ t, jrChargeCurrent u r q (embed u q 0) (Ψ t) = 0) ∧
      currentAligned u r (embed u q 0) (Ψ 0) ∧ scalarBalanced u lam 1 g (Ψ 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧
        ¬currentAligned u r (embed u q 0) (Ψ t) ∧ (scalarBalanced u lam 1 g (Ψ t) ↔ g = 0)) ∧
      ¬axisCanonical u lam 1 m r g q Ψ 0 0 := by
  let w := Real.sqrt (m ^ 2 + g ^ 2)
  have he : m ^ 2 + g ^ 2 = w ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hw : w ≠ 0 := by unfold w; positivity
  have hd := solution (n := n) hu hw he r q
  refine ⟨state u m g w,hd,(simultaneous_iff hu hq hd).mpr ?_,?_,
    fun _ => charge_current hu _ _ _ _,?_,?_,fun _ => delayed hu hw hm lam r g q,
    fun h => hm ((full_iff hu hq hw he lam r).mp h)⟩
  · intro t
    funext a b x
    exact flux_zero a b x
  · intro t
    have hs : axisSite (n := n) u 0 = 0 := by ext; simp [axisSite]
    have hf : axisLinks (n := n) u 0 = 0 := by ext; simp [axisLinks,axisSite]
    simpa only [hs,hf,state] using gauss (n := n) hu hq (cos (w * t)) (amplitude m g w t)
  · simp [state,aligned_iff hu,amplitude_im]
  · simp [state,balanced_iff hu,amplitude_im]

end Oscillation

end SeedCore.V5.B1Restrict
