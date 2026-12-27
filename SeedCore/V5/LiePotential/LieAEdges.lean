import SeedCore.V5.LiePotential.LieAGaugeLift
import SeedCore.V5.YangMills.B1RestrictMixed

/-!
# Które przesunięcia zachowują poprzeczną odpowiedź elektryczną?

Stan testowy ma niezerowy wyraz mieszany w dowolnie zadanym kierunku.
Siła leży więc na osi dokładnie wtedy, gdy różniczka wykładnika traci
rząd. Zbiór takich punktów nie ma nietrywialnej symetrii przesunięcia.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (axis mixedDefect current_mixed offdiag_zero_iff)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}

def Along (u : SeedPair) (K : Color) : Prop := K = axis u K.val • fromSeed u

theorem along_force_iff (hu : normSq u = 1) (c : Couplings) (hq : q ≠ 0)
    (s : JRState n) (a : Fin 3) (x : Sites n) :
    Along u (electricRate c q (axisLift u s).1 a x) ↔
      (s.2.1 a x = 0 ∨ Real.sin (q * s.2.1 a x) ≠ 0) → AlignedAt u c.r q s a x := by
  have he : axis u (electricRate c q (axisConfig u s.1 s.2.1) a x).val =
      maxwellRate u c.r q s.1 s.2.1 a x :=
    congrFun (congrFun (electric_projection hu c q s.1 s.2.1) a) x
  change Along u (electricRate c q (axisConfig u s.1 s.2.1) a x) ↔ _
  rw [Along, he]
  change electricRate c q (axisConfig u s.1 s.2.1) a x =
    paint u (maxwellRate u c.r q s.1 s.2.1) a x ↔ _
  constructor
  · intro hf hr L hL
    obtain ⟨D,hD⟩ := (dexp_bijective hu hq hr).surjective (⟨L,hL⟩ : Color)
    have hp := electric_axis hu c q s.1 s.2.1 a x D
    rw [hf,paint_pair,maxwellRate_apply hu,hD] at hp
    have hh := dexp_axis hu q (s.2.1 a x) D
    rw [hD] at hh
    change axis u L = q * axis u D.val at hh
    rw [hh]
    dsimp only at hp
    linarith
  · intro hj
    apply color_ext
    intro K
    rw [electric_axis hu,paint_pair,maxwellRate_apply hu]
    by_cases hr : s.2.1 a x = 0 ∨ Real.sin (q * s.2.1 a x) ≠ 0
    · rw [hj hr _ (dexp q (s.2.1 a x • fromSeed u) K).property, dexp_axis hu]
      ring
    have ha : s.2.1 a x ≠ 0 := fun h => hr (Or.inl h)
    have hs : Real.sin (q * s.2.1 a x) = 0 := Classical.byContradiction fun h => hr (Or.inr h)
    rw [dexp_singular hu ha hs, current_scale, show (fromSeed u).val = blochHiggs u from rfl]
    ring

omit [∀ a, NeZero (n a)] in
theorem along_residual_iff (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ)
    (x : Sites n) (K : Color) :
    Along u (adj (adjoint_unitary (residual_stabilizes hu q h x).1) K) ↔ Along u K := by
  let hG := adjoint_unitary (residual_stabilizes hu q h x).1
  have hH : adj hG (fromSeed u) = fromSeed u :=
    Subtype.ext (residual_stabilizes hu q h x).2
  have hh (t : ℝ) : adj hG (t • fromSeed u) = t • fromSeed u :=
    (map_smul (adjMap hG) t (fromSeed u)).trans (congrArg (t • ·) hH)
  have ha : axis u (adj hG K).val = axis u K.val := gauge_axis hu q h x K.val
  have hi : Function.Injective (adj hG) := Function.LeftInverse.injective (adj_inverse hG)
  change adj hG K = axis u (adj hG K).val • fromSeed u ↔ K = axis u K.val • fromSeed u
  rw [ha]
  constructor
  · intro e
    exact hi (e.trans (hh _).symm)
  · intro e
    exact (congrArg (adj hG) e).trans (hh _)

def edgeProbe (u : SeedPair) (a : Fin 3) (A : LinkArray n) : JRState n :=
  (join u (fun _ => (pauli a pole,0)) (fun _ => (pole,0)),A,0)

theorem probe_mixed (r : ℝ) (a : Fin 3) (x : Sites n) :
    mixedDefect r (fun _ => (pauli a pole,0)) (fun _ => (pole,0)) a x =
      -2 * Complex.I := by
  fin_cases a <;>
    simp [mixedDefect,mixedCoeff,diracInner,hop,pauli,pole,linearStep,pairInner] <;>
    ring

theorem probe_unaligned (hu : normSq u = 1) (r q : ℝ) (a : Fin 3)
    (x : Sites n) (A : LinkArray n) : ¬AlignedAt u r q (edgeProbe u a A) a x := by
  intro h
  have hz : Complex.I * star (gridLink q A a x) *
      mixedDefect r (fun _ => (pauli a pole,0)) (fun _ => (pole,0)) a x = 0 := by
    apply (offdiag_zero_iff hu _).mp
    intro K hK
    have hh := h K hK
    simp only [edgeProbe,current_mixed hu hK,add_eq_left] at hh
    exact hh
  have hn : star (gridLink q A a x) ≠ 0 := by
    intro h₀
    have h₁ := gridLink_unit q A a x
    rw [h₀,zero_mul] at h₁
    exact zero_ne_one h₁
  rw [probe_mixed] at hz
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hn)
    (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero) hz

theorem regular_translation (hq : q ≠ 0) (d : ℝ)
    (hr : ∀ b : ℝ, (b = 0 ∨ Real.sin (q*b) ≠ 0) ↔
      (b+d = 0 ∨ Real.sin (q*(b+d)) ≠ 0)) : d = 0 := by
  by_contra hd
  have hh := (hr 0).mp (Or.inl rfl)
  rw [zero_add] at hh
  have hs := hh.resolve_left hd
  have hπ : q * (Real.pi / q) = Real.pi := by field_simp
  have hn : Real.sin (q * (Real.pi/q + d)) ≠ 0 := by
    rw [mul_add,hπ,Real.sin_add,Real.sin_pi,Real.cos_pi,zero_mul,zero_add,neg_one_mul]
    exact neg_ne_zero.mpr hs
  have hz := (hr (Real.pi/q)).mpr (Or.inr hn)
  rw [hπ,Real.sin_pi] at hz
  exact (hz.resolve_left (div_ne_zero Real.pi_ne_zero hq)) rfl

/-- Samo zachowanie osiowości siły dla wszystkich danych osiowych
wymusza zerowy gradient na badanej krawędzi. -/
theorem along_forces_rigid (hu : normSq u = 1) (c : Couplings) (hq : q ≠ 0)
    (h : Sites n → ℝ) (a : Fin 3) (x : Sites n)
    (hr : ∀ s : JRState n, Along u (electricRate c q (axisLift u s).1 a x) ↔
      Along u (electricRate c q (axisLift u (axisGauge u q h s)).1 a x)) :
    h (after a x) - h x = 0 := by
  apply regular_translation hq
  intro b
  let A : LinkArray n := fun _ _ => b
  have he := hr (edgeProbe u a A)
  rw [along_force_iff hu c hq,along_force_iff hu c hq,aligned_gauge_iff hu] at he
  simp only [probe_unaligned hu c.r q a x A,imp_false] at he
  exact not_iff_not.mp he

end SeedCore.V5.LieA
