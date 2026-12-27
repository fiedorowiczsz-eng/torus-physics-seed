import SeedCore.V5.LiePotential.LieASpinModes
import SeedCore.V5.LiePotential.LieADegenerate
import SeedCore.V5.LiePotential.LieATwo
import SeedCore.V5.LiePotential.LieALayer

/-!
# Granica propagacji trzech testów Gaussa

Na pełnej orbicie pozostającej na osi zawsze zachowuje się rzut
abelowy. Przy osobliwych łączach możliwa jest jednak utrata testów
poprzecznych, nawet gdy wszystkie testy zachodzą w chwili zerowej.
W poniższej rodzinie rozwiązujemy równania dokładnie dla całego czasu.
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
open SeedCore.V5.B1YM (Couplings Color asMatrices)
open SeedCore.V5.B1Restrict (axisSite axisLinks gaussLaw gauss_axis_iff densityAligned
  densityAligned_iff colourDensity colour_mixed inFrame_offdiag speed_departure)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings} {q : ℝ}

/-- Test 36A na obrazach rzeczywistego stanu, przy tle b wzdłuż osi. -/
def colourTest (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (s : Space n) : Prop :=
  gaussLaw q (axisSite u b) (links q s.1.1.1) (fun a x => (electric s a x).val)
    (asMatrices s.1.1.2) (asMatrices s.2.2) s.1.2

theorem colourTest_axis (hu : normSq u = 1) (hq : q ≠ 0) (b : Sites n → ℝ) (s : JRState n) :
    colourTest u q b (axisLift u s) ↔ jrGauss u q b s = 0 ∧ densityAligned u s.1 := by
  have he : (fun a x => (electric (axisLift u s) a x).val) = axisLinks u s.2.2 := by
    funext a x
    rw [axisLift,axisState,electric_state,paint,Submodule.coe_smul,axisLinks,axisSite,
      Complex.coe_smul]
    rfl
  rw [colourTest,he]
  change gaussLaw q (axisSite u b) (links q (paint u s.2.1)) (axisLinks u s.2.2)
    (fun _ => blochHiggs u) 0 s.1 ↔ _
  rw [links_paint hu,gauss_axis_iff hu hq]

namespace SpinModes

def data (u : SeedPair) (m r q t : ℝ) : JRState n :=
  (join u (P m r t) (D m r t),periodField q,0)

theorem charge (hu : normSq u = 1) (m r q t : ℝ) :
    jrGauss u q 0 (data (n := n) u m r q t) = 0 :=
  (pair_gauss hu q ((D m r t,P m r t),periodField q,0)).trans (neutral m r q t)

theorem aligned (hu : normSq u = 1) (m r q t : ℝ) :
    densityAligned u (data (n := n) u m r q t).1 ↔ Real.sin (6*r*t) = 0 := by
  rw [data,densityAligned_iff hu]
  constructor
  · intro h
    have hh := h 0
    rw [mixed,parity_origin,Complex.ofReal_one,mul_one] at hh
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero))
  · intro hs x
    rw [mixed,hs,Complex.ofReal_zero,mul_zero]

theorem transverse_density (hu : normSq u = 1) (m r q : ℝ) :
    ∃ K : Color, ∀ (t : ℝ) (x : Sites n),
      colourDensity K.val ((data u m r q t).1 x) =
        8 * paritySign x * Real.sin (6*r*t) := by
  obtain ⟨K,hK,hw⟩ := inFrame_offdiag hu Complex.I
  refine ⟨⟨K,hK⟩,?_⟩
  intro t x
  change colourDensity K (mix u (P m r t x) (D m r t x)) = _
  rw [colour_mixed hu hK,density,sub_self,mul_zero,zero_add,hw,mixed]
  have hi (a b : ℝ) : Complex.I * (-4 * Complex.I * (a : ℂ) * (b : ℂ)) =
      ((4 * a * b : ℝ) : ℂ) := by
    push_cast
    linear_combination (-4 * (a : ℂ) * (b : ℂ)) * Complex.I_sq
  rw [hi,Complex.ofReal_re]
  ring

theorem lift (hu : normSq u = 1) (he : ∀ a, Even (n a)) (hq : q ≠ 0)
    (hg : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    orbit c q (axisLift (n := n) u (data u c.m c.r q 0)) =
      fun t => axisLift u (data u c.m c.r q t) := by
  let Ψ := fun t => join (n := n) u (P c.m c.r t) (D c.m c.r t)
  have hd : embeddedJRMaxwell u c.m c.r c.gY q Ψ 0 0 := by
    rw [hg]
    exact (embeddedJRMaxwell_iff_twoSpecies hu c.m c.r q 0 0 (P c.m c.r) (D c.m c.r)).mpr
      (evolution he c.m c.r q)
  exact period_lift (c := c) hu hq (even_size he) Ψ hd
    (fun _ => balance_at_minimum (c := c) hu hg hv _)

end SpinModes

/-- Utrata dokładnie poprzecznych testów przy wszystkich chwilach
z sin(6rt) ≠ 0. Pozostają zachowane energia, norma oraz lokalny G osiowy.
Dane i stałe nie wymagają szczególnej wartości masy. -/
theorem singular_gauss_loss (hu : normSq u = 1) (he : ∀ a, Even (n a)) (hq : q ≠ 0)
    (hr : c.r ≠ 0) (hg : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    let s := axisLift (n := n) u (SpinModes.data u c.m c.r q 0)
    colourTest u q 0 s ∧
    (∀ t, orbit c q s t = axisLift u (SpinModes.data u c.m c.r q t) ∧
      axisGauss u q 0 (orbit c q s t) = 0 ∧
      (colourTest u q 0 (orbit c q s t) ↔ Real.sin (6*c.r*t) = 0)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ ¬colourTest u q 0 (orbit c q s t) := by
  let s := axisLift (n := n) u (SpinModes.data u c.m c.r q 0)
  have hl (t : ℝ) : orbit c q s t = axisLift u (SpinModes.data u c.m c.r q t) :=
    congrFun (SpinModes.lift (c := c) hu he hq hg hv) t
  have hG (t : ℝ) : colourTest u q 0 (orbit c q s t) ↔ Real.sin (6*c.r*t) = 0 := by
    rw [hl,colourTest_axis hu hq,SpinModes.charge hu,SpinModes.aligned hu,and_iff_right rfl]
  refine ⟨?_,fun t => ⟨hl t,?_,hG t⟩,?_⟩
  · simpa only [s,orbit_zero] using (hG 0).mpr (by rw [mul_zero,Real.sin_zero])
  · rw [hl,axisGauss_lift hu,SpinModes.charge hu]
  · intro ε hε
    have hd : HasDerivAt (fun t => Real.sin (6*c.r*t)) (6*c.r) 0 := by
      simpa only [mul_zero,Real.cos_zero,mul_one,one_mul] using
        ((hasDerivAt_id' (0 : ℝ)).const_mul (6*c.r)).sin
    obtain ⟨t,ht,hl',hn⟩ := speed_departure (by rw [mul_zero,Real.sin_zero]) hd
      (mul_ne_zero (by norm_num) hr) hε
    exact ⟨t,ht,hl',mt (hG t).mp hn⟩

end SeedCore.V5.LieA
