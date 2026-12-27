import SeedCore.V5.Optics.B5ShapiroLowPorts
import SeedCore.V5.Optics.B5ShapiroResponse

/-!
Transmitancja otwartego stosu ma gładkie przedłużenie w pobliżu zera.
Współczynnik liniowy jej fazy wynika z różniczkowania uporządkowanego
iloczynu rzeczywistych komórek w regularnych współrzędnych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open ComplexConjugate

/-- Długość optyczna w granicy długofalowej dla zadanej listy wag. -/
def lowLength (L : List (ℝ × ℝ)) : ℝ :=
  ((L.map Prod.fst).sum + (L.map Prod.snd).sum) / 2

def lowDelay (L : List (ℝ × ℝ)) : ℝ := lowLength L - L.length

theorem lowLength_cons (z : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    lowLength (z :: L) = (z.1 + z.2) / 2 + lowLength L := by
  simp only [lowLength, List.map_cons, List.sum_cons]
  ring

theorem lowDelay_cons (z : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    lowDelay (z :: L) = ((z.1 + z.2) / 2 - 1) + lowDelay L := by
  rw [lowDelay, lowLength_cons, List.length_cons, lowDelay]
  push_cast
  ring

theorem lowLength_vacuum (n : ℕ) : lowLength (List.replicate n (1, 1)) = n := by
  induction n with
  | zero => simp [lowLength]
  | succ n ih =>
    rw [List.replicate_succ, lowLength_cons, ih]
    push_cast
    ring

set_option maxHeartbeats 600000 in
theorem lowAlpha_derivative (L : List (ℝ × ℝ)) :
    HasDerivAt (lowAlpha L) (Complex.I * (lowLength L : ℂ)) 0 := by
  have hy := (lowFlux_smooth.differentiableAt two_ne_zero).hasDerivAt
  have hc := conj_derivative hy
  obtain ⟨hf, hg⟩ := lowRun_derivative L (fun _ => 1) lowFlux
    (hasDerivAt_const (0 : ℝ) (1 : ℂ)) hy
  have h := (hg.sub (hc.mul hf)).div (hy.sub hc) lowFlux_gap
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [div_eq_iff (pow_ne_zero 2 lowFlux_gap)]
  simp only [lowRun_zero, lowFlux_zero, Complex.conj_I, lowLength, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination -2 * Complex.I * (((L.map Prod.fst).sum : ℝ) : ℂ) * Complex.I_sq

def lowRelative (L : List (ℝ × ℝ)) (w : ℝ) : ℂ :=
  conj (lowAlpha (List.replicate L.length (1, 1)) w) / conj (lowAlpha L w)

def lowPhase (L : List (ℝ × ℝ)) (w : ℝ) : ℝ := Complex.arg (lowRelative L w)

theorem lowRelative_zero (L : List (ℝ × ℝ)) : lowRelative L 0 = 1 := by
  simp [lowRelative, lowAlpha_zero]

/-- Przy niezerowej częstości obie definicje względnej fazy transmisji
są równe. -/
theorem lowPhase_eq {w : ℝ} (hw : w ≠ 0) (L : List Layer) (t : ℝ) :
    excessPhase L w t = lowPhase (weights L t) w := by
  rw [excessPhase, relative_eq, lowPhase, lowRelative, lowAlpha_eq hw, lowAlpha_eq hw,
    weights_zero, show (weights L t).length = L.length by simp [weights]]

theorem lowRelative_derivative (L : List (ℝ × ℝ)) :
    HasDerivAt (lowRelative L) (Complex.I * (lowDelay L : ℂ)) 0 := by
  have ha := conj_derivative (lowAlpha_derivative (List.replicate L.length (1, 1)))
  have hb := conj_derivative (lowAlpha_derivative L)
  have hn : conj (lowAlpha L 0) ≠ 0 := by simp [lowAlpha_zero]
  refine (ha.div hb hn).congr_deriv ?_
  simp only [lowAlpha_zero, lowLength_vacuum, lowDelay, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_sub, map_one]
  ring

theorem lowPhase_derivative (L : List (ℝ × ℝ)) :
    HasDerivAt (lowPhase L) (lowDelay L) 0 :=
  arg_derivative_at_one (lowRelative_zero L) (lowRelative_derivative L)

theorem lowRelative_smooth (L : List (ℝ × ℝ)) : ContDiffAt ℝ 2 (lowRelative L) 0 := by
  have h (R : List (ℝ × ℝ)) := Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp
    (0 : ℝ) (lowAlpha_smooth R)
  have hn : conj (lowAlpha L 0) ≠ 0 := by simp [lowAlpha_zero]
  have hs := (h (List.replicate L.length (1, 1))).mul ((h L).inv hn)
  unfold lowRelative
  simp only [div_eq_mul_inv]
  exact hs

theorem lowPhase_smooth (L : List (ℝ × ℝ)) : ContDiffAt ℝ 2 (lowPhase L) 0 := by
  have hl : ContDiffAt ℂ 2 Complex.log (lowRelative L 0) :=
    Complex.contDiffAt_log (by rw [lowRelative_zero]; exact Complex.one_mem_slitPlane)
  have h := Complex.imCLM.contDiff.contDiffAt.comp (0 : ℝ)
    ((hl.restrict_scalars ℝ).comp 0 (lowRelative_smooth L))
  unfold lowPhase
  simpa [Function.comp_def, Complex.log_im] using h

end SeedCore.V5.B5Shapiro
