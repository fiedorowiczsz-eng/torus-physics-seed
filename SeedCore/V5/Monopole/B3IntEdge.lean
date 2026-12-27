import SeedCore.V5.Monopole.B3IntPhase
import SeedCore.V5.Monopole.B3IntGreen
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Fazy zorientowanych krawędzi i pokrycie sfery

Na krótkiej krawędzi znak potencjału ustalamy według jej punktu początkowego.
Przy znaku ujemnym dodajemy różnicę azymutów końców. Na wspólnej łacie
taka korekta dokładnie wyrównuje fazy obu potencjałów.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Set Real MeasureTheory

theorem line_integrable {f : ℝ → Space} {s a b : ℝ} (h : ContDiff ℝ 2 f)
    (hz : ∀ t ∈ uIcc a b, f t 2 + s ≠ 0) :
    IntervalIntegrable (fun t => potential s (f t) (deriv f t)) volume a b := by
  have hf := coord_continuous h.continuous
  have hd := coord_continuous (h.continuous_deriv (by norm_num))
  have hm : Continuous (fun t => minorXY (f t) (deriv f t)) :=
    ((hf 0).mul (hd 1)).sub ((hf 1).mul (hd 0))
  exact (hm.continuousOn.div ((hf 2).add continuous_const).continuousOn hz).intervalIntegrable

/-- Przejście między cechami na krawędzi zawartej w jednej gałęzi argumentu. -/
theorem line_change {f : ℝ → Space} {a b : ℝ} {c : ℂ} (h : ContDiff ℝ 2 f)
    (hn : ∀ t, ‖f t‖ = 1) (hc : ∀ t ∈ uIcc a b, c * xy (f t) ∈ Complex.slitPlane) :
    phase (line 1 f a b) =
      phase (line (-1) f a b) + (azimuth (f b) - azimuth (f a)) := by
  have hz (t) (ht : t ∈ uIcc a b) :=
    denominators_ne (hn t) (right_ne_zero_of_mul (Complex.slitPlane_ne_zero (hc t ht)))
  have hp := line_integrable (a := a) (b := b) (s := 1) h (fun t ht => (hz t ht).1)
  have hm := line_integrable (a := a) (b := b) (s := -1) h (fun t ht => (hz t ht).2)
  have he : line 1 f a b - line (-1) f a b =
      2 * (c * xy (f b)).arg - 2 * (c * xy (f a)).arg := by
    unfold line
    rw [← intervalIntegral.integral_sub hp hm]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 2 * (c * xy (f t)).arg)
    · intro t ht
      exact transition_deriv (h.differentiable (by norm_num) t).hasDerivAt (hn t) (hc t ht)
    · exact hp.sub hm
  have ha := phase_transition (hc a left_mem_uIcc) (hc b right_mem_uIcc)
  rw [← ha, ← he, map_sub]
  abel

/-- Jedna wartość na wspólnym boku dwóch małych prostokątów. -/
def edge (f : ℝ → Space) (a b : ℝ) : Real.Angle :=
  if 0 ≤ f a 2 then phase (line 1 f a b)
  else phase (line (-1) f a b) + (azimuth (f b) - azimuth (f a))

theorem edge_const (n : Space) (a b : ℝ) : edge (fun _ => n) a b = 0 := by
  simp [edge, line, potential, minorXY]

/-- Dwie półsfery otwarte i łaty równikowe z lokalną gałęzią argumentu. -/
inductive Zone where
  | north
  | south
  | overlap (c : ℂ)

namespace Zone

def patch : Zone → Set Space
  | north => {n | 0 < n 2}
  | south => {n | n 2 < 0}
  | overlap c => {n | c * xy n ∈ Complex.slitPlane}

def sign : Zone → ℝ
  | south => -1
  | _ => 1

def offset : Zone → Space → Real.Angle
  | south => azimuth
  | _ => fun _ => 0

theorem sign_sq (z : Zone) : z.sign ^ 2 = 1 := by cases z <;> norm_num [sign]

theorem isOpen_patch (z : Zone) : IsOpen z.patch := by
  cases z with
  | north => exact isOpen_lt continuous_const (coord_continuous continuous_id 2)
  | south => exact isOpen_lt (coord_continuous continuous_id 2) continuous_const
  | overlap c =>
    exact Complex.isOpen_slitPlane.preimage (continuous_const.mul xy.continuous)

theorem cover {n : Space} (hn : ‖n‖ = 1) : ∃ z : Zone, n ∈ z.patch := by
  rcases lt_trichotomy (n 2) 0 with hs | he | hp
  · exact ⟨south, hs⟩
  · have hx : xy n ≠ 0 := by
      intro hx
      have hh := xy_normSq hn
      rw [hx, map_zero, he] at hh
      norm_num at hh
    refine ⟨overlap (xy n)⁻¹, ?_⟩
    change (xy n)⁻¹ * xy n ∈ Complex.slitPlane
    rw [inv_mul_cancel₀ hx]
    exact Complex.one_mem_slitPlane
  · exact ⟨north, hp⟩

theorem denom_ne {n : Space} {z : Zone} (hn : ‖n‖ = 1) (hz : n ∈ z.patch) :
    n 2 + z.sign ≠ 0 := by
  cases z with
  | north =>
    change 0 < n 2 at hz
    exact (add_pos hz zero_lt_one).ne'
  | south =>
    change n 2 < 0 at hz
    change n 2 + -1 ≠ 0
    rw [← sub_eq_add_neg]
    exact sub_ne_zero.mpr (hz.trans zero_lt_one).ne
  | overlap c =>
    change c * xy n ∈ Complex.slitPlane at hz
    exact (denominators_ne hn (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz))).1

theorem edge_eq {f : ℝ → Space} {a b : ℝ} {z : Zone} (h : ContDiff ℝ 2 f)
    (hn : ∀ t, ‖f t‖ = 1) (hz : ∀ t ∈ uIcc a b, f t ∈ z.patch) :
    edge f a b = phase (line z.sign f a b) + (z.offset (f b) - z.offset (f a)) := by
  cases z with
  | north =>
    have hp : 0 < f a 2 := hz a left_mem_uIcc
    simp [edge, hp.le, sign, offset]
  | south =>
    have hm : f a 2 < 0 := hz a left_mem_uIcc
    simp [edge, hm.not_ge, sign, offset]
  | overlap c =>
    simp only [sign, offset, sub_self, add_zero]
    unfold edge
    split
    · rfl
    · exact (line_change (c := c) h hn hz).symm

end Zone

end SeedCore.V5.B3Int
