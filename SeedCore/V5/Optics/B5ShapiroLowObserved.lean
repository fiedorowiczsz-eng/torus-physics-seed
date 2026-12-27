import SeedCore.V5.Optics.B5ShapiroLowPhase
import SeedCore.V5.Optics.B5ShapiroObserved
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
Opóźnienie grupowe dla skończonych zaburzeń ośrodka. Pochodna fazy
pomiaru ma tę samą granicę w zegarze SEED i w zegarze kroku. W samym
zerze kierunki propagacji zlewają się, więc używamy granicy bez punktu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology

private theorem derivative_limit {F G : ℝ → ℝ} {a : ℝ}
    (hs : ContDiffAt ℝ 2 F 0) (hd : HasDerivAt F a 0) (he : G =ᶠ[𝓝[≠] (0 : ℝ)] F) :
    Tendsto (deriv G) (𝓝[≠] (0 : ℝ)) (𝓝 a) := by
  have hh : ContinuousAt (deriv F) 0 :=
    (hs.derivWithin (m := 1) (by norm_num)).continuousAt
  have hu := hh.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  rw [hd.deriv] at hu
  have hv : ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → G x = F x := eventually_nhdsWithin_iff.mp he
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hv.eventually_nhds] with x hx h'
  have heq : G =ᶠ[𝓝 x] F := by
    filter_upwards [eventually_ne_nhds (show x ≠ 0 from hx), h'] with y hy hxy
    exact hxy hy
  exact heq.deriv_eq.symm

variable {N : ℕ} [NeZero N] {dt t : ℝ} {r j : ℕ} {L : List Layer}

/-- Pomiar regularnego przedłużenia. W t mogą być skończone, dowolnie
duże kontrasty, o ile wszystkie wagi pomiarowe są dodatnie. -/
theorem observed_long_clock {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    (hz : g 0 = 0) (hd : HasDerivAt g 1 0)
    (hL : ∀ z ∈ weights L t, 0 < z.1 ∧ 0 < z.2)
    (hl : j ≤ L.length + r) (hr : L.length + r + 1 + j < N) (dt : ℝ) :
    Tendsto (deriv (fun z => observedPhase N dt r j L (g z) t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (lowDelay (weights L t))) := by
  let W := weights L t
  have ha : ContDiffAt ℝ 2 (lowPhase W) (g 0) := by rw [hz]; exact lowPhase_smooth W
  have hb : HasDerivAt (lowPhase W) (lowDelay W) (g 0) := by rw [hz]; exact lowPhase_derivative W
  have hp := ha.comp (f := g) 0 hg
  have hq := hb.comp (h := g) 0 hd
  rw [mul_one] at hq
  refine derivative_limit hp hq ?_
  have hne := hd.tendsto_nhdsNE one_ne_zero
  rw [hz] at hne
  have hsmall (a : ℝ) : ∀ᶠ w in 𝓝 (0 : ℝ), |a * w / 2| < 1 :=
    (show ContinuousAt (fun w : ℝ => |a * w / 2|) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have he : ∀ᶠ w in 𝓝[≠] (0 : ℝ), observedPhase N dt r j L w t = lowPhase W w := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hsmall 1),
      nhdsWithin_le_nhds (hsmall dt)] with w hw hx ht
    exact (observedPhase_eq ⟨hw, hx⟩ ht hl hr hL).trans (lowPhase_eq hw L t)
  exact hne.eventually he

theorem observed_long_wave (hL : ∀ z ∈ weights L t, 0 < z.1 ∧ 0 < z.2)
    (hl : j ≤ L.length + r) (hr : L.length + r + 1 + j < N) (dt : ℝ) :
    Tendsto (fun w => observedDelay N dt r j L w t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (lowDelay (weights L t))) :=
  observed_long_clock (g := fun w => w) contDiffAt_id rfl (hasDerivAt_id' 0) hL hl hr dt

theorem observed_yee_long_wave (hd : dt ≠ 0)
    (hL : ∀ z ∈ weights L t, 0 < z.1 ∧ 0 < z.2)
    (hl : j ≤ L.length + r) (hr : L.length + r + 1 + j < N) :
    Tendsto (fun Ω => observedYeeDelay N dt r j L Ω t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (lowDelay (weights L t))) := by
  have hg : ContDiffAt ℝ 2 (calibrated dt) 0 := by unfold calibrated; fun_prop
  have hz : calibrated dt 0 = 0 := by simp [calibrated]
  have hv : HasDerivAt (calibrated dt) 1 0 := by simpa using calibrated_derivative dt 0 hd
  exact observed_long_clock hg hz hv hL hl hr dt

end SeedCore.V5.B5Shapiro
