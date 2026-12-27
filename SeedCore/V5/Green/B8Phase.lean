import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
Sharp observation test for an oscillator. The number of ticks per period
need not be integral. Two independent floor operations place a tick next
to a true period and still inside the given window.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time.Clock
open Filter Topology

theorem cubic :
    Tendsto (fun x : ℝ => (Real.arcsin x - x) / x ^ 3) (𝓝[≠] 0) (𝓝 (1/6)) := by
  let v : ℝ → ℝ := fun x => Real.sqrt (1-x^2)
  have he : ∀ᶠ x in 𝓝[≠] (0:ℝ), -1 < x ∧ x < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one))
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun x => 1 / v x - 1) (g' := fun x => 3*x^2)
    ?_ (Eventually.of_forall fun x => ?_) ?_ ?_ ?_ ?_
  · filter_upwards [he] with x hx
    exact (Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).sub (hasDerivAt_id' x)
  · simpa using! (hasDerivAt_id' x).pow 3
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (show x ≠ 0 from hx))
  · simpa using! (Real.continuous_arcsin.sub continuous_id').continuousWithinAt
      (x := 0) (s := ({0}ᶜ : Set ℝ)) |>.tendsto
  · simpa using! (continuous_id'.pow 3 : Continuous (fun x : ℝ => x ^ 3)).continuousWithinAt
      (x := 0) (s := ({0}ᶜ : Set ℝ)) |>.tendsto
  · have hv : Tendsto v (𝓝[≠] 0) (𝓝 1) := by
      have hh : Continuous v := by unfold v; fun_prop
      simpa [v] using hh.continuousWithinAt (x := 0) (s := ({0}ᶜ : Set ℝ)) |>.tendsto
    have hu : Tendsto (fun x => 1 / (3*v x*(1+v x))) (𝓝[≠] 0) (𝓝 (1/6)) := by
      convert (tendsto_const_nhds (x := (1:ℝ))).div
        ((hv.const_mul 3).mul (hv.const_add 1)) (by norm_num) using 2
      norm_num
    apply hu.congr'
    filter_upwards [self_mem_nhdsWithin, he] with x hx hb
    have hp : 0 < 1 - x^2 := by nlinarith [hb.1,hb.2]
    have hn : x ≠ 0 := hx
    have hpos : 0 < v x := Real.sqrt_pos.mpr hp
    have hs : (v x)^2 = 1 - x^2 := Real.sq_sqrt hp.le
    field_simp
    nlinarith

def angle (w d : ℝ) := 2 * Real.arcsin (w*d/2)

theorem angle_defect {w d : ℕ → ℝ} {a : ℝ}
    (hw : Tendsto w atTop (𝓝 a)) (ha : 0 < a) (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ N, 0 < d N) :
    Tendsto (fun N => (angle (w N) (d N) - w N*d N) / d N^3) atTop (𝓝 (a^3/24)) := by
  have hx : Tendsto (fun N => w N*d N/2) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hw.mul hd).div_const 2,?_⟩
    filter_upwards [hw.eventually (lt_mem_nhds ha)] with N h
    exact (half_pos (mul_pos h (hp N))).ne'
  have hu := (cubic.comp hx).mul ((hw.pow 3).div_const 4)
  rw [show (1:ℝ)/6 * (a^3/4) = a^3/24 by ring] at hu
  refine hu.congr' ?_
  filter_upwards [hw.eventually (lt_mem_nhds ha)] with N h
  have hh := hp N
  dsimp only [Function.comp_apply,angle]
  field_simp
  ring

def turns (w d b : ℝ) : ℕ := ⌊b / ((2*Real.pi/w)*d^2)⌋₊
def index (w d b : ℝ) : ℕ := ⌊((turns w d b:ℝ)*(2*Real.pi/w)) / d⌋₊

theorem nearby {w d b : ℝ} (hw : 0 < w) (hd : 0 < d) (hb : 0 < b) :
    let k := index w d b
    let j := turns w d b
    k*d^3 ≤ b ∧ b - (2*Real.pi/w)*d^2 - d^3 ≤ k*d^3 ∧
    -(w*d) ≤ k*(w*d) - j*(2*Real.pi) ∧ k*(w*d) - j*(2*Real.pi) ≤ 0 := by
  let P := 2*Real.pi/w
  let j := turns w d b
  let k := index w d b
  have hP : 0 < P := by unfold P; positivity
  have h₀ : (j:ℝ)*(P*d^2) ≤ b := (le_div_iff₀ (by positivity : 0 < P*d^2)).mp
    (Nat.floor_le (by positivity))
  have h₁ : b < ((j:ℝ)+1)*(P*d^2) :=
    (div_lt_iff₀ (by positivity : 0 < P*d^2)).mp (Nat.lt_floor_add_one _)
  have h₂ : (k:ℝ)*d ≤ j*P := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have h₃ : (j:ℝ)*P < ((k:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hid : (j:ℝ)*P*w = j*(2*Real.pi) := by rw [mul_assoc,div_mul_cancel₀ _ hw.ne']
  change (k:ℝ)*d^3 ≤ b ∧ b - P*d^2 - d^3 ≤ k*d^3 ∧
    -(w*d) ≤ k*(w*d) - j*(2*Real.pi) ∧ k*(w*d) - j*(2*Real.pi) ≤ 0
  rw [← hid]
  refine ⟨?_,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg d)]
  · linarith [mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hd)]
  · linarith [mul_lt_mul_of_pos_right h₃ hw]
  · linarith [mul_le_mul_of_nonneg_right h₂ hw.le]

theorem drift {w d α : ℕ → ℝ} {a b L : ℝ} (hw : Tendsto w atTop (𝓝 a)) (ha : 0 < a)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ N, 0 < d N) (hb : 0 < b)
    (hs : Tendsto (fun N => (α N - w N*d N)/d N^3) atTop (𝓝 L)) :
    Tendsto (fun N => let k := index (w N) (d N) b
       |Real.cos (k*α N) - Real.cos (k*(w N*d N))|) atTop (𝓝 |Real.cos (b*L)-1|) := by
  let k := fun N => index (w N) (d N) b
  let j := fun N => turns (w N) (d N) b
  let rem := fun N => (k N:ℝ)*(w N*d N) - (j N:ℝ)*(2*Real.pi)
  have hh := hw.eventually (lt_mem_nhds ha)
  have hk : Tendsto (fun N => (k N:ℝ)*d N^3) atTop (𝓝 b) := by
    have hu : Tendsto (fun N => b-(2*Real.pi/w N)*d N^2-d N^3) atTop (𝓝 b) := by
      simpa using ((((tendsto_const_nhds (x := 2*Real.pi)).div hw ha.ne').mul (hd.pow 2)).const_sub b).sub (hd.pow 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_ ?_
    · exact hh.mono fun N h => (nearby h (hp N) hb).2.1
    · exact hh.mono fun N h => (nearby h (hp N) hb).1
  have hr : Tendsto rem atTop (𝓝 0) := by
    have ht : Tendsto (fun N => -(w N*d N)) atTop (𝓝 0) := by simpa using (hw.mul hd).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · exact hh.mono fun N h => (nearby h (hp N) hb).2.2.1
    · exact hh.mono fun N h => (nearby h (hp N) hb).2.2.2
  have hq : Tendsto (fun N => (k N:ℝ)*α N - (j N:ℝ)*(2*Real.pi)) atTop (𝓝 (b*L)) := by
    have hu := (hk.mul hs).add hr
    rw [add_zero] at hu
    refine hu.congr fun N => ?_
    dsimp only [rem]
    have h := hp N
    field_simp
    ring
  have hu := (((Real.continuous_cos.tendsto _).comp hq).sub ((Real.continuous_cos.tendsto _).comp hr)).abs
  rw [Real.cos_zero] at hu
  exact hu.congr fun N => by simp only [Function.comp_apply,rem,Real.cos_sub_nat_mul_two_pi,k]

theorem necessary {w d α T : ℕ → ℝ} {a L : ℝ}
    (hw : Tendsto w atTop (𝓝 a)) (ha : 0 < a) (hd : Tendsto d atTop (𝓝 0))
    (hp : ∀ N, 0 < d N) (hT : ∀ N, 0 ≤ T N)
    (hs : Tendsto (fun N => (α N - w N*d N)/d N^3) atTop (𝓝 L)) (hl : L ≠ 0)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k : ℕ, (k:ℝ)*d N ≤ T N →
      |Real.cos (k*α N) - Real.cos (k*(w N*d N))| < ε) :
    Tendsto (fun N => T N*d N^2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min he
    (div_pos (by positivity : 0 < 2 * Real.pi) (abs_pos.mpr hl)))
  obtain ⟨hle,hu⟩ := lt_min_iff.mp hb'
  have hsmall : |b*L| < 2*Real.pi := by
    rw [abs_mul, abs_of_pos hb]
    exact (lt_div_iff₀ (abs_pos.mpr hl)).mp hu
  have hz : 0 < |Real.cos (b*L) - 1| := by
    apply abs_pos.mpr
    rw [sub_ne_zero]
    exact (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp hsmall).1 (abs_lt.mp hsmall).2).not.mpr
      (mul_ne_zero hb.ne' hl)
  have hu' := (drift hw ha hd hp hb hs).eventually (lt_mem_nhds (half_lt_self hz))
  filter_upwards [hw.eventually (lt_mem_nhds ha), hu',hc _ (half_pos hz)] with N h h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (hT N) (sq_nonneg _))]
  by_contra! hlarge
  have ht : (index (w N) (d N) b:ℝ)*d N ≤ T N := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (hp N))
    rw [mul_assoc, ← pow_succ']
    exact (nearby h (hp N) hb).1.trans (hle.le.trans hlarge)
  exact (not_lt_of_ge h₁.le) (h₂ _ ht)

end SeedCore.V5.B8Time.Clock
