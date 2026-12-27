import SeedCore.V5.Green.B8DeltaPeriodic
import SeedCore.V5.Green.B8DeltaPeriodPartition
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
Extending a test supported strictly inside the physical period. The
extension agrees with the original on a neighborhood of the entire
closed cube, so values at the seams are included in the sampling identity.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R δ : ℝ} {x : R3} {f : R3 → ℝ}

/-- The vector removed to place x inside the fundamental half-open cube. -/
def periodShift (L : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 fun a ↦ (⌊(x a + L / 2) / L⌋ : ℝ) * L

def wrap (L : ℝ) (x : R3) := x - periodShift L x

theorem wrap_apply (L : ℝ) (x : R3) (a : Fin 3) :
    wrap L x a = x a - (⌊(x a + L / 2) / L⌋ : ℝ) * L := rfl

theorem wrap_mem (hL : 0 < L) (x : R3) : wrap L x ∈ periodCell L := by
  refine mem_periodCell.mpr fun a ↦ ?_
  have h₁ := (le_div_iff₀ hL).mp (Int.floor_le ((x a + L / 2) / L))
  have h₂ := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((x a + L / 2) / L))
  rw [wrap_apply]
  constructor <;> linarith

theorem cubePeriodic.shift_period {F : Type*} {g : R3 → F} (hp : cubePeriodic L g) (x : R3) :
    Function.Periodic g (periodShift L x) := by
  let m := fun a ↦ ⌊(x a + L / 2) / L⌋
  let v := fun a ↦ m a • (L • axes a)
  have he : periodShift L x = v 0 + v 1 + v 2 := by
    ext a
    fin_cases a <;> simp [SeedCore.V5.B8Delta.periodShift, v, m, axes, zsmul_eq_mul]
  rw [he]
  exact (((hp 0).zsmul (m 0)).add_period ((hp 1).zsmul (m 1))).add_period ((hp 2).zsmul (m 2))

theorem cubePeriodic.wrap_eq {F : Type*} {g : R3 → F} (hp : cubePeriodic L g) (x : R3) :
    g (wrap L x) = g x := (hp.shift_period x).sub_eq x

theorem cubePeriodic_wrap (hL : 0 < L) : cubePeriodic L (wrap L) := by
  intro a y
  ext b
  rw [wrap_apply, wrap_apply]
  by_cases hab : b = a
  · subst b
    simp only [PiLp.add_apply, PiLp.smul_apply, axes, EuclideanSpace.basisFun_apply,
      PiLp.single_eq_same, smul_eq_mul, mul_one]
    rw [show (y a + L + L / 2) / L = (y a + L / 2) / L + 1 by field_simp; ring,
      Int.floor_add_one]
    push_cast
    ring
  · simp [axes, hab]

theorem periodize_eq (hL : 0 < L) (hr : R < L / 2)
    (hs : ∀ y, f y ≠ 0 → ∀ a, |y a| ≤ R)
    (hx : ∀ a, |x a| < L - R) : f (wrap L x) = f x := by
  by_cases he : wrap L x = x
  · rw [he]
  obtain ⟨a, ha⟩ : ∃ a, wrap L x a ≠ x a := by
    by_contra! h
    exact he (by ext a; exact h a)
  let m := ⌊(x a + L / 2) / L⌋
  have hm : m ≠ 0 := by
    intro hz
    change x a - (m : ℝ) * L ≠ x a at ha
    simp [hz] at ha
  have hu : L ≤ |x a - wrap L x a| := by
    have h₁ : 1 ≤ |(m : ℝ)| := by exact_mod_cast (show 1 ≤ |m| from Int.add_one_le_of_lt (abs_pos.mpr hm))
    rw [wrap_apply, sub_sub_cancel, abs_mul, abs_of_pos hL]
    exact le_mul_of_one_le_left hL.le h₁
  have hb : |wrap L x a| ≤ L / 2 := by
    have h := mem_periodCell.mp (wrap_mem hL x) a
    exact abs_le.mpr ⟨h.1, h.2.le⟩
  have htri := abs_sub (x a) (wrap L x a)
  have h₁ : f (wrap L x) = 0 := by
    by_contra hn
    linarith [hs _ hn a, hx a]
  have h₂ : f x = 0 := by
    by_contra hn
    linarith [hs _ hn a]
  rw [h₁, h₂]

theorem contDiffAt_of_periodic_agreement {n : ℕ∞} {r : ℝ} {g : R3 → ℝ} {v y : R3}
    (hf : ContDiff ℝ n f) (hp : Function.Periodic g v)
    (hg : ∀ z : R3, (∀ a, |z a| < r) → g z = f z)
    (hy : ∀ a, |(y - v) a| < r) : ContDiffAt ℝ n g y := by
  have he : ∀ᶠ z in 𝓝 y, ∀ a, |(z - v) a| < r := by
    refine eventually_all.mpr fun a ↦ ?_
    have hc : Continuous (fun z : R3 ↦ |(z - v) a|) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (hy a))
  have hd : ContDiff ℝ n (fun z ↦ f (z - v)) := hf.comp (contDiff_id.sub contDiff_const)
  have he' : g =ᶠ[𝓝 y] (fun z ↦ f (z - v)) := by
    filter_upwards [he] with z hz
    exact (hp.sub_eq z).symm.trans (hg (z - v) hz)
  exact hd.contDiffAt.congr_of_eventuallyEq he'

theorem periodize_contDiff {n : ℕ∞} (hL : 0 < L) (hr : R < L / 2)
    (hs : ∀ y, f y ≠ 0 → ∀ a, |y a| ≤ R) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (f ∘ wrap L) := by
  have hp : cubePeriodic L (f ∘ wrap L) := fun a y ↦ congrArg f (cubePeriodic_wrap hL a y)
  refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
  have h (a : Fin 3) : |wrap L y a| < L - R := by
    have hy := mem_periodCell.mp (wrap_mem hL y) a
    have hb : |wrap L y a| ≤ L / 2 := abs_le.mpr ⟨hy.1, hy.2.le⟩
    linarith
  exact contDiffAt_of_periodic_agreement (r := L - R) (y := y) hf
    (hp.shift_period y) (fun z hz ↦ periodize_eq hL hr hs hz) h

/-- Positive unit-mass bumps for identifying the limiting density at every
interior point. The support statement also holds on the closed cube. -/
theorem exists_periodic_bump (hL : 0 < L) (hx : ∀ a, |x a| < L / 2) (hδ : 0 < δ) :
    ∃ g : R3 → ℝ, cubePeriodic L g ∧ ContDiff ℝ 4 g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y : R3, (∀ a, |y a| ≤ L / 2) → g y ≠ 0 → ‖y - x‖ < δ) ∧
      (∫ y in periodCell L, g y) = 1 := by
  obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image (fun a ↦ |x a|) Finset.univ_nonempty
  let d := min δ ((L / 2 - |x b|) / 2)
  have hd : 0 < d := lt_min hδ (half_pos (sub_pos.mpr (hx b)))
  let φ : ContDiffBump x := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
  let g := φ.normed volume
  let R := |x b| + d
  have hr : R < L / 2 := by
    unfold R
    linarith [hx b, show d ≤ (L / 2 - |x b|) / 2 from min_le_right _ _]
  have hu (y : R3) (hy : g y ≠ 0) : ‖y - x‖ < d := by
    have hm : y ∈ Function.support g := hy
    rwa [show Function.support g = Metric.ball x d from φ.support_normed_eq,
      Metric.mem_ball, dist_eq_norm] at hm
  have hs (y : R3) (hy : g y ≠ 0) (a : Fin 3) : |y a| ≤ R := by
    have h := (PiLp.norm_apply_le (y - x) a).trans_lt (hu y hy)
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h
    have ht := abs_sub_le (y a) (x a) 0
    rw [sub_zero, sub_zero] at ht
    unfold R
    linarith [hb a (Finset.mem_univ _)]
  refine ⟨g ∘ wrap L, fun a y ↦ congrArg g (cubePeriodic_wrap hL a y),
    periodize_contDiff (n := 4) hL hr hs φ.contDiff_normed, fun y ↦ φ.nonneg_normed _, ?_, ?_⟩
  · intro y hy he
    have he' : g (wrap L y) = g y := periodize_eq hL hr hs (fun a ↦ by linarith [hy a])
    exact (hu y (fun hz ↦ he (he'.trans hz))).trans_le (min_le_left _ _)
  · calc
      _ = ∫ y in periodCell L, g y := by
        refine setIntegral_congr_fun (measurableSet_periodCell L) fun y hy ↦ ?_
        apply periodize_eq hL hr hs
        intro a
        have h := mem_periodCell.mp hy a
        rw [abs_lt]
        constructor <;> linarith
      _ = ∫ y, g y := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        by_contra hn
        apply hy
        exact mem_periodCell.mpr fun a ↦
          ⟨(abs_lt.mp ((hs _ hn a).trans_lt hr)).1.le, (abs_lt.mp ((hs _ hn a).trans_lt hr)).2⟩
      _ = 1 := φ.integral_normed

end SeedCore.V5.B8Delta
