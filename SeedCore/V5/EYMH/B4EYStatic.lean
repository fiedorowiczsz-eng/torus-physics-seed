import SeedCore.V5.EYMH.B4EYBFM
import SeedCore.V5.EYMH.B4EYC1

/-! # Dopuszczalność wariacji w fizycznym sektorze statycznym -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Filter Coord
open scoped Topology

/-- Dodatniość N w całym wybranym wykresie statycznym.
Czynnik A zawsze jest dodatni z definicji logarytmu lapse. -/
def StaticPatch (a b : ℝ) (f : Fields) : Prop := ∀ r ∈ Icc a b, 0 < radialN f r

/-- W tej definicji wolno wariować tylko w obrębie sektora statycznego. -/
def StaticStationary (αG lam a b : ℝ) (f : Fields) : Prop :=
  ∀ v, Regular a b v → FixedEnds a b v →
    (∀ᶠ t in 𝓝 (0 : ℝ), StaticPatch a b (vary f v t)) →
      HasDerivAt (fun t => action αG lam a b (vary f v t)) 0 0

variable {a b : ℝ} {f v : Fields}

/-- Istnieje jeden przedział parametrów dla wszystkich promieni naraz. -/
theorem StaticPatch.variation (hn : StaticPatch a b f) (ha : 0 < a)
    (hf : Regular a b f) (hv : Regular a b v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), StaticPatch a b (vary f v t) := by
  have hc : ContinuousOn (radialN f) (Icc a b) := (hf.metric_c1 ha).cont
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le' hc hn
  let d : ℝ → ℝ := fun r => 2 * v mass r / r
  have hd : ContinuousOn d (Icc a b) :=
    ((hv mass).cont.const_mul 2).div continuousOn_id (fun _ hr => radial_ne ha hr)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have hdt : ContinuousAt (fun t : ℝ => |t| * M) 0 :=
    (continuous_id.abs.mul continuous_const).continuousAt
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * M < m :=
    hdt.eventually (gt_mem_nhds (by simpa using hm : |(0 : ℝ)| * M < m))
  filter_upwards [hs] with t ht
  intro r hr
  have hbound : t * d r ≤ |t| * M := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hM r hr) (abs_nonneg _)
  have he : radialN (vary f v t) r = radialN f r - t * d r := by
    unfold radialN metricN vary d
    ring
  rw [he]
  exact sub_pos.mpr ((hbound.trans_lt ht).trans_le (hmin r hr))

theorem StaticPatch.stationary_iff (hn : StaticPatch a b f) (ha : 0 < a)
    (hf : Regular a b f) (αG lam : ℝ) :
    StaticStationary αG lam a b f ↔ Stationary αG lam a b f :=
  ⟨fun hs v hv he => hs v hv he (hn.variation ha hf hv), fun hs v hv he _ => hs v hv he⟩

end SeedCore.V5.B4EY
