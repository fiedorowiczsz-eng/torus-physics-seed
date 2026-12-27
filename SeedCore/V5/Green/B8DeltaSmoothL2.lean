import SeedCore.V5.Green.B8DeltaTorusL2Unique
import SeedCore.V5.Green.B8DeltaResponseProjection

/-!
The C⁴ periodic classes form a dense subspace of the real volume L²
space. This permits estimates made first on classical data to extend
to arbitrary L² sources without a pointwise sampling hypothesis.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real InnerProductSpace Set
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f g : R3 → ℝ}

def periodClass (L : ℝ) (hf : Continuous f) : periodL2 L :=
  (memLp_period_continuous L hf).toLp f

theorem periodClass_ae (L : ℝ) (hf : Continuous f) :
    ⇑(periodClass L hf) =ᵐ[volume.restrict (periodCell L)] f :=
  (memLp_period_continuous L hf).coeFn_toLp

theorem periodClass_inner (L : ℝ) (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (periodClass L hf) (periodClass L hg) = ∫ y in periodCell L, f y * g y :=
  periodPair_inner (memLp_period_continuous L hf) (memLp_period_continuous L hg)

theorem periodClass_norm_sq (L : ℝ) (hf : Continuous f) :
    ‖periodClass L hf‖ ^ 2 = ∫ x in periodCell L, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, periodClass_inner]
  simp only [sq]

theorem periodClass_zero (L : ℝ) :
    periodClass L (show Continuous (0 : R3 → ℝ) from continuous_const) = 0 := by
  exact Lp.ext ((periodClass_ae L continuous_const).trans (Lp.coeFn_zero ℝ 2 _).symm)

theorem periodClass_add (L : ℝ) (hf : Continuous f) (hg : Continuous g) :
    periodClass L (hf.add hg) = periodClass L hf + periodClass L hg := rfl

theorem periodClass_sub (L : ℝ) (hf : Continuous f) (hg : Continuous g) :
    periodClass L (hf.sub hg) = periodClass L hf - periodClass L hg := rfl

theorem periodClass_smul (L c : ℝ) (hf : Continuous f) :
    periodClass L ((continuous_const (y := c)).smul hf : Continuous (fun x ↦ c • f x)) =
      c • periodClass L hf := rfl

theorem periodClass_translate (hL : 0 < L) (hp : cubePeriodic L f) (hf : Continuous f) (x : R3) :
    periodTranslate hL x (periodClass L hf) =
      periodClass L (hf.comp (continuous_id.add (continuous_const (y := x)))) := by
  rw [periodClass, periodTranslate_apply]
  refine Lp.ext (MemLp.coeFn_toLp _ |>.trans ?_)
  refine Filter.EventuallyEq.trans ?_ (periodClass_ae _ _).symm
  filter_upwards with y
  exact hp.wrap_eq _

def periodSmooth (L : ℝ) : Submodule ℝ (periodL2 L) where
  carrier := {u | ∃ f : R3 → ℝ, cubePeriodic L f ∧ ∃ hd : ContDiff ℝ 4 f,
    u = periodClass L hd.continuous}
  zero_mem' := ⟨0, fun _ _ ↦ rfl, contDiff_const, (periodClass_zero L).symm⟩
  add_mem' := by
    rintro u v ⟨f, hp, hf, rfl⟩ ⟨g, hq, hg, rfl⟩
    exact ⟨f + g, fun a x ↦ by simp only [Pi.add_apply, hp a x, hq a x],
      hf.add hg, (periodClass_add L hf.continuous hg.continuous).symm⟩
  smul_mem' := by
    rintro c u ⟨f, hp, hf, rfl⟩
    exact ⟨c • f, fun a x ↦ congrArg (c • ·) (hp a x), contDiff_const.smul hf,
      (periodClass_smul L c hf.continuous).symm⟩

theorem periodSmooth_dense (hL : 0 < L) : Dense (periodSmooth L : Set (periodL2 L)) := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  suffices hh : (periodSmooth L).topologicalClosure = ⊤ by
    intro u
    change u ∈ (periodSmooth L).topologicalClosure
    rw [hh]
    exact Submodule.mem_top
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  have hi : IntegrableOn (u : R3 → ℝ) (periodCell L) volume := (Lp.memLp u).integrable (by norm_num)
  have ht : ∀ᵐ y ∂volume.restrict (periodCell L), y ∈ periodInterior L → u y = 0 := by
    refine (isOpen_periodInterior L).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrable.locallyIntegrableOn _) ?_
    intro φ hφ hc hs
    obtain ⟨R, hr, hR⟩ := periodInterior_margin hL hc hs
    have hp : cubePeriodic L (φ ∘ wrap L) := fun a y ↦ congrArg φ (cubePeriodic_wrap hL a y)
    have hd : ContDiff ℝ 4 (φ ∘ wrap L) := periodize_contDiff hL hr hR (hφ.of_le (by simp))
    have hm : periodClass L hd.continuous ∈ periodSmooth L := ⟨_, hp, hd, rfl⟩
    have he := (Submodule.mem_orthogonal _ _).mp hu _ hm
    have hj := periodPair_inner (memLp_period_continuous L hd.continuous) (Lp.memLp u)
    rw [Lp.toLp_coeFn] at hj
    refine Eq.trans ?_ (hj.symm.trans he)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with y hy
    rw [Function.comp_apply, wrap_on_periodCell hL hy, smul_eq_mul]
  refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 _).symm)
  filter_upwards [ht, periodCell_ae_interior L] with y hy hk
  exact hy hk

theorem periodSmooth_induction (hL : 0 < L) {P : periodL2 L → Prop}
    (hc : IsClosed {u | P u})
    (hs : ∀ φ : R3 → ℝ, cubePeriodic L φ → ∀ hd : ContDiff ℝ 4 φ, P (periodClass L hd.continuous))
    (u : periodL2 L) : P u := by
  refine closure_minimal (s := (periodSmooth L : Set (periodL2 L))) ?_ hc (periodSmooth_dense hL u)
  rintro _ ⟨φ, hp, hd, rfl⟩
  exact hs φ hp hd

end SeedCore.V5.B8Delta
