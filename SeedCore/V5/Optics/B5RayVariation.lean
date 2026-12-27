import SeedCore.V5.Optics.B5RayCalculus
import SeedCore.V5.Optics.B5RayDuBois

/-!
Fermat's principle on a finite segment. We vary the actual path and take the
ordinary derivative of the integral of the refractive index times the speed.
The variations themselves need not have unit speed. The only differentiability
of the medium required here is local to the image of the reference path.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ} {γ η : ℝ → E} {n : E → ℝ}

/-- The optical time in units with vacuum light speed one. -/
def opticalTime (n : E → ℝ) (γ : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, n (γ t) * ‖deriv γ t‖

def vary (γ η : ℝ → E) (e t : ℝ) : E := γ t + e • η t

theorem vary_fixes_endpoints (hη : IsTest a b η) (e : ℝ) :
    vary γ η e a = γ a ∧ vary γ η e b = γ b := by
  simp [vary, hη.2.1, hη.2.2]

theorem deriv_vary {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hη : DifferentiableAt ℝ η t) (e : ℝ) :
    deriv (vary γ η e) t = vary (deriv γ) (deriv η) e t :=
  (hγ.hasDerivAt.add (hη.hasDerivAt.const_smul e)).deriv

/-- Local C¹ regularity, positivity and a nonvanishing tangent on a segment. -/
structure RegularSegment (n : E → ℝ) (γ : ℝ → E) (a b : ℝ) : Prop where
  lt : a < b
  diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ γ t
  velocity : ∀ t ∈ Icc a b, ContinuousAt (deriv γ) t
  regular : ∀ t ∈ Icc a b, deriv γ t ≠ 0
  index : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 n (γ t)
  positive : ∀ t ∈ Icc a b, 0 < n (γ t)

/-- Stationarity stated directly for the scalar optical-time functional. -/
def Stationary (n : E → ℝ) (γ : ℝ → E) (a b : ℝ) : Prop :=
  ∀ η, IsTest a b η → HasDerivAt (fun e => opticalTime n (vary γ η e) a b) 0 0

theorem vary_continuousAt {e t : ℝ} (hγ : ContinuousAt γ t) (hη : ContinuousAt η t) :
    ContinuousAt (Function.uncurry (vary γ η)) (e, t) :=
  (hγ.comp continuousAt_snd).add (continuousAt_fst.smul (hη.comp continuousAt_snd))

theorem vary_hasDerivAt (γ η : ℝ → E) (e t : ℝ) :
    HasDerivAt (fun u => vary γ η u t) (η t) e := by
  simpa only [vary, id_eq, one_smul] using
    (((hasDerivAt_id e).smul_const (η t)).const_add (γ t))

/-- A common neighbourhood in the variation parameter works for the entire
segment. In particular small variations stay in the positive regular domain. -/
theorem RegularSegment.variation_neighbourhood (h : RegularSegment n γ a b)
    (hη : ContDiff ℝ 1 η) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      ContDiffAt ℝ 1 n (vary γ η e t) ∧ 0 < n (vary γ η e t) ∧
      vary (deriv γ) (deriv η) e t ≠ 0 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have hx := vary_continuousAt (e := 0) (h.diff t ht).continuousAt
    (hη.continuous.continuousAt (x := t))
  have hv := vary_continuousAt (e := 0) (h.velocity t ht)
    ((contDiff_one_iff_deriv.mp hη).2.continuousAt (x := t))
  have h₁ : ∀ᶠ x in 𝓝 (γ t), ContDiffAt ℝ 1 n x ∧ 0 < n x :=
    ((h.index t ht).eventually (by simp)).and
      ((h.index t ht).continuousAt.eventually (lt_mem_nhds (h.positive t ht)))
  have h₂ : ∀ᶠ v in 𝓝 (deriv γ t), v ≠ 0 := eventually_ne_nhds (h.regular t ht)
  have hc : Tendsto (Function.uncurry (vary γ η)) (𝓝 ((0 : ℝ), t)) (𝓝 (γ t)) := by
    simpa only [Function.uncurry, vary, zero_smul, add_zero] using hx.tendsto
  have hd : Tendsto (Function.uncurry (vary (deriv γ) (deriv η)))
      (𝓝 ((0 : ℝ), t)) (𝓝 (deriv γ t)) := by
    simpa only [Function.uncurry, vary, zero_smul, add_zero] using hv.tendsto
  filter_upwards [hc.eventually h₁, hd.eventually h₂] with p hp hq
  exact ⟨hp.1, hp.2, hq⟩

variable [CompleteSpace E]

/-- Position and velocity differentials of the optical Lagrangian. -/
def force (n : E → ℝ) (x v : E) : E := ‖v‖ • ∇ n x

def momentum (n : E → ℝ) (x v : E) : E := (n x / ‖v‖) • v

theorem lagrangian_hasDerivAt {x v : ℝ → E} {u : ℝ} {dx dv : E}
    (hx : HasDerivAt x dx u) (hv : HasDerivAt v dv u) (hne : v u ≠ 0)
    (hn : DifferentiableAt ℝ n (x u)) :
    HasDerivAt (fun e => n (x e) * ‖v e‖)
      (⟪force n (x u) (v u), dx⟫ + ⟪momentum n (x u) (v u), dv⟫) u := by
  refine ((index_hasDerivAt hn hx).mul (norm_hasDerivAt hv hne)).congr_deriv ?_
  simp only [force, momentum, real_inner_smul_left, div_eq_mul_inv]
  ring

theorem force_continuousAt {A : Type*} [TopologicalSpace A] {x v : A → E} {u : A}
    (hx : ContinuousAt x u) (hv : ContinuousAt v u) (hn : ContDiffAt ℝ 1 n (x u)) :
    ContinuousAt (fun p => force n (x p) (v p)) u :=
  hv.norm.smul ((gradient_continuousAt hn).comp hx)

omit [CompleteSpace E] in
theorem momentum_continuousAt {A : Type*} [TopologicalSpace A] {x v : A → E} {u : A}
    (hx : ContinuousAt x u) (hv : ContinuousAt v u) (hne : v u ≠ 0)
    (hn : ContinuousAt n (x u)) :
    ContinuousAt (fun p => momentum n (x p) (v p)) u :=
  ((hn.comp hx).div hv.norm (norm_ne_zero_iff.mpr hne)).smul hv

set_option maxHeartbeats 650000 in
/-- First variation of the actual integral. This is valid for any C¹ test,
including moving endpoints. No arc-length constraint is imposed on the tests. -/
theorem firstVariation (h : RegularSegment n γ a b) (hη : ContDiff ℝ 1 η) :
    HasDerivAt (fun e => opticalTime n (vary γ η e) a b)
      (∫ t in a..b, ⟪force n (γ t) (deriv γ t), η t⟫ +
        ⟪momentum n (γ t) (deriv γ t), deriv η t⟫) 0 := by
  let X := vary γ η
  let V := vary (deriv γ) (deriv η)
  let L : ℝ → ℝ → ℝ := fun e t => n (X e t) * ‖V e t‖
  let D : ℝ → ℝ → ℝ := fun e t =>
    ⟪force n (X e t) (V e t), η t⟫ + ⟪momentum n (X e t) (V e t), deriv η t⟫
  have hi : HasDerivAt (fun e => ∫ t in a..b, L e t) (∫ t in a..b, D 0 t) 0 := by
    apply firstVariationOnStrip h.lt.le
    filter_upwards [h.variation_neighbourhood hη] with e he
    intro t ht
    obtain ⟨hn, _, hne⟩ := he t ht
    have hc := hη.continuous.continuousAt (x := t)
    have hd : ContinuousAt (deriv η) t := (contDiff_one_iff_deriv.mp hη).2.continuousAt
    have hx := vary_continuousAt (e := e) (h.diff t ht).continuousAt hc
    have hv := vary_continuousAt (e := e) (h.velocity t ht) hd
    have hn' : ContDiffAt ℝ 1 n (Function.uncurry X (e, t)) := hn
    have hne' : Function.uncurry V (e, t) ≠ 0 := hne
    have hc' : ContinuousAt (fun p : ℝ × ℝ => η p.2) (e, t) := hc.comp continuousAt_snd
    have hd' : ContinuousAt (fun p : ℝ × ℝ => deriv η p.2) (e, t) :=
      ContinuousAt.comp (f := @Prod.snd ℝ ℝ) (g := deriv η) (x := (e, t)) hd continuousAt_snd
    refine ⟨?_, ?_, ?_⟩
    · exact (hn'.continuousAt.comp (f := Function.uncurry X) hx).mul hv.norm
    · have hforce := force_continuousAt (n := n) hx hv hn'
      have hmom := momentum_continuousAt (n := n) hx hv hne' hn'.continuousAt
      exact (hforce.inner (𝕜 := ℝ) hc').add (hmom.inner (𝕜 := ℝ) hd')
    · exact lagrangian_hasDerivAt (n := n) (x := fun u => X u t) (v := fun u => V u t)
        (vary_hasDerivAt γ η e t) (vary_hasDerivAt (deriv γ) (deriv η) e t) hne
        (hn.differentiableAt one_ne_zero)
  have heq : (fun e => opticalTime n (vary γ η e) a b) = fun e => ∫ t in a..b, L e t := by
    funext e
    apply integral_congr
    intro t ht
    rw [uIcc_of_le h.lt.le] at ht
    change n (vary γ η e t) * ‖deriv (vary γ η e) t‖ =
      n (vary γ η e t) * ‖vary (deriv γ) (deriv η) e t‖
    rw [deriv_vary (h.diff t ht) ((contDiff_one_iff_deriv.mp hη).1 t)]
  rw [heq]
  simpa only [D, X, V, vary, zero_smul, add_zero] using hi

/-- An extremum along every endpoint-fixed variation is stationary. -/
theorem stationary_of_extremal (h : RegularSegment n γ a b)
    (he : ∀ η, IsTest a b η → IsLocalExtr (fun e => opticalTime n (vary γ η e) a b) 0) :
    Stationary n γ a b := by
  intro η hη
  have hd := firstVariation h hη.1
  exact hd.congr_deriv ((he η hη).hasDerivAt_eq_zero hd)

end SeedCore.V5.B5Ray
