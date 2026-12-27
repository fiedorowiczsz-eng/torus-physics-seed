import SeedCore.V5.EYMH.B4BirkDerivatives
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
Integration of a closed form in the orbit plane. The inverse function theorem
supplies a genuine change of coordinates, including a smooth local inverse.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

def form (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem form_apply (a b : ℝ) (v : Plane) : form a b v = a * v.1 + b * v.2 := rfl

@[simp] theorem form_et (a b : ℝ) : form a b et = a := by simp [form_apply, et]
@[simp] theorem form_er (a b : ℝ) : form a b er = b := by simp [form_apply, er]

theorem form_deriv {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v w : Plane) :
    fderiv ℝ (fun q => form (f q) (g q)) p v w =
      fderiv ℝ f p v * w.1 + fderiv ℝ g p v * w.2 := by
  have hd : fderiv ℝ (fun q => form (f q) (g q)) p =
      (fderiv ℝ f p).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (fderiv ℝ g p).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    ((hf.hasFDerivAt.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hg.hasFDerivAt.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).fderiv
  exact congrArg (fun l : Plane →L[ℝ] Plane →L[ℝ] ℝ => l v w) hd

theorem form_symmetric {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hc : fderiv ℝ f p er = fderiv ℝ g p et) (v w : Plane) :
    fderiv ℝ (fun q => form (f q) (g q)) p v w =
    fderiv ℝ (fun q => form (f q) (g q)) p w v := by
  rw [form_deriv hf hg, form_deriv hf hg,
    dual_apply (fderiv ℝ f p) v, dual_apply (fderiv ℝ g p) v,
    dual_apply (fderiv ℝ f p) w, dual_apply (fderiv ℝ g p) w, hc]
  ring

/-- A primitive on any convex open subdomain. No topological condition on the
entire physical domain beyond connectedness will be used. -/
theorem time_primitive {V : Set Plane} (ho : IsOpen V) (hv : Convex ℝ V)
    {f g : Plane → ℝ} (hf : ContDiffOn ℝ 2 f V) (hg : ContDiffOn ℝ 2 g V)
    (hc : ∀ p ∈ V, fderiv ℝ f p er = fderiv ℝ g p et) :
    ∃ T : Plane → ℝ, ContDiffOn ℝ 3 T V ∧
      ∀ p ∈ V, HasFDerivAt T (form (f p) (g p)) p := by
  have hw : ContDiffOn ℝ 2 (fun p => form (f p) (g p)) V :=
    (hf.smul_const _).add (hg.smul_const _)
  have hs (p : Plane) (hp : p ∈ V) := form_symmetric
    ((hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by norm_num))
    ((hg.contDiffAt (ho.mem_nhds hp)).differentiableAt (by norm_num)) (hc p hp)
  obtain ⟨T, hd⟩ := hv.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (hw.differentiableOn (by norm_num)) hs
  refine ⟨T, ?_, hd⟩
  change ContDiffOn ℝ (2 + 1) T V
  rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
  exact ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp,
    hw.congr fun p hp => (hd p hp).fderiv⟩

def timeMap (T : Plane → ℝ) (p : Plane) : Plane := (T p, p.2)

/-- The Jacobian of the radius-preserving coordinate change is triangular. -/
def timeLinear (a b : ℝ) (ha : a ≠ 0) : Plane ≃L[ℝ] Plane where
  toFun v := (a * v.1 + b * v.2, v.2)
  invFun v := ((v.1 - b * v.2) / a, v.2)
  left_inv v := by
    apply Prod.ext
    · change (a * v.1 + b * v.2 - b * v.2) / a = v.1
      field_simp
      ring
    · rfl
  right_inv v := by
    apply Prod.ext
    · change a * ((v.1 - b * v.2) / a) + b * v.2 = v.1
      field_simp
      ring
    · rfl
  map_add' v w := by
    ext <;> simp
    ring
  map_smul' c v := by
    ext <;> simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem timeMap_deriv {T : Plane → ℝ} {p : Plane} {a b : ℝ}
    (hT : HasFDerivAt T (form a b) p) (ha : a ≠ 0) :
    HasFDerivAt (timeMap T) (timeLinear a b ha : Plane →L[ℝ] Plane) p := by
  have he : (timeLinear a b ha : Plane →L[ℝ] Plane) =
      (form a b).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [he]
  exact hT.prodMk hasFDerivAt_snd

/-- Explicit certificate of a coordinate chart, with a `C³` inverse on its open target. -/
structure IsTimeChart (T : Plane → ℝ) (e : OpenPartialHomeomorph Plane Plane)
    (p : Plane) (U : Set Plane) : Prop where
  map_eq : (e : Plane → Plane) = timeMap T
  center : p ∈ e.source
  subset : e.source ⊆ U
  smooth : ContDiffOn ℝ 3 e e.source
  smooth_inv : ContDiffOn ℝ 3 e.symm e.target

theorem time_chart {V : Set Plane} (ho : IsOpen V) {p : Plane} (hp : p ∈ V)
    {T : Plane → ℝ} (ht : ContDiffOn ℝ 3 T V)
    (hn : ∀ q ∈ V, fderiv ℝ T q et ≠ 0) :
    ∃ e, IsTimeChart T e p V := by
  have hd (q : Plane) (hq : q ∈ V) :
      HasFDerivAt (timeMap T)
        (timeLinear (fderiv ℝ T q et) (fderiv ℝ T q er) (hn q hq) : Plane →L[ℝ] Plane) q := by
    apply timeMap_deriv _ (hn q hq)
    have hq' := (ht.contDiffAt (ho.mem_nhds hq)).differentiableAt (by norm_num)
    have hform : form (fderiv ℝ T q et) (fderiv ℝ T q er) = fderiv ℝ T q := by
      apply ContinuousLinearMap.ext
      intro v
      rw [form_apply, dual_apply (fderiv ℝ T q) v]
      ring
    rw [hform]
    exact hq'.hasFDerivAt
  have hc : ContDiffOn ℝ 3 (timeMap T) V := ht.prodMk contDiffOn_snd
  have hcp := hc.contDiffAt (ho.mem_nhds hp)
  let e := (hcp.toOpenPartialHomeomorph (timeMap T) (hd p hp) (by norm_num)).restrOpen V ho
  have he : e.source ⊆ V := fun _ h => h.2
  have hp' : p ∈ e.source := ⟨hcp.mem_toOpenPartialHomeomorph_source (hd p hp) (by norm_num), hp⟩
  refine ⟨e, rfl, hp', he, hc.mono he, ?_⟩
  intro q hq
  have hq' := he (e.map_target hq)
  exact (e.contDiffAt_symm hq (hd (e.symm q) hq') (hc.contDiffAt (ho.mem_nhds hq'))).contDiffWithinAt

end SeedCore.V5.B4Birk
