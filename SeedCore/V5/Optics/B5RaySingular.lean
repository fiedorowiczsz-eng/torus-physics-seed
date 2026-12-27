import SeedCore.V5.Optics.B5RayDynamics
import SeedCore.V5.Optics.B5RayRadial

/-!
Sharp domain caveat. A smooth positive profile on the punctured space need
not give a complete ray. For 1/r an incoming radial trajectory cannot even
be extended as a differentiable optical-momentum trajectory through the
centre, whatever finite value one assigns there.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {n : E → ℝ} {x v y w : ℝ → E} {s : ℝ} {I : Set ℝ}

/-- Uniqueness for the implicit optical momentum equation. Only the reference
trajectory has to be known to stay in the regular part of the medium.
Continuity of position and optical momentum suffices for the competing path. -/
theorem IsRayOn.unique_of_regular (h : IsRayOn n x v I) (h' : IsRayOn n y w I)
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : ∀ t ∈ I, ContDiffAt ℝ 2 n (x t)) (hp : ∀ t ∈ I, 0 < n (x t))
    (hs : s ∈ I) (hx : x s = y s) (hv : v s = w s) : EqOn x y I ∧ EqOn v w I := by
  let X : ℝ → E × E := fun u => (x u, n (x u) • v u)
  let Y : ℝ → E × E := fun u => (y u, n (y u) • w u)
  have hX : ContinuousOn X I :=
    fun u hu => ((h u hu).1.prodMk (h u hu).2).continuousAt.continuousWithinAt
  have hY : ContinuousOn Y I :=
    fun u hu => ((h' u hu).1.prodMk (h' u hu).2).continuousAt.continuousWithinAt
  let U := {t | t ∈ I ∧ X t = Y t}
  have eq (t : ℝ) (ht : t ∈ U) : x t = y t ∧ v t = w t := by
    have e₁ : x t = y t := congrArg Prod.fst ht.2
    have e₂ : n (x t) • v t = n (y t) • w t := congrArg Prod.snd ht.2
    rw [← e₁] at e₂
    exact ⟨e₁, (smul_right_inj (hp t ht.1).ne').mp e₂⟩
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro t ht
    obtain ⟨h₁, h₂⟩ := eq t ht
    have hy : Tendsto y (𝓝 t) (𝓝 (x t)) := h₁.symm ▸ (h' t ht.1).1.continuousAt.tendsto
    let J := {u | u ∈ I ∧ ContDiffAt ℝ 2 n (y u) ∧ 0 < n (y u)}
    have hj : J ∈ 𝓝 t := inter_mem (ho.mem_nhds ht.1) (hy.eventually
      (((hn t ht.1).eventually (by simp)).and
        ((hn t ht.1).continuousAt.eventually (lt_mem_nhds (hp t ht.1)))))
    have hφ := h.solves (fun u hu => (hn u hu).differentiableAt two_ne_zero) hp
    have hψ : SolvesOn (rayField n) (fun u => (y u, w u)) J := by
      have hy' : IsRayOn n y w J := fun u hu => h' u hu.1
      exact hy'.solves (fun _ hu => hu.2.1.differentiableAt two_ne_zero) (fun _ hu => hu.2.2)
    have he := (hφ.mono (show J ⊆ I from fun _ hu => hu.1)).unique_near hψ hj
      (rayField_contDiffAt (hn t ht.1) (hp t ht.1)) (Prod.ext h₁ h₂)
    filter_upwards [ho.mem_nhds ht.1, he] with u hu heu
    have eu : x u = y u := congrArg Prod.fst heu
    have ev : v u = w u := congrArg Prod.snd heu
    exact ⟨hu, by simp only [X, Y, eu, ev]⟩
  have hs' : s ∈ U := ⟨hs, by simp only [X, Y, hx, hv]⟩
  have heq : EqOn X Y U := fun _ ht => ht.2
  have hub : closure U ∩ I ⊆ U := by
    have he : EqOn X Y (closure U ∩ I) := heq.of_subset_closure
      (hX.mono inter_subset_right) (hY.mono inter_subset_right)
      (fun _ ht => ⟨subset_closure ht, ht.1⟩) inter_subset_left
    exact fun _ ht => ⟨ht.2, he ht⟩
  have hall := hc.subset_of_closure_inter_subset hu ⟨s, hs, hs'⟩ hub
  exact ⟨fun t ht => (eq t (hall ht)).1, fun t ht => (eq t (hall ht)).2⟩

variable {ρ : ℝ → ℝ} {e : E}

omit [CompleteSpace E] in
theorem incoming_ne_zero (he : ‖e‖ = 1) {t : ℝ} (ht : t < 1) : (1 - t) • e ≠ 0 :=
  smul_ne_zero (sub_pos.mpr ht).ne' (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero))

/-- The incoming radial line solves the exact nonlinear equation up to
contact with the centre, for every positive differentiable radial index. -/
theorem incoming_ray (he : ‖e‖ = 1) (hn : ∀ q : E, q ≠ 0 → DifferentiableAt ℝ (radial ρ) q)
    (hp : ∀ r : ℝ, 0 < r → 0 < ρ r) :
    IsRayOn (radial ρ) (fun t => (1 - t) • e) (fun _ => -e) (Iio 1) := by
  intro t ht
  have hx : HasDerivAt (fun u : ℝ => (1 - u) • e) (-e) t := by
    simpa only [id_eq, neg_smul, one_smul] using ((hasDerivAt_id t).const_sub 1).smul_const e
  have hne := incoming_ne_zero he ht
  have hd := hn _ hne
  refine ⟨hx, (ray_product_iff (v := fun _ => -e) hx hd (hp _ (norm_pos_iff.mpr hne))).mpr ?_⟩
  have ha : acceleration (radial ρ) ((1 - t) • e) (-e) = 0 := by
    rw [acceleration, gradient_radial hd, smul_smul]
    simp only [real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one, neg_smul, smul_neg, neg_neg, sub_self, smul_zero]
  rw [ha]
  exact hasDerivAt_const t _

/-- Finite-time collision forced by uniqueness before the singular time. -/
theorem incoming_collision (he : ‖e‖ = 1)
    (hn : ∀ q : E, q ≠ 0 → ContDiffAt ℝ 2 (radial ρ) q)
    (hp : ∀ r : ℝ, 0 < r → 0 < ρ r)
    (hr : IsRayOn (radial ρ) x v univ) (hx : x 0 = e) (hv : v 0 = -e) :
    x 1 = 0 ∧ EqOn x (fun t => (1 - t) • e) (Iio 1) ∧ EqOn v (fun _ => -e) (Iio 1) := by
  have h := incoming_ray he (fun q hq => (hn q hq).differentiableAt two_ne_zero) hp
  have h' : IsRayOn (radial ρ) x v (Iio 1) := fun t _ => hr t (mem_univ t)
  obtain ⟨h₁, h₂⟩ := h.unique_of_regular h' isOpen_Iio isPreconnected_Iio
    (fun _ ht => hn _ (incoming_ne_zero he ht))
    (fun _ ht => hp _ (norm_pos_iff.mpr (incoming_ne_zero he ht)))
    (show (0 : ℝ) ∈ Iio 1 by simp) (by simp [hx]) hv.symm
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t =>
    (hr t (mem_univ _)).1.continuousAt
  have hm : (1 : ℝ) ∈ closure (Iio 1) := by simp [closure_Iio]
  have hlim := h₁.symm.closure hc (by fun_prop) hm
  exact ⟨by simpa using hlim, h₁.symm, h₂.symm⟩

/-- Genuine obstruction for a singular medium. On positive radii ρ(r)=1/r,
so multiplying the continuous optical momentum by the continuous radius
would give a nonzero constant before contact and zero at contact. -/
theorem inverse_radius_no_global (he : ‖e‖ = 1)
    (hρ : ∀ r : ℝ, 0 < r → ρ r = r⁻¹) :
    ¬ ∃ x v : ℝ → E, x 0 = e ∧ v 0 = -e ∧ IsRayOn (radial ρ) x v univ := by
  rintro ⟨x, v, hx, hv, hr⟩
  have hn (q : E) (hq : q ≠ 0) : ContDiffAt ℝ 2 (radial ρ) q := by
    apply radial_contDiffAt hq
    refine (contDiffAt_id.inv (norm_ne_zero_iff.mpr hq)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (norm_pos_iff.mpr hq)] with r h
    exact hρ r h
  have hp (r : ℝ) (hr : 0 < r) : 0 < ρ r := by rw [hρ r hr]; exact inv_pos.mpr hr
  obtain ⟨hz, h₁, h₂⟩ := incoming_collision he hn hp hr hx hv
  let M : ℝ → E := fun t => ‖x t‖ • (ρ ‖x t‖ • v t)
  have hc : Continuous M := continuous_iff_continuousAt.mpr fun t =>
    (hr t (mem_univ _)).1.continuousAt.norm.smul (hr t (mem_univ _)).2.continuousAt
  have hM : EqOn M (fun _ => -e) (Iio 1) := by
    intro t ht
    have hne : x t ≠ 0 := by rw [h₁ ht]; exact incoming_ne_zero he ht
    change ‖x t‖ • (ρ ‖x t‖ • v t) = -e
    rw [hρ _ (norm_pos_iff.mpr hne), smul_inv_smul₀ (norm_ne_zero_iff.mpr hne), h₂ ht]
  have hm : (1 : ℝ) ∈ closure (Iio 1) := by simp [closure_Iio]
  have hlim : (0 : E) = -e := by
    simpa only [M, hz, norm_zero, zero_smul] using hM.closure hc continuous_const hm
  have he0 : e = 0 := neg_eq_zero.mp hlim.symm
  simp [he0] at he

end SeedCore.V5.B5Ray
