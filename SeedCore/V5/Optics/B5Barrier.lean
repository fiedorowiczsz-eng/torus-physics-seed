import SeedCore.V5.Optics.B5Asymptote
import SeedCore.V5.Optics.B5RayBouguer

/-! No assumption that the extremal stays in the smooth exterior.
Approach from the past fixes the conserved quantity before any possible
first encounter with the edge. That encounter is then impossible. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Stationary
open SeedCore.V5.B5Ray SeedCore.V5.B5Bend
open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_SUNConfinementAndOpticalMetric SeedCore.L5_UnifiedEYMHPlebanski
open scoped ContDiff

variable {n dn : ℝ → ℝ} {b : ℝ}

variable (E : Outer n dn b) {x : ℝ → Plane}

structure Incoming (n : ℝ → ℝ) (b : ℝ) (x : ℝ → Plane) : Prop where
  variational : FermatArc (radial n) x
  left : Tendsto (coord 0 x) atBot atBot
  height : Tendsto (coord 1 x) atBot (𝓝 b)

theorem Incoming.radial_limit (h : Incoming n b x) : Tendsto (fun s => ‖x s‖) atBot atTop := by
  refine tendsto_atTop_mono (fun t => (neg_le_abs (coord 0 x t)).trans ?_)
    (tendsto_neg_atBot_atTop.comp h.left)
  rw [plane_norm]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem past_law (h : Incoming n b x) {T : ℝ} (he : ∀ t < T, E.cut < ‖x t‖) :
    IsRayOn (radial n) x (deriv x) (Iio T) := by
  intro t ht
  change t < T at ht
  obtain ⟨y,hy,hy'⟩ := exists_between ht
  have hh := h.variational
  have hr : RegularSegment (radial n) x (t-1) y :=
    ⟨by linarith,fun t _ => (contDiff_one_iff_deriv.mp hh.1).1 t,
      fun _ _ => (contDiff_one_iff_deriv.mp hh.1).2.continuousAt,
      fun s _ => norm_ne_zero_iff.mp (by rw [hh.2.1 s]; exact one_ne_zero),
      fun s hs => exterior_regular E (he s (hs.2.trans_lt hy')),
      fun s hs => E.n_pos (he s (hs.2.trans_lt hy')).le⟩
  exact ((stationary_iff_isRayOn hr (fun s _ => hh.2.1 s)).mp
    (hh.2.2 _ _ hr.lt)) t ⟨by linarith,hy⟩

def L (n : ℝ → ℝ) (x : ℝ → Plane) (t : ℝ) :=
  angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1) (radial n) (x t) (deriv x t)

theorem past_invariants (hn : Tendsto n atTop (𝓝 1)) (h : Incoming n b x)
    {T : ℝ} (he : ∀ t < T, E.cut < ‖x t‖) :
    Tendsto (coord 0 (deriv x)) atBot (𝓝 1) ∧ Tendsto (coord 1 (deriv x)) atBot (𝓝 0) ∧
    ∀ t < T, L n x t = -b := by
  have hh := h.variational
  have hs := past_law E h he
  have hL (s : ℝ) (hs' : s < T) (t : ℝ) (ht : t < T) : L n x t = L n x s :=
    hs.angular_conserved (EuclideanSpace.proj 0) (EuclideanSpace.proj 1)
      isOpen_Iio isPreconnected_Iio (fun u hu => (exterior_regular E (he u hu)).differentiableAt
        one_ne_zero) hs' ht
  let c := L n x (T-1)
  have hc : ∀ᶠ t in atBot, n ‖x t‖ * (coord 0 x t * coord 1 (deriv x) t -
      coord 1 x t * coord 0 (deriv x) t) = c := by
    filter_upwards [eventually_lt_atBot T] with t ht
    exact hL _ (sub_lt_self T zero_lt_one) _ ht
  have hd (s : ℝ) := plane_derivative.mp ((contDiff_one_iff_deriv.mp hh.1).1 s).hasDerivAt
  have hu (s : ℝ) : coord 0 (deriv x) s ^ 2 + coord 1 (deriv x) s ^ 2 = 1 := by
    have hu := hh.2.1 s
    rw [plane_norm] at hu
    exact (Real.sq_sqrt (by positivity : 0 ≤ deriv x s 0 ^ 2 + deriv x s 1 ^ 2)).symm.trans
      (by rw [hu,one_pow])
  have hv : Continuous (coord 0 (deriv x)) :=
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).continuous.comp
      (contDiff_one_iff_deriv.mp hh.1).2
  have hi := hn.comp h.radial_limit
  obtain ⟨h₁,h₂⟩ := direction (fun t => (hd t).1) hv h.left h.height hi hu hc
  have h₃ := height_moment (fun t => (hd t).1) (fun t => (hd t).2) h.left h.height hi h₁ hc
  exact ⟨h₁,h₂,fun t ht => (hL _ (sub_lt_self T zero_lt_one) t ht).trans h₃⟩

include E in
theorem outside (hn : Tendsto n atTop (𝓝 1)) (h : Incoming n b x) :
    ∀ t, E.cut < ‖x t‖ := by
  by_contra! hbad
  let S := {t : ℝ | ‖x t‖ ≤ E.cut}
  have hs : IsClosed S := isClosed_le h.variational.1.continuous.norm continuous_const
  have hnS : S.Nonempty := hbad
  obtain ⟨a,ha⟩ := eventually_atBot.mp (h.radial_limit.eventually (eventually_gt_atTop E.cut))
  have hb : BddBelow S := ⟨a,fun t ht => le_of_not_gt fun h' => (ha t h'.le).not_ge ht⟩
  let T := sInf S
  have hT : ‖x T‖ ≤ E.cut := hs.csInf_mem hnS hb
  have he (t : ℝ) (ht : t < T) : E.cut < ‖x t‖ :=
    lt_of_not_ge fun hl => ht.not_ge (csInf_le hb (show t ∈ S from hl))
  have hlim : Tendsto (fun t => ‖x t‖) (𝓝[<] T) (𝓝 ‖x T‖) :=
    h.variational.1.continuous.norm.continuousWithinAt
  have hr : ‖x T‖ = E.cut := le_antisymm hT (ge_of_tendsto hlim
    (mem_of_superset self_mem_nhdsWithin (fun t ht => (he t ht).le)))
  rw [hr] at hlim
  have hopt := ((E.opt_deriv (r := E.cut) le_rfl).continuousAt.tendsto.comp hlim)
  apply E.edge.not_ge
  apply ge_of_tendsto hopt
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hv := bouguerSq_le n (x t) (deriv x t) (h.variational.2.1 t)
  rw [bouguerSq_plane,← L,(past_invariants E hn h he).2.2 t ht,neg_sq,mul_comm (n _)] at hv
  exact le_of_sq_le_sq hv (mul_nonneg (norm_nonneg _) (E.n_pos (he t ht).le).le)

theorem incoming_iff (hn : Tendsto n atTop (𝓝 1)) :
    Incoming n b x ↔ Crossing n b E.cut x := by
  refine ⟨fun h => ?_,fun h => ⟨h.1,h.2.2.1,h.2.2.2.1⟩⟩
  have ho := outside E hn h
  have hv := past_invariants E hn h (T := 0) (fun t _ => ho t)
  exact ⟨h.variational,ho,h.left,h.height,hv.1,hv.2.1⟩

include E in
theorem unique_from_positions (hn : Tendsto n atTop (𝓝 1)) :
    ∃! X : ℝ → Plane, Incoming n b X ∧ AtTurn X := by
  simp_rw [incoming_iff E hn]
  exact unique_crossing E hn

end SeedCore.V5.B5Stationary
