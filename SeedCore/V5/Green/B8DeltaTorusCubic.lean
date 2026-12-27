import SeedCore.V5.Green.B8DeltaTorusVolume

/-!
Cubic symmetry in physical coordinates. The coordinate permutations and
reflections are proved on the finite SEED lattice and passed to the limit.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {x : R3} {k : ℕ}

def reindexCube (k : ℕ) (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Cube k) where
  toFun i a := i (σ a)
  invFun i a := i (σ.symm a)
  left_inv i := by ext a; simp
  right_inv i := by ext a; simp

theorem reindexCube_after (σ : Equiv.Perm (Fin 3)) (a : Fin 3) (i : Cube k) :
    reindexCube k σ (after (n := side k) (σ a) i) =
      after (n := side k) a (reindexCube k σ i) := by
  funext b
  change Function.update i (σ a) (i (σ a) + 1) (σ b) =
    Function.update (fun c ↦ i (σ c)) a (i (σ a) + 1) b
  by_cases h : b = a
  · simp [h]
  · rw [Function.update_of_ne (σ.injective.ne h), Function.update_of_ne h]

theorem reindexCube_before (σ : Equiv.Perm (Fin 3)) (a : Fin 3) (i : Cube k) :
    reindexCube k σ (before (n := side k) (σ a) i) =
      before (n := side k) a (reindexCube k σ i) := by
  funext b
  change Function.update i (σ a) (i (σ a) - 1) (σ b) =
    Function.update (fun c ↦ i (σ c)) a (i (σ a) - 1) b
  by_cases h : b = a
  · simp [h]
  · rw [Function.update_of_ne (σ.injective.ne h), Function.update_of_ne h]

theorem reindexCube_lap (σ : Equiv.Perm (Fin 3)) (u : Cube k → ℝ) (i : Cube k) :
    lap (n := side k) (u ∘ reindexCube k σ) i = lap (n := side k) u (reindexCube k σ i) := by
  rw [lap_centered, lap_centered, ← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [Function.comp_apply, reindexCube_after, reindexCube_before]

theorem pointGreen_reindex (σ : Equiv.Perm (Fin 3)) (k : ℕ) :
    pointGreen k ∘ reindexCube k σ = pointGreen k := by
  apply lapGreen_unique (n := side k)
  · exact (Equiv.sum_comp (reindexCube k σ) (pointGreen k)).trans
      (chargeGreen_zero_mean (m := k) (center k))
  · funext i
    rw [reindexCube_lap, pointGreen, lap_chargeGreen]
    have hi : reindexCube k σ i = center k ↔ i = center k := by
      exact (show reindexCube k σ i = reindexCube k σ (center k) ↔ i = center k from
        (reindexCube k σ).injective.eq_iff)
    simp only [neutralPoint, siteCharge_eq, hi]

def reindexPoint (σ : Equiv.Perm (Fin 3)) (x : R3) : R3 := WithLp.toLp 2 fun a ↦ x (σ a)

def flipPoint (a : Fin 3) (x : R3) : R3 := WithLp.toLp 2 fun b ↦ if b = a then -x b else x b

theorem continuous_reindexPoint (σ : Equiv.Perm (Fin 3)) : Continuous (reindexPoint σ) := by
  unfold reindexPoint
  exact (PiLp.continuous_toLp _ _).comp (continuous_pi fun a ↦ PiLp.continuous_apply _ _ (σ a))

theorem continuous_flipPoint (a : Fin 3) : Continuous (flipPoint a) := by
  unfold flipPoint
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun b ↦ ?_)
  by_cases h : b = a <;> simp only [h, ite_true, ite_false] <;> fun_prop

theorem norm_reindexPoint (σ : Equiv.Perm (Fin 3)) (x : R3) : ‖reindexPoint σ x‖ = ‖x‖ := by
  have he : ‖reindexPoint σ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp σ (fun a ↦ x a ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem norm_flipPoint (a : Fin 3) (x : R3) : ‖flipPoint a x‖ = ‖x‖ := by
  have he : ‖flipPoint a x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change (if b = a then -x b else x b) ^ 2 = x b ^ 2
    split <;> simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem grid_flipPoint (hL : 0 < L) (i : Cube k) (hi : grid (periodMesh L k) i ∈ periodInterior L)
    (a : Fin 3) :
    grid (periodMesh L k) (mirror (m := k) (center k) a i) =
      flipPoint a (grid (periodMesh L k) i) := by
  ext b
  change grid _ _ b = if b = a then -grid (periodMesh L k) i b else grid (periodMesh L k) i b
  by_cases h : b = a
  · subst b
    rw [ite_eq_left rfl]
    have ht := congrArg (fun y : R3 ↦ y a) (grid_reflect_origin hL i hi)
    have he : mirror (m := k) (center k) a i a = displacement i (center k) a := by
      simp only [mirror, Function.update_self, displacement, Pi.add_apply, Pi.sub_apply]
      abel
    simp only [grid_apply, PiLp.neg_apply] at ht
    rw [grid_apply, he]
    exact ht
  · simp only [ite_eq_right h, grid_apply, mirror, Function.update_of_ne h]

theorem torusGreen_reindex (hL : 0 < L) (hx : x ∈ periodInterior L) (hne : x ≠ 0)
    (σ : Equiv.Perm (Fin 3)) : torusGreen L (reindexPoint σ x) = torusGreen L x := by
  obtain ⟨i, hi⟩ := exists_torus_approximating_nodes hL (mem_periodCell_of_abs_lt hx)
  have ht := ((continuous_reindexPoint σ).tendsto x).comp hi
  have hu : reindexPoint σ x ∈ periodInterior L := fun a ↦ hx (σ a)
  have hn := norm_ne_zero_iff.mp ((norm_reindexPoint σ x).trans_ne (norm_ne_zero_iff.mpr hne))
  have hd := scaledGreen_torus_tendsto hL hu hn tendsto_id
    (fun k ↦ reindexCube k σ (i k)) ht
  refine tendsto_nhds_unique hd ((scaledGreen_torus_tendsto hL hx hne tendsto_id i hi).congr
    fun k ↦ ?_)
  exact congrArg (fun z ↦ z / periodMesh L k) (congrFun (pointGreen_reindex σ k) (i k)).symm

theorem torusGreen_flip (hL : 0 < L) (hx : x ∈ periodInterior L) (hne : x ≠ 0)
    (a : Fin 3) : torusGreen L (flipPoint a x) = torusGreen L x := by
  obtain ⟨i, hi⟩ := exists_torus_approximating_nodes hL (mem_periodCell_of_abs_lt hx)
  let d := fun k ↦ mirror (m := k) (center k) a (i k)
  have ht : Tendsto (fun k ↦ grid (periodMesh L k) (d k)) atTop (𝓝 (flipPoint a x)) := by
    refine (((continuous_flipPoint a).tendsto x).comp hi).congr' ?_
    filter_upwards [hi.eventually ((isOpen_periodInterior L).eventually_mem hx)] with k hk
    exact (grid_flipPoint hL _ hk a).symm
  have hu : flipPoint a x ∈ periodInterior L := by
    intro b
    change |if b = a then -x b else x b| < L / 2
    split <;> simpa only [abs_neg] using hx b
  have hn := norm_ne_zero_iff.mp ((norm_flipPoint a x).trans_ne (norm_ne_zero_iff.mpr hne))
  have hd := scaledGreen_torus_tendsto hL hu hn tendsto_id d ht
  refine tendsto_nhds_unique hd ((scaledGreen_torus_tendsto hL hx hne tendsto_id i hi).congr
    fun k ↦ ?_)
  exact congrArg (fun z ↦ z / periodMesh L k) (congrFun
    (chargeGreen_mirror (m := k) (center k) a) (i k)).symm

end SeedCore.V5.B8Delta
