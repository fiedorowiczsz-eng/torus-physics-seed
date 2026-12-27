import SeedCore.V5.Green.B8DeltaMomentSolve

/-!
A smooth sine-wave frequency with exactly one full cycle per grid
spacing is invisible to the finite moment map. The continuum inverse
retains a nonzero response with a precisely determined norm ratio.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian

namespace SeedCore.V5.B8Delta

variable {L h : ℝ} {f : R3 → ℝ}

def meshFrequency (h : ℝ) := 2 * π / h

def phaseCoordinate (h : ℝ) : R3 →L[ℝ] ℝ :=
  meshFrequency h • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0

def aliasMode (h : ℝ) (x : R3) := Real.cos (phaseCoordinate h x)

theorem aliasMode_periodic (hh : 0 < h) : cubePeriodic h (aliasMode h) := by
  intro a x
  have he : meshFrequency h * h = 2 * π := div_mul_cancel₀ _ hh.ne'
  change Real.cos (meshFrequency h * (x + h • axes a) 0) = Real.cos (meshFrequency h * x 0)
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add]
  fin_cases a <;> simp [axes, he, Real.cos_add_two_pi]

theorem aliasMode_big_period (hL : 0 < L) (k : ℕ) :
    cubePeriodic L (aliasMode (periodMesh L k)) := by
  intro a
  have he := (aliasMode_periodic (periodMesh_pos hL k) a).nsmul (k + 1)
  rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one, periodMesh_width] at he

theorem aliasMode_smooth (h : ℝ) : ContDiff ℝ 4 (aliasMode h) := by
  unfold aliasMode
  fun_prop

theorem aliasMode_laplacian (h : ℝ) :
    -(Δ (aliasMode h)) = meshFrequency h ^ 2 • aliasMode h := by
  have he (v : R3) : along v (aliasMode h) =
      fun x ↦ -Real.sin (phaseCoordinate h x) * phaseCoordinate h v := by
    funext x
    unfold along aliasMode
    rw [((phaseCoordinate h).hasFDerivAt.cos).fderiv]
    rfl
  have hs (v x : R3) : along v (along v (aliasMode h)) x =
      -(aliasMode h x) * (phaseCoordinate h v) ^ 2 := by
    rw [he, along]
    change fderiv ℝ (fun y ↦ (-(fun x ↦ Real.sin (phaseCoordinate h x))) y *
      phaseCoordinate h v) x v = _
    rw [(((phaseCoordinate h).hasFDerivAt.sin.neg).mul_const (phaseCoordinate h v)).fderiv]
    change phaseCoordinate h v * -(Real.cos (phaseCoordinate h x) * phaseCoordinate h v) = _
    rw [aliasMode]
    ring
  have hd : ContDiff ℝ 2 (aliasMode h) := (aliasMode_smooth h).of_le (by norm_num)
  funext x
  rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, laplacian_eq_sum_along axes hd.contDiffAt,
    Fin.sum_univ_three, hs, hs, hs]
  simp [phaseCoordinate, axes]
  ring

theorem aliasMode_mean (hL : 0 < L) (k : ℕ) : periodMean L (aliasMode (periodMesh L k)) = 0 := by
  have hh := periodMesh_pos hL k
  have he := periodMean_neg_laplacian hL (aliasMode_big_period hL k) (aliasMode_smooth _)
  rw [aliasMode_laplacian, periodMean] at he
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_div_assoc] at he
  exact (mul_eq_zero.mp he).resolve_left (by unfold meshFrequency; positivity)

theorem periodClass_eq_zero (hL : 0 < L) (hp : cubePeriodic L f) (hf : Continuous f)
    (hz : periodClass L hf = 0) : f = 0 := by
  have ha := periodClass_ae L hf
  rw [hz] at ha
  exact cubePeriodic_eq_of_ae hL hp (fun _ _ ↦ rfl) hf continuous_const
    (ha.symm.trans (Lp.coeFn_zero ℝ 2 _))

def aliasClass (L : ℝ) (k : ℕ) := periodClass L (aliasMode_smooth (periodMesh L k)).continuous

theorem aliasClass_ne_zero (hL : 0 < L) (k : ℕ) : aliasClass L k ≠ 0 := by
  intro hz
  have he := periodClass_eq_zero hL (aliasMode_big_period hL k) (aliasMode_smooth _).continuous hz
  have hv := congrFun he 0
  simp [aliasMode] at hv

theorem aliasClass_inverse (hL : 0 < L) (k : ℕ) :
    meshFrequency (periodMesh L k) ^ 2 • volumeInverse hL (aliasClass L k) = aliasClass L k := by
  let h := periodMesh L k
  have hp := aliasMode_big_period hL k
  have hd := aliasMode_smooth h
  have ht := torusPotential_neg_laplacian hL hp (hd.of_le (by norm_num))
  rw [aliasMode_laplacian, periodNormalized, aliasMode_mean hL, ← Pi.zero_def, sub_zero] at ht
  have hq : cubePeriodic L (meshFrequency h ^ 2 • aliasMode h) :=
    fun a x ↦ congrArg (meshFrequency h ^ 2 • ·) (hp a x)
  have hc : ContDiff ℝ 4 (meshFrequency h ^ 2 • aliasMode h) := contDiff_const.smul hd
  rw [← map_smul, aliasClass, ← periodClass_smul, volumeInverse_class hL hq hc]
  apply Lp.ext
  refine (periodClass_ae _ _).trans (Filter.EventuallyEq.trans ?_ (periodClass_ae _ _).symm)
  exact Filter.Eventually.of_forall (congrFun ht)

end SeedCore.V5.B8Delta
