import SeedCore.V5.Green.B8GreenDensity
import SeedCore.V5.Green.B8GreenUnique

/-! # B8.1. Klasyczny laplasjan na iloczynie okręgów

Definiujemy pochodne przez podniesienie do ℝ³. Sprawdzamy niezależność
od reprezentantów, ciągłość laplasjanu i tożsamość Greena.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq)
open UnitAddTorus MeasureTheory Topology

local instance measure_B8GreenTorusPDE : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8GreenTorusPDE : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem project_open : IsOpenQuotientMap project :=
  IsOpenQuotientMap.piMap (f := fun _ : Fin 3 => fun x : ℝ => (x : UnitAddCircle))
    (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

theorem project_add (x y : Coord) : project (x + y) = project x + project y :=
  funext fun _ => AddCircle.coe_add 1 _ _

theorem project_period (y : Coord) (a : Fin 3) :
    project (Function.update y a (y a + 1)) = project y := by
  funext b
  by_cases hb : b = a
  · subst b
    rw [project, Function.update_self, AddCircle.coe_add_period]
    rfl
  · simp [project, hb]

def representative (t : ThreeTorus) : Coord := (measurableEquivPiIoc (0 : Coord) t).val

theorem project_representative (t : ThreeTorus) : project (representative t) = t :=
  (measurableEquivPiIoc (0 : Coord)).symm_apply_apply t

def torusLift (φ : ThreeTorus → ℝ) (y : Coord) := φ (project y)

theorem torusLift_period (φ : ThreeTorus → ℝ) : UnitPeriodic (torusLift φ) := by
  intro y a
  rw [torusLift, project_period, torusLift]

theorem dAxis_translate (u : Coord → ℝ) (a : Fin 3) (z : Coord) :
    dAxis a (fun x => u (x + z)) = fun x => dAxis a u (x + z) := by
  funext x
  have he (s : ℝ) :
      Function.update x a s + z = Function.update (x + z) a (s + z a) := by
    funext b
    by_cases h : b = a <;> simp [h]
  simp only [dAxis, he, Pi.add_apply]
  exact deriv_comp_add_const (fun t => u (Function.update (x + z) a t)) _ _

theorem minusDelta_translate (u : Coord → ℝ) (z : Coord) :
    minusDelta (fun x => u (x + z)) = fun x => minusDelta u (x + z) := by
  funext x
  simp only [minusDelta, dAxis_translate]

theorem minusDelta_continuous {u : Coord → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (minusDelta u) := by
  have h (a : Fin 3) : Continuous (fun x => dAxis a (dAxis a u) x) := by
    have hd := dAxis_smooth hu a
    simp_rw [dAxis_fderiv (hd.differentiable one_ne_zero)]
    exact (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (continuous_finsetSum Finset.univ fun a _ => h a).neg

theorem minusDelta_project (φ : ThreeTorus → ℝ) (y : Coord) :
    minusDelta (torusLift φ) (representative (project y)) = minusDelta (torusLift φ) y := by
  let z := representative (project y) - y
  have he : y + z = representative (project y) := by unfold z; abel
  have hz : project z = 0 := by
    apply add_left_cancel (a := project y)
    rw [← project_add, he, project_representative, add_zero]
  have hu : (fun x => torusLift φ (x + z)) = torusLift φ := by
    funext x
    rw [torusLift, project_add, hz, add_zero, torusLift]
  have h := congrFun (minusDelta_translate (torusLift φ) z) y
  rw [hu, he] at h
  exact h.symm

/-- Ujemny laplasjan na torusie, z faktycznych drugich pochodnych. -/
def torusMinusDelta (φ : C(ThreeTorus, ℝ)) (hφ : ContDiff ℝ 2 (torusLift φ)) :
    C(ThreeTorus, ℝ) where
  toFun t := minusDelta (torusLift φ) (representative t)
  continuous_toFun := by
    rw [← project_open.continuous_comp_iff]
    simp only [Function.comp_def, minusDelta_project]
    exact minusDelta_continuous hφ

theorem torusMinusDelta_lift (φ : C(ThreeTorus, ℝ)) (hφ : ContDiff ℝ 2 (torusLift φ)) :
    torusLift (torusMinusDelta φ hφ) = minusDelta (torusLift φ) :=
  funext (minusDelta_project φ)

/-- Całkowanie przez części bez brzegu. -/
theorem periodic_green_identity {u v : Coord → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (pu : UnitPeriodic u) (pv : UnitPeriodic v) :
    mean (fun y => u y * minusDelta v y) = mean (fun y => minusDelta u y * v y) := by
  let F (a : Fin 3) (x : Coord) := dAxis a u x * v x - u x * dAxis a v x
  have hc (a) : ContDiff ℝ 1 (F a) :=
    ((dAxis_smooth hu a).mul (hv.of_le (by norm_num))).sub
      ((hu.of_le (by norm_num)).mul (dAxis_smooth hv a))
  have hp (a x) : F a (Function.update x a (x a + 1)) = F a x := by
    simp only [F, pu x a, pv x a, dAxis_period pu, dAxis_period pv]
  have hd (a : Fin 3) (y : Coord) : dAxis a (F a) y =
      dAxis a (dAxis a u) y * v y - u y * dAxis a (dAxis a v) y := by
    have hu' := dAxis_deriv (hu.differentiable (by norm_num)) a y
    have hv' := dAxis_deriv (hv.differentiable (by norm_num)) a y
    have hu'' := dAxis_deriv ((dAxis_smooth hu a).differentiable one_ne_zero) a y
    have hv'' := dAxis_deriv ((dAxis_smooth hv a).differentiable one_ne_zero) a y
    refine ((hu''.mul hv').sub (hu'.mul hv'')).deriv.trans ?_
    rw [Function.update_eq_self]
    ring
  have he (y : Coord) : (∑ a, dAxis a (F a) y) = u y * minusDelta v y - minusDelta u y * v y := by
    simp only [hd, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, minusDelta]
    ring
  have h := periodic_flux_zero F hc hp 0
  simp only [zero_add, he] at h
  have h₁ : IntegrableOn (fun y => u y * minusDelta v y) (Set.Icc (0 : Coord) 1) :=
    (hu.continuous.mul (minusDelta_continuous hv)).integrableOn_Icc
  have h₂ : IntegrableOn (fun y => minusDelta u y * v y) (Set.Icc (0 : Coord) 1) :=
    ((minusDelta_continuous hu).mul hv.continuous).integrableOn_Icc
  rw [← sub_eq_zero, mean, mean, ← integral_sub h₁ h₂]
  exact h

theorem tone_period (k : Wave) (c : ℂ) : UnitPeriodic (tone k c) := by
  intro y a
  simp only [tone, phase_period]

theorem tone_pde (k : Wave) (c : ℂ) (x : Coord) :
    minusDelta (tone (-k) c) x = eigen k * tone (-k) c x := by
  have he : eigen (-k) = eigen k := by simp [eigen, momentum, radiusSq]
  have ht : packet (fun _ : Unit => -k) (fun _ => c) (fun _ => 1) = tone (-k) c := by
    funext y
    simp [packet]
  have h := packet_lap (fun _ : Unit => -k) (fun _ => c) (fun _ => 1) x
  rw [ht] at h
  simpa only [packet, Fintype.sum_unique, mul_one, he] using h

theorem torus_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ThreeTorus → E) :
    (∫ t, g t ∂torusMeasure) = ∫ y in Set.Icc (0 : Coord) 1, g (project y) := by
  rw [integral_preimage g (0 : Coord)]
  have he : {x : Coord | ∀ i, x i ∈ Set.Ioc ((0 : Coord) i) ((0 : Coord) i + 1)} =ᵐ[volume]
      Set.Icc (0 : Coord) 1 := by
    rw [volume_pi]
    simpa [Set.pi] using (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := (0 : Coord)) (g := (1 : Coord)))
  rw [setIntegral_congr_set he]
  rfl

def asComplex (φ : C(ThreeTorus, ℝ)) : C(ThreeTorus, ℂ) :=
  ⟨fun t => (φ t : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩

/-- Przejście od współczynnika Mathlib do całki z rzeczywistej fali SEED. -/
theorem torusCoeff_real (φ : C(ThreeTorus, ℝ)) (k : Wave) (c : ℂ) :
    (c * mFourierCoeff (asComplex φ) k).re =
      mean (fun y => tone (-k) c y * torusLift φ y) := by
  have hi : Continuous (torusLift φ) := φ.continuous.comp project_open.continuous
  have hg : IntegrableOn (fun y => c * phase (-k) y * (torusLift φ y : ℂ))
      (Set.Icc (0 : Coord) 1) :=
    ((continuous_const.mul (phase_analytic _).continuous).mul
      (Complex.continuous_ofReal.comp hi)).integrableOn_Icc
  rw [mFourierCoeff, torus_integral, ← integral_const_mul]
  simp only [mFourier_project, smul_eq_mul, ← mul_assoc, asComplex, ContinuousMap.coe_mk]
  change RCLike.re (∫ y in Set.Icc (0 : Coord) 1, c * phase (-k) y * (torusLift φ y : ℂ)) = _
  rw [← integral_re hg]
  change (∫ y in Set.Icc (0 : Coord) 1, (c * phase (-k) y * (torusLift φ y : ℂ)).re) = _
  simp only [mean, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, tone]

/-- Mnożnik uzyskujemy z dwóch pochodnych i tożsamości Greena. -/
theorem torusMinusDelta_coeff (φ : C(ThreeTorus, ℝ)) (hφ : ContDiff ℝ 2 (torusLift φ))
    (k : Wave) :
    mFourierCoeff (asComplex (torusMinusDelta φ hφ)) k =
      (eigen k : ℂ) * mFourierCoeff (asComplex φ) k := by
  have he (c : ℂ) : (c * mFourierCoeff (asComplex (torusMinusDelta φ hφ)) k).re =
      eigen k * (c * mFourierCoeff (asComplex φ) k).re := by
    rw [torusCoeff_real, torusCoeff_real, torusMinusDelta_lift,
      periodic_green_identity ((tone_analytic _ _).of_le le_top) hφ
        (tone_period _ _) (torusLift_period φ)]
    simp only [tone_pde, mul_assoc, mean, integral_const_mul]
  apply Complex.ext
  · simpa only [one_mul, Complex.re_ofReal_mul] using he 1
  · simpa using he (-Complex.I)

end SeedCore.V5.B8Green

end
