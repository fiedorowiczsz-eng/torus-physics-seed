import SeedCore.V5.Green.B8GreenPeriodic
import SeedCore.V5.Green.B8GreenTorusPDE
import SeedCore.V5.Green.B8GreenSharp

/-! # B8.1. Równanie −ΔG = δ₀ − 1 i zgodność splotu

Testem jest każda funkcja rzeczywista klasy C² na torusie. Zbieżność jej
szeregu Fouriera w zerze wyprowadzamy z równania na współczynniki
laplasjanu oraz z tożsamości Parsevala.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open UnitAddTorus MeasureTheory Filter Topology
open scoped ComplexConjugate

local instance measure_B8GreenWeak : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8GreenWeak : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem mFourier_origin (k : Wave) : mFourier k 0 = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
    Finset.prod_const_one]

theorem asComplex_zeroCoeff (φ : C(ThreeTorus, ℝ)) :
    mFourierCoeff (asComplex φ) 0 = Complex.ofReal (∫ t, φ t ∂torusMeasure) := by
  simp only [mFourierCoeff, neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul,
    asComplex, ContinuousMap.coe_mk, integral_complex_ofReal]

theorem periodicGreen_pair (ψ : C(ThreeTorus, ℝ)) :
    HasSum (fun k : Wave => (freeCoeff k : ℂ) * mFourierCoeff (asComplex ψ) k)
      (Complex.ofReal (∫ t, (periodicGreen t).re * ψ t ∂torusMeasure)) := by
  let F : KernelSpace := (asComplex ψ).toLp 2 torusMeasure ℂ
  have he : (∫ t, conj (periodicGreen t) * F t ∂torusMeasure) =
      (Complex.ofReal (∫ t, (periodicGreen t).re * ψ t ∂torusMeasure)) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    have hc : F =ᵐ[torusMeasure] asComplex ψ := ContinuousMap.coeFn_toLp _ _
    filter_upwards [periodicGreen_real, hc] with t ht hu
    have hh := Complex.conj_eq_iff_im.mpr ht
    rw [hu, hh, Complex.ofReal_mul, Complex.conj_eq_iff_re.mp hh]
    rfl
  rw [← he]
  simpa only [F, periodicGreen_coeff, Complex.conj_ofReal, mFourierCoeff_toLp]
    using hasSum_prod_mFourierCoeff periodicGreen F

/-- Dla każdego testu C² szereg Fouriera jest sumowalny. Część bez
składowej stałej jest całką z iloczynu G i ujemnego laplasjanu testu. -/
theorem c2_fourier_sum (φ : C(ThreeTorus, ℝ)) (hφ : ContDiff ℝ 2 (torusLift φ)) :
    HasSum (mFourierCoeff (asComplex φ))
      (Complex.ofReal (∫ t, (periodicGreen t).re * torusMinusDelta φ hφ t ∂torusMeasure) +
        mFourierCoeff (asComplex φ) 0) := by
  have h := (periodicGreen_pair (torusMinusDelta φ hφ)).add
    (hasSum_ite_eq (0 : Wave) (mFourierCoeff (asComplex φ) 0))
  refine h.congr_fun fun k => ?_
  rw [torusMinusDelta_coeff]
  by_cases hk : k = 0
  · simp [hk, freeCoeff_zero]
  · have hn := Complex.ofReal_ne_zero.mpr (eigen_pos hk).ne'
    rw [ite_eq_right hk, add_zero, freeCoeff, Complex.ofReal_inv, inv_mul_cancel_left₀ hn]

/-- Słabe równanie dla wszystkich rzeczywistych testów klasy C². -/
theorem periodicGreen_weak (φ : C(ThreeTorus, ℝ)) (hφ : ContDiff ℝ 2 (torusLift φ)) :
    (∫ t, (periodicGreen t).re * torusMinusDelta φ hφ t ∂torusMeasure) =
      φ 0 - ∫ t, φ t ∂torusMeasure := by
  have hs := c2_fourier_sum φ hφ
  have hv := hasSum_mFourier_series_apply_of_summable hs.summable 0
  simp only [mFourier_origin, smul_eq_mul, mul_one] at hv
  have he := hs.unique hv
  rw [asComplex_zeroCoeff, ← Complex.ofReal_add] at he
  exact eq_sub_iff_add_eq.mpr (Complex.ofReal_injective he)

def torusTone (k : Wave) (c : ℂ) : C(ThreeTorus, ℝ) :=
  ⟨fun t => (c * mFourier (-k) t).re,
    Complex.continuous_re.comp (continuous_const.mul (mFourier _).continuous)⟩

theorem torusTone_lift (k : Wave) (c : ℂ) : torusLift (torusTone k c) = tone (-k) c := by
  funext y
  simp only [torusLift, torusTone, ContinuousMap.coe_mk, mFourier_project, tone]

theorem torusTone_smooth (k : Wave) (c : ℂ) : ContDiff ℝ 2 (torusLift (torusTone k c)) := by
  rw [torusTone_lift]
  exact (tone_analytic _ _).of_le le_top

theorem torusTone_pde (k : Wave) (c : ℂ) (t : ThreeTorus) :
    torusMinusDelta (torusTone k c) (torusTone_smooth k c) t = eigen k * torusTone k c t := by
  obtain ⟨y, rfl⟩ := project_open.surjective t
  change torusLift (torusMinusDelta _ _) y = eigen k * torusLift (torusTone k c) y
  rw [torusMinusDelta_lift, torusTone_lift, tone_pde]

theorem kernel_moment (G : KernelSpace) (hG : ∀ᵐ t ∂torusMeasure, (G t).im = 0)
    (k : Wave) (c : ℂ) :
    (c * mFourierCoeff G k).re = ∫ t, (G t).re * torusTone k c t ∂torusMeasure := by
  have hi : Integrable G torusMeasure := (Lp.memLp G).integrable (by norm_num)
  have hc : Integrable (fun t => c * (mFourier (-k) t * G t)) torusMeasure :=
    (hi.bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall (mFourier (-k)).norm_coe_le_norm)).const_mul _
  rw [mFourierCoeff, ← integral_const_mul]
  change RCLike.re (∫ t, c * (mFourier (-k) t * G t) ∂torusMeasure) = _
  rw [← integral_re hc]
  apply integral_congr_ae
  filter_upwards [hG] with t ht
  change (c * (mFourier (-k) t * G t)).re = (G t).re * (c * mFourier (-k) t).re
  rw [← mul_assoc, Complex.mul_re, ht, mul_zero, sub_zero, mul_comm]

def IsPeriodicGreen (G : KernelSpace) : Prop :=
  (∀ᵐ t ∂torusMeasure, (G t).im = 0) ∧ (∫ t, G t ∂torusMeasure) = 0 ∧
  ∀ (φ : C(ThreeTorus, ℝ)) (hφ : ContDiff ℝ 2 (torusLift φ)),
    (∫ t, (G t).re * torusMinusDelta φ hφ t ∂torusMeasure) = φ 0 - ∫ t, φ t ∂torusMeasure

theorem periodicGreen_spec : IsPeriodicGreen periodicGreen :=
  ⟨periodicGreen_real, periodicGreen_mean, periodicGreen_weak⟩

theorem weak_periodic_unique (G : KernelSpace) (hG : IsPeriodicGreen G) : G = periodicGreen := by
  apply periodicGreen_unique
  intro k
  by_cases hk : k = 0
  · simp only [hk, mFourierCoeff, neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul,
      hG.2.1, freeCoeff_zero, Complex.ofReal_zero]
  have he (c : ℂ) : (c * mFourierCoeff G k).re = (c * (freeCoeff k : ℂ)).re := by
    have h := hG.2.2 (torusTone k c) (torusTone_smooth k c)
    have hz : (∫ t, torusTone k c t ∂torusMeasure) = 0 := by
      rw [torus_integral]
      change mean (torusLift (torusTone k c)) = 0
      rw [torusTone_lift, tone_mean, ite_eq_right (neg_ne_zero.mpr hk)]
    have hc : torusTone k c 0 = c.re := by
      simp only [torusTone, ContinuousMap.coe_mk, mFourier_origin, mul_one]
    rw [hz, hc, sub_zero] at h
    have hw (t : ThreeTorus) : (G t).re * torusMinusDelta (torusTone k c)
        (torusTone_smooth k c) t = eigen k * ((G t).re * torusTone k c t) := by
      rw [torusTone_pde, mul_left_comm]
    simp_rw [hw, integral_const_mul] at h
    rw [← kernel_moment G hG.1] at h
    rw [Complex.mul_re c (freeCoeff k : ℂ), Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, freeCoeff, ← div_eq_mul_inv, eq_div_iff (eigen_pos hk).ne', mul_comm]
    exact h
  apply Complex.ext
  · simpa only [one_mul] using he 1
  · simpa using he (-Complex.I)

/-- Istnienie i jednoznaczność rzeczywistej funkcji Greena w L², z tłem
jednostkowym i warunkiem zerowej średniej. -/
theorem periodicGreen_exists_unique : ∃! G : KernelSpace, IsPeriodicGreen G :=
  ⟨periodicGreen, periodicGreen_spec, weak_periodic_unique⟩

variable {ι : Type} [Fintype ι]

def torusSource (k : ι → Wave) (c : ι → ℂ) (t : ThreeTorus) : ℝ :=
  ∑ i, (c i * mFourier (k i) t).re

theorem torusSource_project (k : ι → Wave) (c : ι → ℂ) (y : Coord) :
    torusSource k c (project y) = source k c y := by
  simp only [torusSource, source, packet, one_mul, tone, mFourier_project]

theorem torusSource_shift (k : ι → Wave) (c : ι → ℂ) (y : Coord) (t : ThreeTorus) :
    torusSource k c (project y - t) =
      ∑ i, torusTone (k i) (translateAmp k c y i) t := by
  obtain ⟨z, rfl⟩ := project_open.surjective t
  have he : project (y - z) = project y - project z := funext fun _ => AddCircle.coe_sub 1 _ _
  have hn (l : Wave) : phase l (-z) = phase (-l) z := by
    simp [phase, momentum]
  rw [← he, torusSource_project, sub_eq_add_neg]
  simp only [source, packet, one_mul, tone, phase_add, hn, torusTone, ContinuousMap.coe_mk,
    mFourier_project, translateAmp, mul_assoc]

/-- To samo pole potencjału co w dowodzie klasycznego równania Poissona.
Mod stały znika w splocie również przy niezerowej średniej źródła. -/
theorem periodicGreen_convolution (k : ι → Wave) (c : ι → ℂ) (y : Coord) :
    (∫ t, (periodicGreen t).re * torusSource k c (project y - t) ∂torusMeasure) =
      inverse k c y := by
  have hi : Integrable (fun t => (periodicGreen t).re) torusMeasure :=
    ((Lp.memLp periodicGreen).integrable (by norm_num)).re
  let f (i : ι) := torusTone (k i) (translateAmp k c y i)
  have hc (i) : Integrable (fun t => (periodicGreen t).re * f i t) torusMeasure :=
    hi.mul_bdd (f i).continuous.aestronglyMeasurable
      (Eventually.of_forall (f i).norm_coe_le_norm)
  simp_rw [torusSource_shift, Finset.mul_sum]
  rw [integral_finsetSum (f := fun i t => (periodicGreen t).re * f i t)
    Finset.univ (fun i _ => hc i), inverse, packet]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [← kernel_moment periodicGreen periodicGreen_real, periodicGreen_coeff, mul_comm,
    Complex.re_ofReal_mul]
  rfl

/-- Łączne oszacowanie dla splotu kratowego z miarą h³ i splotu
z jedynym rozwiązaniem dystrybucyjnym na torusie. -/
theorem convolution_rates {N : ℕ} (k : ι → Wave) (c : ι → ℂ)
    (hs : 2 * bandwidth k ≤ N + 1) (hf : mean (source k c) = 0) (x : Grid N) :
    let err := spacing N ^ 3 * (∑ z, sample N k c z * densityKernel (spacing N) (x - z)) -
      ∫ t, (periodicGreen t).re * torusSource k c (project (node N x) - t) ∂torusMeasure
    |err| ≤ rate c * spacing N ^ 2 ∧
    |err - spacing N ^ 2 * correction k c (node N x)| ≤ remainderRate k c * spacing N ^ 4 := by
  dsimp only
  rw [← scaledGreen_density (spacing_pos N) _ (sample_neutral k c
    (resolved_of_bandwidth _ _ hs) hf), periodicGreen_convolution]
  exact lapGreen_rates k c hs hf x

/-- Pierwsza część B8.1. Różne wykładniki dla zbieżności jąder
i dla ich działania na dowolnym niezerowym ustalonym wielomianie. -/
theorem periodic_green_rates (k : ι → Wave) (c : ι → ℂ)
    (hf : mean (source k c) = 0) (hn : source k c ≠ 0) :
    IsPeriodicGreen periodicGreen ∧
    (∀ G, IsPeriodicGreen G → G = periodicGreen) ∧
    Tendsto densityLp atTop (𝓝 periodicGreen) ∧
    (∀ N, Real.sqrt (spacing N) / (48 * Real.pi ^ 2) ≤ ‖densityLp N - periodicGreen‖ ∧
      ‖densityLp N - periodicGreen‖ ≤ Real.sqrt (spacing N)) ∧
    0 < peak (correction k c) ∧
    Tendsto (fun N => peakError N k c / spacing N ^ 2) atTop (𝓝 (peak (correction k c))) :=
  ⟨periodicGreen_spec, weak_periodic_unique, density_L2_limit, density_L2_sharp,
    lapGreen_order_exact k c hf hn⟩

end SeedCore.V5.B8Green

end
