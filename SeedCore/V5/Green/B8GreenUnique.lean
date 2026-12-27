import SeedCore.V5.Green.B8GreenMean
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # B8.1. Jednoznaczność na całej klasie okresowej C²

Obliczamy całkę z dywergencji po dowolnym przesunięciu komórki
jednostkowej. Na przeciwległych ścianach wkłady są jednakowe.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open MeasureTheory

def UnitPeriodic (u : Coord → ℝ) : Prop :=
  ∀ y a, u (Function.update y a (y a + 1)) = u y

private theorem axis_deriv_aux {u : Coord → ℝ} (hu : Differentiable ℝ u)
    (a : Fin 3) (y : Coord) :
    HasDerivAt (fun s => u (Function.update y a s))
      (fderiv ℝ u y (Pi.single a 1)) (y a) := by
  have he := (hu (Function.update y a (y a))).hasFDerivAt.comp_hasDerivAt (y a)
    (hasDerivAt_update y a (y a))
  simpa only [Function.update_eq_self, Function.comp_def] using he

theorem dAxis_fderiv {u : Coord → ℝ} (hu : Differentiable ℝ u) (a : Fin 3) (y : Coord) :
    dAxis a u y = fderiv ℝ u y (Pi.single a 1) :=
  (axis_deriv_aux hu a y).deriv

theorem dAxis_deriv {u : Coord → ℝ} (hu : Differentiable ℝ u) (a : Fin 3) (y : Coord) :
    HasDerivAt (fun s => u (Function.update y a s)) (dAxis a u y) (y a) := by
  rw [dAxis_fderiv hu]
  exact axis_deriv_aux hu a y

theorem dAxis_smooth {u : Coord → ℝ} (hu : ContDiff ℝ 2 u) (a : Fin 3) :
    ContDiff ℝ 1 (dAxis a u) := by
  have hd := hu.differentiable (by norm_num)
  rw [show dAxis a u = fun y => fderiv ℝ u y (Pi.single a 1) from funext (dAxis_fderiv hd a)]
  exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem dAxis_period {u : Coord → ℝ} (hp : UnitPeriodic u) (a : Fin 3) (y : Coord) :
    dAxis a u (Function.update y a (y a + 1)) = dAxis a u y := by
  let g (s : ℝ) := u (Function.update y a s)
  have he : (fun t => g (t + 1)) = g := by
    funext t
    simpa only [g, Function.update_self, Function.update_idem] using hp (Function.update y a t) a
  simp only [dAxis, Function.update_self, Function.update_idem]
  change deriv g (y a + 1) = deriv g (y a)
  rw [← deriv_comp_add_const, he]

/-- Całka z dywergencji okresowego strumienia C¹ po komórce o dowolnym
początku. Wystarcza okresowość każdej składowej w jej własnym kierunku. -/
theorem periodic_flux_zero (F : Fin 3 → Coord → ℝ) (hc : ∀ a, ContDiff ℝ 1 (F a))
    (hp : ∀ a y, F a (Function.update y a (y a + 1)) = F a y) (p : Coord) :
    (∫ y in Set.Icc p (p + 1), ∑ a, dAxis a (F a) y) = 0 := by
  have hd (a) : Differentiable ℝ (F a) := (hc a).differentiable one_ne_zero
  have hi : Continuous (fun y => ∑ a, fderiv ℝ (F a) y (Pi.single a 1)) :=
    continuous_finsetSum _ fun a _ => ((hc a).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hle : p ≤ p + 1 := fun a => by simp
  simp_rw [fun a => dAxis_fderiv (hd a) a]
  rw [integral_divergence_of_hasFDerivAt_off_countable' (n := 2) p (p + 1) hle F
    (fun a => fderiv ℝ (F a)) ∅ Set.countable_empty (fun a => (hc a).continuous.continuousOn)
    (fun y _ a => (hd a y).hasFDerivAt) hi.integrableOn_Icc]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hface (z : Fin 2 → ℝ) :
      F a (a.insertNth ((p + 1) a) z) = F a (a.insertNth (p a) z) := by
    simpa only [Fin.insertNth_apply_same, Fin.update_insertNth, Pi.add_apply, Pi.one_apply]
      using hp a (a.insertNth (p a) z)
  simp_rw [hface, sub_self]

/-- Warunek konieczny dla każdego okresowego rozwiązania klasy C². -/
theorem mean_minusDelta {u : Coord → ℝ} (hu : ContDiff ℝ 2 u) (hp : UnitPeriodic u) :
    mean (minusDelta u) = 0 := by
  unfold mean minusDelta
  rw [integral_neg, ← zero_add (1 : Coord), periodic_flux_zero (fun a => dAxis a u)
    (dAxis_smooth hu) (dAxis_period hp), neg_zero]

private theorem gradient_integral_zero {u : Coord → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : UnitPeriodic u) (hl : minusDelta u = 0) (p : Coord) :
    (∫ y in Set.Icc p (p + 1), ∑ a, dAxis a u y ^ 2) = 0 := by
  let F (a : Fin 3) (y : Coord) := u y * dAxis a u y
  have hc (a) : ContDiff ℝ 1 (F a) := (hu.of_le (by norm_num)).mul (dAxis_smooth hu a)
  have hf (a y) : F a (Function.update y a (y a + 1)) = F a y := by
    simp only [F, hp y a, dAxis_period hp]
  have hd (a : Fin 3) (y : Coord) :
      dAxis a (F a) y = dAxis a u y ^ 2 + u y * dAxis a (dAxis a u) y := by
    rw [sq]
    exact ((dAxis_deriv (hu.differentiable (by norm_num)) a y).mul
      (dAxis_deriv ((dAxis_smooth hu a).differentiable one_ne_zero) a y)).deriv.trans
        (by rw [Function.update_eq_self])
  have he (y : Coord) : (∑ a, dAxis a (F a) y) = ∑ a, dAxis a u y ^ 2 := by
    have hz : (∑ a, dAxis a (dAxis a u) y) = 0 := neg_eq_zero.mp (congrFun hl y)
    simp only [hd, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]
  simpa only [he] using periodic_flux_zero F hc hf p

theorem harmonic_dAxis_zero {u : Coord → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : UnitPeriodic u) (hl : minusDelta u = 0) (x : Coord) (a : Fin 3) :
    dAxis a u x = 0 := by
  let g (y : Coord) := ∑ b, dAxis b u y ^ 2
  have hg : Continuous g := continuous_finsetSum _ fun b _ => (dAxis_smooth hu b).continuous.pow 2
  let p : Coord := fun b => x b - 1 / 2
  let s := Set.Icc p (p + 1)
  have hx : x ∈ interior s := by
    apply mem_interior_iff_mem_nhds.mpr
    apply pi_Icc_mem_nhds
    · intro b
      unfold p
      linarith
    · intro b
      simp only [Pi.add_apply, Pi.one_apply, p]
      linarith
  have hg₀ : 0 ≤ g := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : g =ᵐ[volume.restrict s] 0 :=
    (integral_eq_zero_iff_of_nonneg hg₀ hg.integrableOn_Icc).mp
      (gradient_integral_zero hu hp hl p)
  have hz : g x = 0 := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset interior_subset he) isOpen_interior
    hg.continuousOn continuous_const.continuousOn hx
  have hs : dAxis a u x ^ 2 ≤ g x :=
    Finset.single_le_sum (f := fun b => dAxis b u x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact sq_eq_zero_iff.mp (le_antisymm (hs.trans_eq hz) (sq_nonneg _))

/-- Na torusie funkcja harmoniczna klasy C² jest stała. -/
theorem harmonic_constant {u : Coord → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : UnitPeriodic u) (hl : minusDelta u = 0) (x y : Coord) : u x = u y := by
  have hd := hu.differentiable (by norm_num)
  refine is_const_of_fderiv_eq_zero hd (fun z => ?_) x y
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ u z v = 0
  rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  have he : (Pi.single a (v a) : Coord) = v a • (Pi.single a 1 : Coord) := by
    funext b
    by_cases h : b = a <;> simp [h]
  rw [he, map_smul, ← dAxis_fderiv hd, harmonic_dAxis_zero hu hp hl, smul_zero]

theorem dAxis_sub {u v : Coord → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (a : Fin 3) : dAxis a (u - v) = dAxis a u - dAxis a v := by
  funext y
  exact ((dAxis_deriv hu a y).sub (dAxis_deriv hv a y)).deriv

theorem minusDelta_sub {u v : Coord → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    minusDelta (u - v) = minusDelta u - minusDelta v := by
  funext y
  have h (a : Fin 3) : dAxis a (dAxis a (u - v)) =
      dAxis a (dAxis a u) - dAxis a (dAxis a v) := by
    rw [dAxis_sub (hu.differentiable (by norm_num)) (hv.differentiable (by norm_num))]
    exact dAxis_sub ((dAxis_smooth hu a).differentiable one_ne_zero)
      ((dAxis_smooth hv a).differentiable one_ne_zero) a
  simp only [minusDelta, h, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

theorem mean_constant (b : ℝ) : mean (fun _ => b) = b := by
  have he : tone 0 (b : ℂ) = fun _ => b := by
    funext y
    rw [tone_const, Complex.ofReal_re]
  rw [← he, tone_mean, ite_eq_left rfl, Complex.ofReal_re]

/-- Jednakowe prawe strony i średnie wyznaczają to samo rozwiązanie C². -/
theorem poisson_unique {u v : Coord → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : UnitPeriodic u) (hpv : UnitPeriodic v) (hm : mean u = mean v)
    (hl : minusDelta u = minusDelta v) : u = v := by
  have hperiod : UnitPeriodic (u - v) := by
    intro y a
    simp only [Pi.sub_apply, hpu y a, hpv y a]
  have hzero : minusDelta (u - v) = 0 := by rw [minusDelta_sub hu hv, hl, sub_self]
  have hconst : u - v = fun _ => (u - v) 0 :=
    funext fun x => harmonic_constant (hu.sub hv) hperiod hzero x 0
  have hm₀ : mean (u - v) = 0 := by
    unfold mean at *
    simp only [Pi.sub_apply]
    rw [integral_sub hu.continuous.integrableOn_Icc hv.continuous.integrableOn_Icc, hm, sub_self]
  rw [hconst, mean_constant] at hm₀
  exact sub_eq_zero.mp (hconst.trans (funext fun _ => hm₀))

/-- Istnienie i jednoznaczność w klasie okresowej C² dla dowolnych danych
o skończonym widmie dokładnie pod warunkiem neutralności. -/
theorem periodic_poisson_iff {ι : Type} [Fintype ι] (k : ι → Wave) (c : ι → ℂ) :
    (∃! u : Coord → ℝ, ContDiff ℝ 2 u ∧ UnitPeriodic u ∧ mean u = 0 ∧
      minusDelta u = source k c) ↔ mean (source k c) = 0 := by
  constructor
  · rintro ⟨u, ⟨hu, hpu, _, hl⟩, _⟩
    rw [← hl, mean_minusDelta hu hpu]
  · intro hm
    obtain ⟨hu, hpu, hz, hl⟩ := inverse_poisson k c hm
    have hu₂ : ContDiff ℝ 2 (inverse k c) := hu.of_le le_top
    refine ⟨inverse k c, ⟨hu₂, hpu, hz, hl⟩, ?_⟩
    rintro v ⟨hv, hpv, hv₀, hvf⟩
    exact poisson_unique hv hu₂ hpv hpu (hv₀.trans hz.symm) (hvf.trans hl.symm)

end SeedCore.V5.B8Green

end
