import SeedCore.V5.Monopole.B3HomBase
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# B3.1. Rachunek całek na prostokącie

Z twierdzenia Fubiniego i jednowymiarowego wzoru Newtona–Leibniza wyprowadzamy
różniczkowanie całki iterowanej. Zakładamy ciągłość funkcji i faktycznie
obliczonej pochodnej. Nie są potrzebne żadne oszacowania poza prostokątami.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open MeasureTheory Set

/-- Zamiana kolejności całkowania funkcji ciągłej, również dla granic odwróconych. -/
theorem swap_intervals {F : ℝ → ℝ → ℝ} (h : Continuous F.uncurry) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  apply intervalIntegral_intervalIntegral_swap
  exact (h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- Różniczkowanie całki po przedziale z ciągłą pochodną parametryczną. -/
theorem hasDerivAt_integral {F D : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ x y, HasDerivAt (fun t => F t y) (D x y) x) (a b x : ℝ) :
    HasDerivAt (fun t => ∫ y in a..b, F t y) (∫ y in a..b, D x y) x := by
  have hc : Continuous (fun t => ∫ y in a..b, D t y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hD a b
  have he : (fun t => ∫ y in a..b, F t y) =
      fun t => (∫ r in (0 : ℝ)..t, ∫ y in a..b, D r y) + ∫ y in a..b, F 0 y := by
    funext t
    apply sub_eq_iff_eq_add.mp
    rw [← intervalIntegral.integral_sub ((hF.uncurry_left t).intervalIntegrable a b)
      ((hF.uncurry_left 0).intervalIntegrable a b), swap_intervals hD]
    apply intervalIntegral.integral_congr
    intro y _
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r y)
      ((hD.uncurry_right y).intervalIntegrable 0 t)).symm
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

/-- Zmienna pierwsza jest parametrem. Całkę liczymy w kolejności zewnętrzna
kolatytuda i wewnętrzny azymut. -/
theorem hasDerivAt_rectangle {F D : ℝ × ℝ × ℝ → ℝ}
    (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ s θ φ, HasDerivAt (fun t => F (t, θ, φ)) (D (s, θ, φ)) s)
    (a b c d s : ℝ) :
    HasDerivAt (fun t => ∫ θ in a..b, ∫ φ in c..d, F (t, θ, φ))
      (∫ θ in a..b, ∫ φ in c..d, D (s, θ, φ)) s := by
  apply hasDerivAt_integral
    (F := fun t θ => ∫ φ in c..d, F (t, θ, φ))
    (D := fun t θ => ∫ φ in c..d, D (t, θ, φ))
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x : ℝ × ℝ => fun φ => F (x.1, x.2, φ))
      (hF.comp (show Continuous (fun x : (ℝ × ℝ) × ℝ =>
        (x.1.1, x.1.2, x.2)) by fun_prop)) c d
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x : ℝ × ℝ => fun φ => D (x.1, x.2, φ))
      (hD.comp (show Continuous (fun x : (ℝ × ℝ) × ℝ =>
        (x.1.1, x.1.2, x.2)) by fun_prop)) c d
  · intro t θ
    have hj : Continuous (fun x : ℝ × ℝ => (x.1, θ, x.2)) := by fun_prop
    exact hasDerivAt_integral (F := fun r φ => F (r, θ, φ)) (D := fun r φ => D (r, θ, φ))
      (hF.comp hj) (hD.comp hj) (fun r φ => hd r θ φ) c d t

/-- Wkłady obu par przeciwległych boków znoszą się, gdy ich ślady są równe. -/
theorem integral_rectangle_boundary_cancel {B C U V : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hU : Continuous U.uncurry) (hV : Continuous V.uncurry)
    (hB : ∀ θ φ, HasDerivAt (fun t => B t φ) (U θ φ) θ)
    (hC : ∀ θ φ, HasDerivAt (fun p => C θ p) (V θ φ) φ)
    (hpole : ∀ φ, B b φ = B a φ) (hseam : ∀ θ, C θ d = C θ c) :
    (∫ θ in a..b, ∫ φ in c..d, U θ φ - V θ φ) = 0 := by
  have hinner (θ : ℝ) :
      (∫ φ in c..d, U θ φ - V θ φ) = ∫ φ in c..d, U θ φ := by
    rw [intervalIntegral.integral_sub ((hU.uncurry_left θ).intervalIntegrable _ _)
      ((hV.uncurry_left θ).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hC θ p)
        ((hV.uncurry_left θ).intervalIntegrable c d), hseam θ, sub_self, sub_zero]
  have houter (φ : ℝ) : (∫ θ in a..b, U θ φ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hB t φ)
      ((hU.uncurry_right φ).intervalIntegrable a b), hpole φ, sub_self]
  simp_rw [hinner]
  rw [swap_intervals hU]
  simp [houter]

end SeedCore.V5.B3Hom
end
