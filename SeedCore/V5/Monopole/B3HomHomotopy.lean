import SeedCore.V5.Monopole.B3HomCylinder
import SeedCore.V5.Monopole.B3HomReparam

/-!
# B3.1. Niezmienniczość homotopijna całki Kroneckera

Twierdzenia o mapach na rozmaitościach używają na przedziale struktury
rozmaitości z brzegiem, na sferze zaś struktury pochodzącej z atlasu
stereograficznego. Wariant dla pól euklidesowych wymaga regularności
wyłącznie na cylindrze fizycznym.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open SeedCore.L5_BPSHedgehog Real
open scoped Manifold ContDiff

/-- Regularność mapy kątowej odzyskanej z mapy sfer. -/
theorem spherePullback_contDiff {m : WithTop ℕ∞} {f : S2 → S2}
    (hf : ContMDiff (𝓡 2) (𝓡 2) m f) :
    ContDiff ℝ m (fun x : ℝ × ℝ => (f (sphereParam x.1 x.2) : Space)) :=
  (sphereVal_contMDiff.comp (hf.comp sphereParam_contMDiff)).contDiff

/-- Dla mapy klasy `C¹` współczynnik powierzchniowy jest ciągły także
w miejscach, w których parametryzacja sfery traci rząd. -/
theorem continuous_density {n : ℝ → ℝ → Space} (hn : ContDiff ℝ 1 n.uncurry) :
    Continuous (density n).uncurry := by
  have hd := hn.differentiable one_ne_zero
  have hθ (θ φ : ℝ) : deriv (fun t => n t φ) θ = fderiv ℝ n.uncurry (θ, φ) (1, 0) := by
    have hc := (hd (θ, φ)).hasFDerivAt.comp_hasDerivAt θ
      (l := n.uncurry) (f := fun t => (t, φ))
      ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ φ))
    exact hc.deriv
  have hφ (θ φ : ℝ) : deriv (fun p => n θ p) φ = fderiv ℝ n.uncurry (θ, φ) (0, 1) := by
    have hc := (hd (θ, φ)).hasFDerivAt.comp_hasDerivAt φ
      (l := n.uncurry) (f := fun p => (θ, p))
      ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id' φ))
    exact hc.deriv
  have hc (v : ℝ × ℝ) : Continuous (fun x => fderiv ℝ n.uncurry x v) :=
    (hn.continuous_fderiv one_ne_zero).clm_apply continuous_const
  change Continuous (fun x : ℝ × ℝ => density n x.1 x.2)
  simp only [density, hθ, hφ]
  exact continuous_det3 hn.continuous (hc (1, 0)) (hc (0, 1))

/-- Obie całki w definicji stopnia mapy sfer klasy `C¹` są całkami
z funkcji całkowalnych na odpowiednich przedziałach. -/
theorem degreeS2_intervalIntegrable {f : S2 → S2} (hf : ContMDiff (𝓡 2) (𝓡 2) 1 f) :
    let n := fun θ φ => (f (sphereParam θ φ) : Space)
    (∀ θ, IntervalIntegrable (density n θ) MeasureTheory.volume 0 (2 * π)) ∧
    IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..2 * π, density n θ φ)
      MeasureTheory.volume 0 π := by
  let n := fun θ φ => (f (sphereParam θ φ) : Space)
  have hc := continuous_density (n := n) (spherePullback_contDiff hf)
  have hi : Continuous (fun θ => ∫ φ in (0 : ℝ)..2 * π, density n θ φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2 * π)
  exact ⟨fun θ => (hc.uncurry_left θ).intervalIntegrable _ _, hi.intervalIntegrable _ _⟩

/-- Dla dowolnej homotopii `C²` stopień jest taki sam w każdej parze chwil,
łącznie z końcami domkniętego przedziału. -/
theorem degreeS2_homotopy {H : unitInterval × S2 → S2}
    (hH : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) 2 H) (s t : unitInterval) :
    degreeS2 (fun n => H (s, n)) = degreeS2 (fun n => H (t, n)) := by
  obtain ⟨a, rfl⟩ := intervalTime_surjective s
  obtain ⟨b, rfl⟩ := intervalTime_surjective t
  exact degree_slice_eq (homotopyLift_contDiff hH) (homotopyLift_unit H)
    (homotopyLift_north H) (homotopyLift_south H) (homotopyLift_seam H) a b

/-- Wersja dla dowolnej gładkiej homotopii `[0,1] × S² → S²`. -/
theorem degreeS2_smooth_homotopy {H : unitInterval × S2 → S2}
    (hH : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) ∞ H) (s t : unitInterval) :
    degreeS2 (fun n => H (s, n)) = degreeS2 (fun n => H (t, n)) :=
  degreeS2_homotopy (contMDiff_infty.mp hH 2) s t

/-- Wariant z jawnymi mapami końcowymi. -/
theorem degreeS2_eq_of_homotopy {H : unitInterval × S2 → S2} {f g : S2 → S2}
    (hH : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) 2 H)
    (hf : ∀ n, H (0, n) = f n) (hg : ∀ n, H (1, n) = g n) :
    degreeS2 f = degreeS2 g := by
  simpa only [hf, hg] using degreeS2_homotopy hH 0 1

/-- Każda taka deformacja kierunku jednostkowego jeża zachowuje stopień jeden. -/
theorem degreeS2_of_homotopy_from_id {H : unitInterval × S2 → S2}
    (hH : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) 2 H)
    (h₀ : ∀ n, H (0, n) = n) (s : unitInterval) :
    degreeS2 (fun n => H (s, n)) = 1 := by
  rw [degreeS2_homotopy hH s 0]
  simp only [h₀]
  exact degreeS2_id

/-- Rodzina pól przestrzennych klasy `C²` na `[0,1] × S²_R`. Warunek normy
jednostkowej dotyczy tylko tego cylindra. -/
theorem degreeOn_homotopy {H : ℝ × Space → Space} {R : ℝ} (hR : 0 < R)
    (hH : ContDiffOn ℝ 2 H (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Space) R))
    (hunit : Set.MapsTo H (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Space) R) S2)
    (s t : unitInterval) :
    degreeOn (fun x => H ((s : ℝ), x)) R = degreeOn (fun x => H ((t : ℝ), x)) R := by
  let p : Params → ℝ × Space := fun x => ((intervalTime x.1 : ℝ), sphereR R x.2.1 x.2.2)
  have hp : ContDiff ℝ 2 p := by
    have hc : ContDiff ℝ 2 (fun x : Params => (1 + sin x.1) / 2) := by fun_prop
    have hs : ContDiff ℝ 2 (fun x : Params => spherePoint x.2.1 x.2.2) :=
      (spherePoint_contDiff (m := 2)).comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ))
    exact hc.prodMk (hs.const_smul R)
  have hm (x : Params) : p x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Space) R :=
    ⟨(intervalTime x.1).property, by simp only [p, Metric.mem_sphere, dist_zero_right, sphereR_norm hR]⟩
  have hu (x : Params) : ‖(H ∘ p) x‖ = 1 := by
    simpa only [S2, Metric.mem_sphere, dist_zero_right, Function.comp_apply] using hunit (hm x)
  obtain ⟨a, rfl⟩ := intervalTime_surjective s
  obtain ⟨b, rfl⟩ := intervalTime_surjective t
  refine degree_slice_eq (hH.comp_contDiff hp hm) hu ?_ ?_ ?_ a b
  · intro s φ
    simp only [Function.comp_apply, p, sphereR, spherePoint_zero]
  · intro s φ
    simp only [Function.comp_apply, p, sphereR, spherePoint_pi]
  · intro s θ
    simp only [Function.comp_apply, p, sphereR, spherePoint_seam]

end SeedCore.V5.B3Hom
end
