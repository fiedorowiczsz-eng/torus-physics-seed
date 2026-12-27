import SeedCore.V5.Monopole.B3HomBase

/-!
# B3.1. Algebra i różniczkowanie iloczynu potrójnego
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open SeedCore.L5_BPSHedgehog
open scoped RealInnerProductSpace

theorem det3_cyclic (n u v : Space) : det3 n u v = det3 u v n := by
  unfold det3
  ring

theorem det3_swap (n u v : Space) : det3 n u v = -det3 n v u := by
  unfold det3
  ring

theorem det3_zero_right (n u : Space) : det3 n u 0 = 0 := by
  simp [det3]

theorem det3_zero_middle (n v : Space) : det3 n 0 v = 0 := by
  simp [det3]

theorem det3_smul_left (r : ℝ) (n u v : Space) : det3 (r • n) u v = r * det3 n u v := by
  simp [det3]
  ring

theorem det3_smul_middle (r : ℝ) (n u v : Space) : det3 n (r • u) v = r * det3 n u v := by
  rw [det3_cyclic, det3_smul_left, ← det3_cyclic]

theorem det3_smul_right (r : ℝ) (n u v : Space) : det3 n u (r • v) = r * det3 n u v := by
  rw [← det3_cyclic, det3_smul_left, det3_cyclic]

/-- Postać współrzędnościowa tożsamości Grama w wymiarze trzy. -/
theorem det3_gram (n u v w : Space) :
    ‖n‖ ^ 2 * det3 u v w =
      ⟪n, u⟫ * det3 n v w + ⟪n, v⟫ * det3 u n w + ⟪n, w⟫ * det3 u v n := by
  rw [space_norm_sq]
  simp [PiLp.inner_apply, Fin.sum_univ_three, det3]
  ring

/-- Trzy wektory styczne w tym samym punkcie sfery mają zerową objętość. -/
theorem det3_tangent {n u v w : Space} (hn : ‖n‖ = 1)
    (hu : ⟪n, u⟫ = 0) (hv : ⟪n, v⟫ = 0) (hw : ⟪n, w⟫ = 0) :
    det3 u v w = 0 := by
  simpa [hn, hu, hv, hw] using det3_gram n u v w

/-- Styczność wynika z różniczkowania stałego kwadratu normy. -/
theorem tangent_of_unit_curve {f : ℝ → Space} {v : Space} {x : ℝ}
    (hf : HasDerivAt f v x) (hunit : ∀ t, ‖f t‖ = 1) :
    ⟪f x, v⟫ = 0 := by
  have hc : HasDerivAt (fun t => ‖f t‖ ^ 2) 0 x := by
    simp only [hunit]
    exact hasDerivAt_const _ _
  have he := hf.norm_sq.unique hc
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

/-- Pochodna każdej współrzędnej krzywej. -/
theorem coord_hasDerivAt {f : ℝ → Space} {v : Space} {x : ℝ}
    (hf : HasDerivAt f v x) (i : Fin 3) :
    HasDerivAt (fun t => f t i) (v i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt x hf

/-- Reguła Leibniza dla wyznacznika ze zmiennymi trzema argumentami. -/
theorem det3_hasDerivAt {f g h : ℝ → Space} {u v w : Space} {x : ℝ}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) (hh : HasDerivAt h w x) :
    HasDerivAt (fun t => det3 (f t) (g t) (h t))
      (det3 u (g x) (h x) + det3 (f x) v (h x) + det3 (f x) (g x) w) x := by
  have a := coord_hasDerivAt hf
  have b := coord_hasDerivAt hg
  have c := coord_hasDerivAt hh
  have h₀ := (a 0).mul (((b 1).mul (c 2)).sub ((b 2).mul (c 1)))
  have h₁ := (a 1).mul (((b 2).mul (c 0)).sub ((b 0).mul (c 2)))
  have h₂ := (a 2).mul (((b 0).mul (c 1)).sub ((b 1).mul (c 0)))
  convert! (h₀.add h₁).add h₂ using 1
  simp only [det3, Pi.sub_apply, Pi.mul_apply]
  ring

/-- Ciągłość obliczonego wyznacznika. -/
theorem continuous_det3 {X : Type*} [TopologicalSpace X] {f g h : X → Space}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => det3 (f x) (g x) (h x)) := by
  have a (i : Fin 3) : Continuous (fun x => f x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf
  have b (i : Fin 3) : Continuous (fun x => g x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hg
  have c (i : Fin 3) : Continuous (fun x => h x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hh
  exact (((a 0).mul (((b 1).mul (c 2)).sub ((b 2).mul (c 1)))).add
    ((a 1).mul (((b 2).mul (c 0)).sub ((b 0).mul (c 2))))).add
      ((a 2).mul (((b 0).mul (c 1)).sub ((b 1).mul (c 0))))

end SeedCore.V5.B3Hom
end
