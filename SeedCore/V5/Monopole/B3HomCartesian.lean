import SeedCore.V5.Monopole.B3HomHedgehog
import SeedCore.V5.Monopole.B3HomDeterminant
import SeedCore.L5_BPSConnection

/-!
# B3.1. Od symbolu Levi-Civity do formy w parametrach sferycznych

Używamy dokładnie osi i iloczynu wektorowego z koneksji SEED.
Sumowanie po obu kolejnościach `j,k` daje czynnik dwa. Po ściągnięciu
na sferę dostajemy współczynnik z `density` bez dodatkowego jakobianu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection Real
open scoped RealInnerProductSpace

theorem det3_eq_inner_adjCross (n u v : Space) : det3 n u v = ⟪n, adjCross u v⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, adjCross, det3]
  ring

/-- Symbol orientacji fizycznych osi SEED. -/
def leviCivita (i j k : Fin 3) : ℝ := det3 (axis i) (axis j) (axis k)

/-- Pełna suma po dwóch indeksach w normalizacji `1/(8π)`. -/
def cartesianKronecker (n : Space → Space) (i : Fin 3) (x : Space) : ℝ :=
  (1 / (8 * π)) * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k *
    ⟪n x, adjCross (axisDeriv j n x) (axisDeriv k n x)⟫

/-- Składowa cykliczna bez normalizacji, w porządku pola magnetycznego SEED. -/
def degreeCurrent (n : Space → Space) (i : Fin 3) (x : Space) : ℝ :=
  det3 (n x) (axisDeriv (cyclicNext i) n x) (axisDeriv (cyclicPrev i) n x)

theorem leviCivita_sum (i : Fin 3) (T : Fin 3 → Fin 3 → ℝ) :
    (∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k * T j k) =
      T (cyclicNext i) (cyclicPrev i) - T (cyclicPrev i) (cyclicNext i) := by
  fin_cases i <;>
    norm_num [Fin.sum_univ_three, leviCivita, det3, axis, EuclideanSpace.single,
      cyclicNext, cyclicPrev] <;> ring

/-- Antysymetria podwaja składową cykliczną. -/
theorem cartesianKronecker_eq (n : Space → Space) (i : Fin 3) (x : Space) :
    cartesianKronecker n i x = (1 / (4 * π)) * degreeCurrent n i x := by
  unfold cartesianKronecker degreeCurrent
  rw [leviCivita_sum i (fun j k => ⟪n x, adjCross (axisDeriv j n x) (axisDeriv k n x)⟫),
    ← det3_eq_inner_adjCross, ← det3_eq_inner_adjCross,
    det3_swap (n x) (axisDeriv (cyclicPrev i) n x) (axisDeriv (cyclicNext i) n x)]
  ring

theorem det3_add_middle (n a b v : Space) : det3 n (a + b) v = det3 n a v + det3 n b v := by
  simp [det3]
  ring

theorem det3_add_right (n u a b : Space) : det3 n u (a + b) = det3 n u a + det3 n u b := by
  simp [det3]
  ring

theorem det3_repeat (n u : Space) : det3 n u u = 0 := by
  unfold det3
  ring

/-- Rozwinięcie na osiach kartezjańskich. -/
theorem axis_expansion (x : Space) :
    x = x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 := by
  ext i
  fin_cases i <;> simp [axis, EuclideanSpace.single]

/-- Wzór na ściągnięcie formy przez różniczkę w dwóch dowolnych kierunkach. -/
theorem det3_linear_image (n : Space) (L : Space →L[ℝ] Space) (u v : Space) :
    det3 n (L u) (L v) =
      ∑ i : Fin 3, adjCross u v i * det3 n (L (axis (cyclicNext i))) (L (axis (cyclicPrev i))) := by
  have he (w : Space) : L w = w 0 • L (axis 0) + w 1 • L (axis 1) + w 2 • L (axis 2) := by
    conv => lhs; rw [axis_expansion w]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
  rw [he u, he v]
  simp only [det3_add_middle, det3_add_right, det3_smul_middle, det3_smul_right,
    Fin.sum_univ_three, det3_repeat]
  rw [det3_swap n (L (axis 1)) (L (axis 0)), det3_swap n (L (axis 0)) (L (axis 2)),
    det3_swap n (L (axis 2)) (L (axis 1))]
  simp [adjCross, cyclicNext, cyclicPrev]
  ring

/-- Wektor powierzchniowy w orientacji zewnętrznej. -/
theorem sphereR_areaVector (R θ φ : ℝ) :
    adjCross (R • thetaVec θ φ) (R • phiVec θ φ) = (R ^ 2 * sin θ) • spherePoint θ φ := by
  ext i
  fin_cases i <;> simp [adjCross, thetaVec, phiVec, spherePoint]
  · ring
  · ring
  · calc
      _ = R ^ 2 * sin θ * cos θ * (sin φ ^ 2 + cos φ ^ 2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, mul_one]

theorem sphereR_hasDerivAt_theta (R θ φ : ℝ) :
    HasDerivAt (fun t => sphereR R t φ) (R • thetaVec θ φ) θ :=
  (spherePoint_hasDerivAt_theta θ φ).const_smul R

theorem sphereR_hasDerivAt_phi (R θ φ : ℝ) :
    HasDerivAt (fun p => sphereR R θ p) (R • phiVec θ φ) φ :=
  (spherePoint_hasDerivAt_phi θ φ).const_smul R

/-- Łańcuchowa postać gęstości w przyjętej orientacji. -/
theorem density_eq_degreeCurrent {n : Space → Space} {R θ φ : ℝ}
    (hn : DifferentiableAt ℝ n (sphereR R θ φ)) :
    density (fun t p => n (sphereR R t p)) θ φ =
      R ^ 2 * sin θ * ∑ i : Fin 3, spherePoint θ φ i * degreeCurrent n i (sphereR R θ φ) := by
  have hθ : HasDerivAt (fun t => n (sphereR R t φ))
      (fderiv ℝ n (sphereR R θ φ) (R • thetaVec θ φ)) θ :=
    hn.hasFDerivAt.comp_hasDerivAt θ (sphereR_hasDerivAt_theta R θ φ)
  have hφ : HasDerivAt (fun p => n (sphereR R θ p))
      (fderiv ℝ n (sphereR R θ φ) (R • phiVec θ φ)) φ :=
    hn.hasFDerivAt.comp_hasDerivAt φ (sphereR_hasDerivAt_phi R θ φ)
  rw [density, hθ.deriv, hφ.deriv, det3_linear_image, sphereR_areaVector, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [degreeCurrent, axisDeriv, mul_assoc]

/-- Równość punktowa postaci kartezjańskiej z `εᵢⱼₖ/(8π)` i formy kątowej. -/
theorem kronecker_eq_cartesian {n : Space → Space} {R θ φ : ℝ}
    (hn : DifferentiableAt ℝ n (sphereR R θ φ)) :
    kronecker (fun t p => n (sphereR R t p)) θ φ =
      R ^ 2 * sin θ * ∑ i : Fin 3, spherePoint θ φ i * cartesianKronecker n i (sphereR R θ φ) := by
  rw [kronecker, density_eq_degreeCurrent hn]
  simp only [cartesianKronecker_eq, Fin.sum_univ_three]
  ring

/-- Całka na sferze fizycznej przy normalizacji wyłączonej przed nawias. -/
theorem degreeOn_eq_integral_degreeCurrent {n : Space → Space} {R : ℝ} (hR : 0 < R)
    (hn : ∀ x, ‖x‖ = R → DifferentiableAt ℝ n x) :
    degreeOn n R = (1 / (4 * π)) * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π,
      R ^ 2 * sin θ * ∑ i : Fin 3, spherePoint θ φ i * degreeCurrent n i (sphereR R θ φ) := by
  have hd (θ φ : ℝ) := density_eq_degreeCurrent (hn _ (sphereR_norm hR θ φ))
  simp only [degreeOn, degree, hd]

/-- Całka ze standardowej sumy z symbolem Levi-Civity. -/
theorem degreeOn_eq_integral_cartesian {n : Space → Space} {R : ℝ} (hR : 0 < R)
    (hn : ∀ x, ‖x‖ = R → DifferentiableAt ℝ n x) :
    degreeOn n R = ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π,
      R ^ 2 * sin θ * ∑ i : Fin 3, spherePoint θ φ i * cartesianKronecker n i (sphereR R θ φ) := by
  have hd (θ φ : ℝ) := kronecker_eq_cartesian (hn _ (sphereR_norm hR θ φ))
  rw [degreeOn, degree_eq_integral_kronecker]
  simp only [hd]

/-- Kierunek jest gładki poza jedynym zerem jeża. -/
theorem hedgehogDir_contDiffAt {m : WithTop ℕ∞} {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ m hedgehogDir x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem hedgehogDir_diff_sphere {R : ℝ} (hR : 0 < R) (θ φ : ℝ) :
    DifferentiableAt ℝ hedgehogDir (sphereR R θ φ) := by
  have hx : sphereR R θ φ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [sphereR_norm hR]
    exact hR.ne'
  exact (hedgehogDir_contDiffAt (m := 1) hx).differentiableAt one_ne_zero

/-- Wprost obliczona całka z sumy kartezjańskiej dla jeża na `S²_R`. -/
theorem integral_cartesian_hedgehog {R : ℝ} (hR : 0 < R) :
    (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, R ^ 2 * sin θ *
      ∑ i : Fin 3, spherePoint θ φ i * cartesianKronecker hedgehogDir i (sphereR R θ φ)) = 1 := by
  have hp (θ φ : ℝ) := kronecker_eq_cartesian (hedgehogDir_diff_sphere hR θ φ)
  simp_rw [← hp]
  rw [← degree_eq_integral_kronecker]
  exact degree_hedgehog hR

/-- Normalizacja rzeczywistego wektora Higgsa z koneksji SEED.
Poza środkiem dodatni współczynnik radialny się skraca. -/
theorem normalized_higgsVector (x : Space) :
    ‖higgsVector x‖⁻¹ • higgsVector x = hedgehogDir x := by
  have hc := (SeedCore.L5_BPSProfiles.coeff_bounds (sq_nonneg ‖x‖)).1.1
  rw [higgsVector, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  rfl

theorem degreeOn_normalized_higgsVector {R : ℝ} (hR : 0 < R) :
    degreeOn (fun x => ‖higgsVector x‖⁻¹ • higgsVector x) R = 1 := by
  simp only [normalized_higgsVector]
  exact degreeOn_hedgehogDir hR

/-- Kolejność cykliczna konkretnej bazy odzyskuje dodatnią składową normalną. -/
theorem det3_cyclic_axes (x : Space) (i : Fin 3) :
    det3 x (axis (cyclicNext i)) (axis (cyclicPrev i)) = x i := by
  fin_cases i <;> simp [det3, axis, EuclideanSpace.single, cyclicNext, cyclicPrev]

/-- Różniczkowanie pola postaci `f(x) x`. -/
theorem axisDeriv_mul_id {f : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) :
    axisDeriv i (fun y => f y • y) x = f x • axis i + axisDeriv i f x • x := by
  have hd := hf.hasFDerivAt.fun_smul (hasFDerivAt_id x)
  exact congrArg (fun L : Space →L[ℝ] Space => L (axis i)) hd.fderiv

/-- Wszystkie wyrazy zawierające pochodne współczynnika skalarnego
znikają przez powtórzenie wektora radialnego w wyznaczniku. -/
theorem degreeCurrent_mul_id {f : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) :
    degreeCurrent (fun y => f y • y) i x = f x ^ 3 * x i := by
  have hl (u : Space) : det3 x x u = 0 := by rw [← det3_cyclic, det3_repeat]
  have hr (u : Space) : det3 x u x = 0 := by rw [det3_cyclic, det3_repeat]
  rw [degreeCurrent, axisDeriv_mul_id hf, axisDeriv_mul_id hf, det3_smul_left]
  simp only [det3_add_middle, det3_add_right, det3_smul_middle,
    det3_smul_right, hl, hr, det3_cyclic_axes]
  ring

/-- Kartezjański wzór `xᵢ/‖x‖³` w każdym niezerowym punkcie. -/
theorem degreeCurrent_hedgehogDir {x : Space} (hx : x ≠ 0) (i : Fin 3) :
    degreeCurrent hedgehogDir i x = x i / ‖x‖ ^ 3 := by
  have hd : DifferentiableAt ℝ (fun y : Space => ‖y‖⁻¹) x :=
    ((contDiffAt_norm (n := 1) ℝ hx).inv (norm_ne_zero_iff.mpr hx)).differentiableAt one_ne_zero
  unfold hedgehogDir
  rw [degreeCurrent_mul_id hd, inv_pow, div_eq_mul_inv, mul_comm]

/-- Gęstość na jednostkę pola powierzchni fizycznej. W odróżnieniu od
współczynnika przy `dθ dφ` jest ona dobrze określona także na biegunach. -/
theorem normal_kronecker_hedgehog {R : ℝ} (hR : 0 < R) {n : Space} (hn : ‖n‖ = 1) :
    (∑ i : Fin 3, n i * cartesianKronecker hedgehogDir i (R • n)) =
      1 / (4 * π * R ^ 2) := by
  have hr : ‖R • n‖ = R := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hx : R • n ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact hR.ne')
  have hs : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by rw [← space_norm_sq, hn, one_pow]
  simp only [cartesianKronecker_eq, degreeCurrent_hedgehogDir hx, hr, Fin.sum_univ_three]
  change n 0 * (1 / (4 * π) * (R * n 0 / R ^ 3)) +
      n 1 * (1 / (4 * π) * (R * n 1 / R ^ 3)) +
      n 2 * (1 / (4 * π) * (R * n 2 / R ^ 3)) = _
  field_simp [Real.pi_ne_zero, hR.ne']
  nlinarith [hs]

end SeedCore.V5.B3Hom
end
