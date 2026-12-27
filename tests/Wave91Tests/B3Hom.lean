import SeedCore.V5.Monopole.B3HomHomotopy
import SeedCore.V5.Monopole.B3HomCartesian

/-!
# B3.1. Próby orientacji, degeneracji i nietrywialnej homotopii
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection Real
open scoped Manifold ContDiff

/-- Niezależne sprawdzenie znaku i podwójnego sumowania w bazie SEED. -/
theorem test_orientation :
    leviCivita 0 1 2 = 1 ∧ leviCivita 0 2 1 = -1 ∧ leviCivita 2 2 1 = 0 := by
  norm_num [leviCivita, det3, axis, EuclideanSpace.single]

/-- Mapa stała ma stopień zero. -/
theorem test_constant (n : S2) : degreeS2 (fun _ => n) = 0 := by
  simp [degreeS2, degree, density, det3_zero_right]

/-- Przy zerowym promieniu surowa całka degeneruje się do zera. -/
theorem test_zero_radius : degreeOn hedgehogDir 0 = 0 := by
  simp [degreeOn, sphereR, degree, density, det3_zero_right]

/-- Test znaku, wykonany na pochodnych mapy antypodalnej. -/
theorem test_antipode : degreeS2 (fun n => -n) = -1 := by
  have hn (n u v : Space) : det3 (-n) (-u) (-v) = -det3 n u v := by
    simp [det3]
    ring
  have hd (θ φ : ℝ) : density (fun t p => -spherePoint t p) θ φ = -sin θ := by
    have hθ : HasDerivAt (fun t => -spherePoint t φ) (-thetaVec θ φ) θ :=
      (spherePoint_hasDerivAt_theta θ φ).neg
    have hφ : HasDerivAt (fun p => -spherePoint θ p) (-phiVec θ φ) φ :=
      (spherePoint_hasDerivAt_phi θ φ).neg
    rw [density, hθ.deriv, hφ.deriv, hn, det3_spherePoint]
  change degree (fun t p => -spherePoint t p) = -1
  rw [← degree_spherePoint]
  simp only [degree, hd, density_spherePoint, intervalIntegral.integral_neg, mul_neg]

/-- Wykluczenie gładkiej deformacji identyczności do mapy antypodalnej. -/
theorem test_no_antipodal_homotopy {H : unitInterval × S2 → S2}
    (hH : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) 2 H)
    (h₀ : ∀ n, H (0, n) = n) (h₁ : ∀ n, H (1, n) = -n) : False := by
  have he := degreeS2_eq_of_homotopy (f := id) (g := fun n => -n) hH h₀ h₁
  rw [degreeS2_id, test_antipode] at he
  norm_num at he

/-- Obrót o kąt od zera do `π/2` wokół trzeciej osi. -/
def quarterTurn (p : ℝ × Space) : Space :=
  !₂[cos (π / 2 * p.1) * p.2 0 - sin (π / 2 * p.1) * p.2 1,
    sin (π / 2 * p.1) * p.2 0 + cos (π / 2 * p.1) * p.2 1, p.2 2]

theorem quarterTurn_norm (s : ℝ) (x : Space) : ‖quarterTurn (s, x)‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [space_norm_sq, space_norm_sq]
  simp [quarterTurn]
  calc
    _ = (sin (π / 2 * s) ^ 2 + cos (π / 2 * s) ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq, one_mul]

theorem quarterTurn_contDiff {m : WithTop ℕ∞} : ContDiff ℝ m quarterTurn := by
  have hp (i : Fin 3) : ContDiff ℝ m (fun x : ℝ × Space => x.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hc : ContDiff ℝ m (fun x : ℝ × Space => cos (π / 2 * x.1)) := by fun_prop
  have hs : ContDiff ℝ m (fun x : ℝ × Space => sin (π / 2 * x.1)) := by fun_prop
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc.mul (hp 0)).sub (hs.mul (hp 1))
  · exact (hs.mul (hp 0)).add (hc.mul (hp 1))
  · exact hp 2

def turnS2 (p : unitInterval × S2) : S2 :=
  ⟨quarterTurn (p.1, p.2), by
    rw [Metric.mem_sphere, dist_zero_right, quarterTurn_norm]
    simpa only [S2, Metric.mem_sphere, dist_zero_right] using p.2.property⟩

theorem turnS2_smooth : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) ∞ turnS2 := by
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun p : unitInterval × S2 => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hx : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, Space) ∞
      (fun p : unitInterval × S2 => (p.2 : Space)) :=
    sphereVal_contMDiff.comp contMDiff_snd
  have hh := quarterTurn_contDiff.contMDiff.comp (ht.prodMk_space hx)
  exact hh.codRestrict_sphere (n := 2) (fun p => (turnS2 p).property)

theorem quarterTurn_zero (x : Space) : quarterTurn (0, x) = x := by
  ext i
  fin_cases i <;> simp [quarterTurn]

theorem turnS2_start (n : S2) : turnS2 (0, n) = n :=
  Subtype.ext (quarterTurn_zero n)

/-- Koniec homotopii istotnie przenosi pierwszy punkt równika na drugi. -/
theorem test_quarterTurn_moves :
    turnS2 (1, sphereParam (π / 2) 0) = sphereParam (π / 2) (π / 2) := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [turnS2, quarterTurn, sphereParam, spherePoint]

/-- Pełne twierdzenie zastosowane do konkretnej gładkiej homotopii. -/
theorem test_quarterTurn_degree (s : unitInterval) :
    degreeS2 (fun n => turnS2 (s, n)) = 1 := by
  rw [degreeS2_smooth_homotopy turnS2_smooth s 0]
  simp only [turnS2_start]
  exact degreeS2_id

/-- Osobny test wariantu przestrzennego dla każdej dodatniej długości promienia.
Na rozważanej sferze pole początkowe to dokładnie kierunek jeża. -/
theorem test_rotated_direction {R : ℝ} (hR : 0 < R) (s : unitInterval) :
    degreeOn (fun x => quarterTurn ((s : ℝ), R⁻¹ • x)) R = 1 := by
  let H : ℝ × Space → Space := fun p => quarterTurn (p.1, R⁻¹ • p.2)
  have hc : ContDiff ℝ 2 (fun p : ℝ × Space => (p.1, R⁻¹ • p.2)) := by fun_prop
  have hd : ContDiff ℝ 2 H := quarterTurn_contDiff.comp hc
  have hu : Set.MapsTo H (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Space) R) S2 := by
    rintro ⟨r, x⟩ hx
    have hx' : x ∈ Metric.sphere (0 : Space) R := hx.2
    rw [Metric.mem_sphere, dist_zero_right] at hx'
    change quarterTurn (r, R⁻¹ • x) ∈ Metric.sphere (0 : Space) 1
    rw [Metric.mem_sphere, dist_zero_right, quarterTurn_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), hx', inv_mul_cancel₀ hR.ne']
  refine (degreeOn_homotopy hR hd.contDiffOn hu s 0).trans ?_
  change degreeOn (fun x => quarterTurn (0, R⁻¹ • x)) R = 1
  simp only [degreeOn, quarterTurn_zero, sphereR, inv_smul_smul₀ hR.ne']
  exact degree_spherePoint

end SeedCore.V5.B3Hom
end
