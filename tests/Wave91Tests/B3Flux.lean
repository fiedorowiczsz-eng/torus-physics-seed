import SeedCore.V5.Monopole.B3Flux

/-!
# Niezależne sprawdzenia normalizacji, znaku i hipotez
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

namespace Tests

/-- Niestała funkcja kątowa. Drugi moment współrzędnej z wynosi 4π/3. -/
theorem solidAngle_second_moment :
    (∫ n : UnitSphere, (n : Space) 2 ^ 2 ∂solidAngle) = 4 * π / 3 := by
  have hc : Continuous (fun x : Space => x 2 ^ 2) := by fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x => -(cos x ^ 3) / 3) (sin t * cos t ^ 2) t := by
    refine (((hasDerivAt_cos t).pow 3).neg.div_const 3).congr_deriv ?_
    norm_num
    ring
  have ht : (∫ t in (0 : ℝ)..π, sin t * cos t ^ 2) = 2 / 3 := by
    have hu : Continuous (fun t => sin t * cos t ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hu.intervalIntegrable _ _)]
    norm_num
  rw [solidAngle_param hc.continuousOn]
  simp only [show ∀ θ φ, sphere θ φ 2 = cos θ from fun _ _ => rfl,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, ht]
  ring

private theorem det3_neg (a b c : Space) : det3 (-a) (-b) (-c) = -det3 a b c := by
  simp [det3_coords]
  ring

/-- Odwrócenie kierunku zmienia znak. -/
theorem antipodal_degree : degree (fun θ φ => -sphere θ φ) = -1 := by
  have ht (θ φ : ℝ) : deriv (fun t => -sphere t φ) θ = -thetaVec θ φ :=
    (sphere_hasDerivAt_theta θ φ).neg.deriv
  have hp (θ φ : ℝ) : deriv (fun t => -sphere θ t) φ = -phiVec θ φ :=
    (sphere_hasDerivAt_phi θ φ).neg.deriv
  simp only [degree, ht, hp, det3_neg, det3_sphere, intervalIntegral.integral_neg,
    integral_sin_area, mul_neg, one_div_mul_cancel (by positivity : 4 * π ≠ 0)]

private theorem cross_zero_left (v : Space) : adjCross 0 v = 0 := by
  ext i
  fin_cases i <;> simp [adjCross]

/-- Sprawdzenie prosto z krzywizny, bez wzoru na granicę rodziny. -/
theorem zero_connection_discrepancy {R : ℝ} (hR : 0 < R) :
    spatialFlux (family 0) R = 0 ∧ sphereDegree (family 0) R = 1 := by
  have hz (i : Fin 3) (x : Space) : spatialMagnetic (family 0) i x = 0 := by
    simp [spatialMagnetic, spatialCurvature, family, axisDeriv, cross_zero_left]
  refine ⟨?_, family_degree 0 hR⟩
  simp [spatialFlux, sphereCurrent, spatialCurrent, hz]

/-- Stały kierunek bez koneksji, z rzeczywistą całkowalnością. -/
def vacuumField : SpatialFields := ⟨fun _ _ => 0, fun _ => axis 2⟩

theorem vacuumField_sector : FluxSector 0 vacuumField := by
  have hp : RegularFields vacuumField := ⟨fun _ => contDiff_const, contDiff_const⟩
  have hi : Integrable (spatialMass vacuumField) := by
    have h : spatialMass vacuumField = 0 := by
      funext x
      simp [spatialMass, spatialGradient, spatialMagnetic, spatialCurvature, axisDeriv, vacuumField,
        cross_zero_left]
    rw [h]
    exact integrable_zero _ _ _
  have hv : Vacuum vacuumField := by
    have hu : ‖axis 2‖ = 1 := by simp [axis, EuclideanSpace.single]
    simpa only [Vacuum, vacuumField, hu] using
      (tendsto_const_nhds (f := cocompact Space) (x := (1 : ℝ)))
  apply fluxSector_of_degree hp hi hv
  filter_upwards with R
  simp [sphereDegree, degree, direction, unitHiggs, vacuumField, det3_coords]

/-- Ta sama koneksja co w BPS oraz odwrócony Higgs. Test uwzględnia obie
pochodne kierunku, znak iloczynu mieszanego i ujemny sektor SEED. -/
def reversed : SpatialFields := weighted monopole (fun _ => -1)

theorem reversed_sector : FluxSector (-1) reversed := by
  have hp : RegularFields reversed := weighted_regular monopole_regular contDiff_const
  have hg (i : Fin 3) (x : Space) :
      spatialGradient reversed i x = -spatialGradient monopole i x := by
    simp [reversed, weighted_gradient monopole_regular contDiff_const]
  have hi : Integrable (spatialMass reversed) := by
    have he : spatialMass reversed = spatialMass monopole := by
      funext x
      have hb (i : Fin 3) : spatialMagnetic reversed i x = spatialMagnetic monopole i x := rfl
      simp [spatialMass, hg, hb]
    rw [he]
    exact monopole_finite
  have hv : Vacuum reversed := by
    simpa [Vacuum, reversed, weighted] using monopole_vacuum
  apply fluxSector_of_degree hp hi hv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have he : direction reversed R = fun θ φ => -sphere θ φ := by
    funext θ φ
    calc
      _ = -direction monopole R θ φ := by simp [direction, unitHiggs, reversed, weighted]
      _ = _ := by rw [monopole_direction hR]
  rw [sphereDegree, he, antipodal_degree]

/-- Sprawdzenie wzoru objętościowego na identyczności. Dla R różnego
od jedności argument całki nie jest odwzorowaniem w sferę jednostkową. -/
theorem radial_cubic {R : ℝ} (hR : 0 ≤ R) :
    degree (fun θ φ => R • sphere θ φ) = R ^ 3 := by
  have hf : ContDiff ℝ 1 (id : Space → Space) := contDiff_id
  have hj (x : Space) : jacobian3 id x = 1 := by
    simp [jacobian3, axisDeriv, det3_coords, axis, EuclideanSpace.single]
  change degree (fun θ φ => id (R • sphere θ φ)) = _
  rw [← sphereCurrent_degree hf, ← degree_gauss hf hR]
  simp only [hj, setIntegral_const, smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  field_simp

/-- Sfera o środku w zerze widzi dokładnie jeden ładunek, gdy zawiera
przesunięty rdzeń. W przypadku rdzenia na sferze nie przypisujemy stopnia. -/
theorem translated_charge (c : Space) {R : ℝ} (hR : 0 < R) :
    (R < ‖c‖ → sphereDegree (translateFields c monopole) R = 0) ∧
    (‖c‖ < R → sphereDegree (translateFields c monopole) R = 1) := by
  have ht : Tendsto (fun x : Space => x - c) (cocompact Space) (cocompact Space) := by
    simp only [sub_eq_add_neg]
    exact (Homeomorph.addRight (-c)).isClosedEmbedding.tendsto_cocompact
  have hv : Vacuum (translateFields c monopole) :=
    (show Tendsto (fun x => ‖monopole.higgs x‖) (cocompact Space) (𝓝 1) from monopole_vacuum).comp ht
  have hs := translate_sector c monopole_sector_from_degree
  have hn (x : Space) (hx : x ≠ c) : (translateFields c monopole).higgs x ≠ 0 := by
    change higgsVector (x - c) ≠ 0
    rw [← norm_pos_iff, higgsVector_norm]
    exact (SeedCore.L5_BPSProfiles.profiles_bounds (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).1.1
  constructor
  · intro h
    exact sphereDegree_zero_of_no_zero hs.regular.2 hR.le
      (fun x hx => hn x (by rintro rfl; linarith))
  · intro h
    have hu := fluxSector_of_exterior hs.regular hs.finite hv hR.le
      (fun x hx => hn x (by rintro rfl; linarith))
    exact tendsto_nhds_unique hu.flux hs.flux

end Tests
end SeedCore.V5.B3Flux
