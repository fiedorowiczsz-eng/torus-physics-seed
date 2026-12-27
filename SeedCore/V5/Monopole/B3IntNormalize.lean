import SeedCore.V5.Monopole.B3IntDifferential

/-!
# Kierunek niezerowego pola

Pochodna długości wpływa na pochodną kierunku przez składnik równoległy
do pola. W iloczynie mieszanym oba takie składniki znikają. Pozostaje
czynnik 1 / ‖Φ‖³ przy wyznaczniku pola przed normalizacją.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Real

def direction (x : Space) : Space := ‖x‖⁻¹ • x

theorem direction_unit {x : Space} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem direction_smooth {f : Plane → Space} (h : ContDiff ℝ 2 f) (hn : ∀ p, f p ≠ 0) :
    ContDiff ℝ 2 (fun p => direction (f p)) :=
  ((h.norm ℝ hn).inv (fun p => norm_ne_zero_iff.mpr (hn p))).smul h

theorem direction_deriv {f : ℝ → Space} {t : ℝ} {u : Space}
    (h : HasDerivAt f u t) (hn : f t ≠ 0) :
    ∃ r : ℝ, deriv (fun s => direction (f s)) t = ‖f t‖⁻¹ • u + r • f t := by
  have hd : DifferentiableAt ℝ (fun s => ‖f s‖⁻¹) t :=
    (h.differentiableAt.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)
  exact ⟨_, (hd.hasDerivAt.smul h).deriv⟩

theorem det3_scaled (x u v : Space) (r s t : ℝ) :
    det3 (r • x) (r • u + s • x) (r • v + t • x) = r ^ 3 * det3 x u v := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Punktowy wzór dla wyznacznika po normalizacji. -/
theorem density_direction {f : Plane → Space} (h : ContDiff ℝ 2 f)
    (p : Plane) (hp : f p ≠ 0) :
    density (fun q => direction (f q)) p = density f p / ‖f p‖ ^ 3 := by
  obtain ⟨s, hs⟩ := direction_deriv (theta_deriv h p.1 p.2) hp
  obtain ⟨t, ht⟩ := direction_deriv (phi_deriv h p.1 p.2) hp
  rw [density_fderiv h, density, hs, ht]
  unfold direction
  rw [det3_scaled, inv_pow, div_eq_mul_inv, mul_comm]

def weightedDegree (f : Plane → Space) : ℝ :=
  (1 / (4 * π)) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
    density f (θ, φ) / ‖f (θ, φ)‖ ^ 3)

theorem weightedDegree_eq {f : Plane → Space} (h : ContDiff ℝ 2 f)
    (hn : ∀ p, f p ≠ 0) :
    weightedDegree f = angularDegree (fun p => direction (f p)) := by
  unfold weightedDegree angularDegree area
  simp_rw [fun p => density_direction h p (hn p)]

/-- Parametryzacja ograniczenia do sfery promienia R. -/
def onRadius (R : ℝ) (F : Space → Space) (p : Plane) : Space :=
  F (R • spherical p.1 p.2)

theorem radius_norm {R : ℝ} (hR : 0 < R) (p : Plane) :
    ‖R • spherical p.1 p.2‖ = R := by
  rw [norm_smul, Real.norm_of_nonneg hR.le, spherical_norm, mul_one]

theorem onRadius_smooth {R : ℝ} {F : Space → Space} (hR : 0 < R)
    (h : ContDiffOn ℝ 2 F (Metric.sphere (0 : Space) R)) :
    ContDiff ℝ 2 (onRadius R F) := by
  have hs : ContDiff ℝ 2 (fun p : Plane => R • spherical p.1 p.2) :=
    (contDiff_const (c := R)).smul spherical_smooth
  have hm (p : Plane) : R • spherical p.1 p.2 ∈ Metric.sphere (0 : Space) R := by
    rw [Metric.mem_sphere, dist_zero_right, radius_norm hR p]
  exact h.comp_contDiff hs hm

end SeedCore.V5.B3Int
