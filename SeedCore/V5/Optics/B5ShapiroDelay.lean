import SeedCore.V5.Optics.B5ShapiroSymbol

/-!
Powolność grupowa określona bezpośrednio przez pochodną symbolu.
W przypadku Shapiro przy zmianie współczynnika optycznego utrzymujemy
stałą częstość, a w przypadku jednorodnym SEED ustalamy liczbę falową.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.L5_DiscreteOpticalInvariants

def groupSlow (k₀ ν : ℝ) : ℝ := (deriv (omega ν) (refracted k₀ ν))⁻¹

def yeeGroupSlow (dt k₀ ν : ℝ) : ℝ := (deriv (yeeOmega dt ν) (refracted k₀ ν))⁻¹

def phaseSlow (k₀ ν : ℝ) : ℝ := refracted k₀ ν / omega 1 k₀

def yeePhaseSlow (dt k₀ ν : ℝ) : ℝ := refracted k₀ ν / yeeOmega dt 1 k₀

theorem hom_group_eq (k ν : ℝ) :
    (deriv (omega ν) k)⁻¹ = latticeGroupSlownessHom k ν := by
  rw [(omega_derivative ν k).deriv, inv_div, latticeGroupSlownessHom]

theorem groupSlow_eq (k₀ ν : ℝ) :
    groupSlow k₀ ν = latticeGroupSlownessShapiro k₀ ν := by
  rw [groupSlow, hom_group_eq, latticeGroupSlownessHom, refracted, ← clockCos,
    clockCos_eq, latticeGroupSlownessShapiro, omega]
  ring_nf

theorem groupSlow_inverse {k₀ ν : ℝ} (h : |ν * omega 1 k₀ / 2| < 1) :
    HasDerivAt (angle ν) (groupSlow k₀ ν) (omega 1 k₀) := by
  rw [groupSlow, hom_group_eq, latticeGroupSlownessHom, refracted]
  exact angle_derivative h

theorem yeeGroupSlow_eq {dt k₀ ν : ℝ} (ht : dt ≠ 0) (hν : ν ≠ 0)
    (hx : |ν * omega 1 k₀ / 2| < 1) (htime : |dt * omega 1 k₀ / 2| < 1) :
    yeeGroupSlow dt k₀ ν =
      clockCos dt (omega 1 k₀) * latticeGroupSlownessShapiro k₀ ν := by
  have hw := refracted_omega hν hx.le
  have hb : |dt * omega ν (refracted k₀ ν) / 2| < 1 := by rw [hw]; exact htime
  rw [yeeGroupSlow, (yeeOmega_derivative ht hb).deriv, hw, ← groupSlow_eq,
    groupSlow, (omega_derivative ν _).deriv, inv_div]
  exact div_eq_mul_inv _ _

/-- Przeliczenie z zegara numerycznego przywraca dokładnie powolność SEED. -/
theorem yeeGroupSlow_calibrated {dt k₀ ν : ℝ} (ht : dt ≠ 0) (hν : ν ≠ 0)
    (hx : |ν * omega 1 k₀ / 2| < 1) (htime : |dt * omega 1 k₀ / 2| < 1) :
    yeeGroupSlow dt k₀ ν / deriv (calibrated dt) (yeeOmega dt 1 k₀) =
      latticeGroupSlownessShapiro k₀ ν := by
  rw [yeeGroupSlow_eq ht hν hx htime, (calibrated_derivative _ _ ht).deriv,
    yeeOmega, mul_div_cancel₀ _ ht, ← clockCos, mul_div_cancel_left₀ _ (clockCos_pos htime).ne']

theorem hom_group_index_derivative (k₀ : ℝ) :
    HasDerivAt (fun ν => (deriv (omega ν) k₀)⁻¹) (cos (k₀ / 2))⁻¹ 1 := by
  simp_rw [hom_group_eq]
  exact latticeGroupSlownessHom_hasDerivAt_one k₀

/-- L7b wprost dla odwrotności pochodnej symbolu z kroku osiowego. -/
theorem shapiro_group_index_derivative {k₀ : ℝ} (hc : 0 < cos (k₀ / 2)) :
    HasDerivAt (groupSlow k₀) ((cos (k₀ / 2)) ^ 3)⁻¹ 1 := by
  rw [show groupSlow k₀ = latticeGroupSlownessShapiro k₀ from funext (groupSlow_eq k₀)]
  exact latticeGroupSlownessShapiro_hasDerivAt_one hc

theorem yee_shapiro_group_index_derivative {dt k₀ : ℝ} (ht : dt ≠ 0)
    (hc : 0 < cos (k₀ / 2)) (htime : |dt * omega 1 k₀ / 2| < 1) :
    HasDerivAt (yeeGroupSlow dt k₀)
      (clockCos dt (omega 1 k₀) * ((cos (k₀ / 2)) ^ 3)⁻¹) 1 := by
  refine ((latticeGroupSlownessShapiro_hasDerivAt_one hc).const_mul
    (clockCos dt (omega 1 k₀))).congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun ν : ℝ => |ν * omega 1 k₀ / 2|) 1 := by fun_prop
  filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0),
    hcont.eventually_lt continuousAt_const (spatial_band hc)] with ν hn hx
  exact yeeGroupSlow_eq ht hn hx htime

/-- Na niezerowym modzie krok o skończonym czasie daje ściśle inny czynnik. -/
theorem yee_shapiro_strict {dt k₀ : ℝ} (ht : dt ≠ 0)
    (hc : 0 < cos (k₀ / 2)) (hs : sin (k₀ / 2) ≠ 0) (htime : |dt * omega 1 k₀ / 2| < 1) :
    deriv (yeeGroupSlow dt k₀) 1 < deriv (groupSlow k₀) 1 := by
  rw [(yee_shapiro_group_index_derivative ht hc htime).deriv,
    (shapiro_group_index_derivative hc).deriv]
  have hw : omega 1 k₀ ≠ 0 := by unfold omega; positivity
  exact mul_lt_of_lt_one_left (by positivity) (clockCos_lt_one htime ht hw)

theorem refracted_index_derivative {k₀ ν : ℝ} (h : |ν * omega 1 k₀ / 2| < 1) :
    HasDerivAt (refracted k₀) (omega 1 k₀ / clockCos ν (omega 1 k₀)) ν := by
  have hf : refracted k₀ = angle (omega 1 k₀) := by
    funext t
    rw [refracted, angle, angle, mul_comm t]
  have hc : clockCos ν (omega 1 k₀) = clockCos (omega 1 k₀) ν := by
    rw [clockCos_eq, clockCos_eq, mul_comm ν]
  rw [hf, hc]
  exact angle_derivative (by rw [mul_comm]; exact h)

theorem shapiro_phase_index_derivative {k₀ : ℝ} (hc : 0 < cos (k₀ / 2))
    (hs : sin (k₀ / 2) ≠ 0) :
    HasDerivAt (phaseSlow k₀) (cos (k₀ / 2))⁻¹ 1 := by
  have hw : omega 1 k₀ ≠ 0 := by unfold omega; positivity
  refine ((refracted_index_derivative (spatial_band hc)).div_const (omega 1 k₀)).congr_deriv ?_
  rw [clockCos_vacuum hc]
  field_simp

theorem yee_shapiro_phase_index_derivative {dt k₀ : ℝ} (hc : 0 < cos (k₀ / 2)) :
    HasDerivAt (yeePhaseSlow dt k₀)
      (omega 1 k₀ / cos (k₀ / 2) / yeeOmega dt 1 k₀) 1 := by
  refine ((refracted_index_derivative (spatial_band hc)).div_const
    (yeeOmega dt 1 k₀)).congr_deriv ?_
  rw [clockCos_vacuum hc]

theorem phase_group_strict {k₀ : ℝ} (hc : 0 < cos (k₀ / 2)) (hs : sin (k₀ / 2) ≠ 0) :
    deriv (phaseSlow k₀) 1 < deriv (groupSlow k₀) 1 := by
  rw [(shapiro_phase_index_derivative hc hs).deriv, (shapiro_group_index_derivative hc).deriv]
  exact shapiro_lattice_factor_gt_hom hc hs

end SeedCore.V5.B5Shapiro
