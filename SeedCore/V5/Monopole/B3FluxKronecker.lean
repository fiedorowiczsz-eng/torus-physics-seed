import SeedCore.V5.Monopole.B3FluxIdentity
import SeedCore.V5.Monopole.B3FluxHedgehog

/-!
# Postać kartezjańska gęstości Kroneckera

Jawna suma po dwóch indeksach ma czynnik 1/(8π). Po uwzględnieniu obu
kolejności pary indeksów dostajemy dokładnie normalizację 1/(4π) całki
w kątach. Dla monopola gęstość wektorowa poza rdzeniem wynosi x/(4π‖x‖³).
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles
open Filter Topology MeasureTheory Real

/-- Symbol w orientacji dodatniej dla uporządkowanej bazy (0,1,2). -/
def leviCivita (i j k : Fin 3) : ℝ := det3 (axis i) (axis j) (axis k)

/-- Wektor gęstości z obiema kolejnościami pary indeksów, przed normalizacją. -/
def kroneckerCurrent (n : Space → Space) (i : Fin 3) (x : Space) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k *
    det3 (n x) (axisDeriv j n x) (axisDeriv k n x)

/-- Całka znormalizowanej gęstości z normalną zewnętrzną. -/
def kroneckerCharge (n : Space → Space) (R : ℝ) : ℝ :=
  sphereCurrent (kroneckerCurrent n) R / (8 * π)

private theorem levi_sum (a : Space) (u : Fin 3 → Space) (i : Fin 3) :
    (∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k * det3 a (u j) (u k)) =
      2 * det3 a (u (cyclicNext i)) (u (cyclicPrev i)) := by
  fin_cases i <;>
    simp [Fin.sum_univ_three, leviCivita, cyclicNext, cyclicPrev, det3_coords,
      axis, EuclideanSpace.single] <;> ring

theorem kroneckerCurrent_eq (n : Space → Space) (i : Fin 3) (x : Space) :
    kroneckerCurrent n i x = 2 * degreeCurrent n i x :=
  levi_sum (n x) (fun j => axisDeriv j n x) i

theorem kroneckerCharge_eq (n : Space → Space) (R : ℝ) :
    kroneckerCharge n R = sphereCurrent (degreeCurrent n) R / (4 * π) := by
  have he (v : UnitSphere) :
      (∑ i : Fin 3, (v : Space) i * kroneckerCurrent n i (R • (v : Space))) =
        2 * ∑ i : Fin 3, (v : Space) i * degreeCurrent n i (R • (v : Space)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [kroneckerCurrent_eq, mul_left_comm]
  simp only [kroneckerCharge, sphereCurrent, he, integral_const_mul]
  field_simp
  ring

/-- Zgodność z całką kątową dla każdego przedłużenia klasy C¹ w przestrzeni. -/
theorem kroneckerCharge_degree {n : Space → Space} (hn : ContDiff ℝ 1 n) (R : ℝ) :
    kroneckerCharge n R = degree (fun θ φ => n (R • sphere θ φ)) := by
  rw [kroneckerCharge_eq, sphereCurrent_degree hn]

/-- Kierunek rzeczywistego Higgsa monopola w całej przestrzeni.
W zerze obydwa totalne wyrażenia mają wartość zero. -/
theorem monopole_unit_radial : unitHiggs monopole = fun x => ‖x‖⁻¹ • x := by
  funext x
  have hh := (coeff_bounds (sq_nonneg ‖x‖)).1.1
  simp only [unitHiggs, monopole, higgsVector, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one]

private theorem radial_derivative {x : Space} (hx : x ≠ 0) (i : Fin 3) :
    axisDeriv i (unitHiggs monopole) x =
      ‖x‖⁻¹ • axis i + axisDeriv i (fun y : Space => ‖y‖⁻¹) x • x := by
  have hd : DifferentiableAt ℝ (fun y : Space => ‖y‖⁻¹) x :=
    (differentiableAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
  have he := hd.hasFDerivAt.fun_smul (hasFDerivAt_id x)
  rw [monopole_unit_radial, axisDeriv]
  change fderiv ℝ (fun y : Space => ‖y‖⁻¹ • id y) x (axis i) = _
  rw [he.fderiv]
  rfl

private theorem det3_radial (x : Space) (i : Fin 3) (a b c : ℝ) :
    det3 (a • x) (a • axis (cyclicNext i) + b • x)
      (a • axis (cyclicPrev i) + c • x) = a ^ 3 * x i := by
  fin_cases i <;> simp [det3_coords, cyclicNext, cyclicPrev, axis, EuclideanSpace.single] <;> ring

/-- Obliczenie punktowe przy użyciu pochodnych kartezjańskich. -/
theorem monopole_kronecker_density {x : Space} (hx : x ≠ 0) (i : Fin 3) :
    kroneckerCurrent (unitHiggs monopole) i x / (8 * π) = x i / (4 * π * ‖x‖ ^ 3) := by
  rw [kroneckerCurrent_eq, degreeCurrent, radial_derivative hx, radial_derivative hx,
    monopole_unit_radial, det3_radial]
  have hn := norm_ne_zero_iff.mpr hx
  field_simp
  ring

/-- Ta sama normalizacja sprawdzona niezależnie przez całkę z wyliczonego pola
radialnego względem miary kąta bryłowego SEED na sferze. -/
theorem monopole_kronecker_charge {R : ℝ} (hR : 0 < R) :
    kroneckerCharge (unitHiggs monopole) R = 1 := by
  have he (v : UnitSphere) :
      (∑ i : Fin 3, (v : Space) i * kroneckerCurrent (unitHiggs monopole) i (R • (v : Space))) =
        2 / R ^ 2 := by
    have hr := norm_radial_unit hR.le v
    have hx : R • (v : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact hR.ne')
    have hs : ∑ i : Fin 3, (v : Space) i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, show ‖(v : Space)‖ = 1 by simp, one_pow]
    calc
      _ = ∑ i : Fin 3, (2 / R ^ 2) * (v : Space) i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        have hd := (div_eq_iff (by positivity : 8 * π ≠ 0)).mp (monopole_kronecker_density hx i)
        rw [hd, hr, PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring
      _ = _ := by rw [← Finset.mul_sum, hs, mul_one]
  simp only [kroneckerCharge, sphereCurrent, he, integral_const, smul_eq_mul, sphere_measure]
  field_simp
  ring

end SeedCore.V5.B3Flux
