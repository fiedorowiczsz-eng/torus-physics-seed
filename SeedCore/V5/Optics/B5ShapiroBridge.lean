import SeedCore.V5.Optics.B5ShapiroWave
import SeedCore.V5.Optics.B5ShapiroDelay

/-!
Powiązanie z konkretnymi nazwami i normalizacją SEED. Osiowa częstość
przestrzenna jest podpisana. Z pomiaru jednego cosinusa wynika równanie
kwadratowe, a znak i wybór gałęzi odróżniają kierunki propagacji.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Odczyt w początku układu po jednym kroku ze stojącego profilu SEED.
Działa też na brzegu i poza pasmem rzeczywistych częstości. -/
theorem seed_probe {ν : ℝ} (hν : 0 < ν) (dt : ℝ) (m : ℤ) :
    (opticalYeeStep dt (fun _ _ => ν) (fun _ _ _ => ν)
      (planeCosMode (n := n) m, 0)).1 1 0 =
      1 - dt ^ 2 * (waveOmega0 n m / ν) ^ 2 / 2 := by
  have he := planeCosMode_eigenmode (n := n) hν m 1 0
  have h0 : planeCosMode (n := n) m 1 0 = 1 := by simp [planeCosMode]
  simp only [opticalYeeStep, Pi.zero_apply, mul_zero, sub_zero, zero_add]
  rw [he, h0]
  ring

theorem seed_probe_dispersion_iff {ν : ℝ} (hν : 0 < ν) (dt θ : ℝ) (m : ℤ) :
    (opticalYeeStep dt (fun _ _ => ν) (fun _ _ _ => ν)
      (planeCosMode (n := n) m, 0)).1 1 0 = cos θ ↔
      sin (θ / 2) ^ 2 = (dt * sin (waveK0 n m / 2) / ν) ^ 2 := by
  rw [seed_probe hν, waveOmega0]
  have hc : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have hh := cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
    nlinarith [sin_sq_add_cos_sq (θ / 2)]
  rw [hc]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    linear_combination 2 * h

theorem angle_bound (a w : ℝ) : |angle a w| ≤ π := by
  obtain ⟨hl, hr⟩ := arcsin_mem_Icc (a * w / 2)
  unfold angle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Dwa niezależne warunki realizacji stałej częstości na zadanym torusie.
Pierwszy to pasmo, drugi to zgodność z okresem. -/
theorem matched_mode_iff {ν : ℝ} (hν : ν ≠ 0) (k₀ : ℝ) :
    (∃ m : ℤ, |waveK0 n m| ≤ π ∧ omega ν (waveK0 n m) = omega 1 k₀) ↔
      |ν * omega 1 k₀ / 2| ≤ 1 ∧
        ∀ φ : ℝ, cos (φ + refracted k₀ ν * (n 0 : ℝ)) = cos φ := by
  rw [periodic_iff]
  constructor
  · rintro ⟨m, hm, he⟩
    refine ⟨(refraction_exists_iff k₀ hν).mp ⟨_, he⟩, m, ?_⟩
    change angle ν (omega 1 k₀) = waveK0 n m
    symm
    apply angle_unique hm
    rw [← he, omega]
    field_simp
  · rintro ⟨hb, m, hm⟩
    change refracted k₀ ν = waveK0 n m at hm
    refine ⟨m, ?_⟩
    rw [← hm]
    exact ⟨angle_bound _ _, refracted_omega hν hb⟩

/-- W tym twierdzeniu `k₀` pochodzi z próżni, zaś mod ośrodka jest
konstruowany z warunku periodycznego. Faza czasowa jest wspólna. -/
theorem matched_plane {dt ν k₀ : ℝ} (hν : 0 < ν)
    (hx : |ν * omega 1 k₀ / 2| < 1) (ht : |dt * omega 1 k₀ / 2| < 1)
    (hp : ∀ φ : ℝ, cos (φ + refracted k₀ ν * (n 0 : ℝ)) = cos φ) :
    ∃ m : ℤ, waveK0 n m = refracted k₀ ν ∧
      (∀ j : ℕ, ∀ φ : ℝ,
        let r := (opticalYeeStep dt (fun _ _ => ν) (fun _ _ _ => ν))^[j]
          (plane (n := n) 0 1 dt ν (waveK0 n m) φ)
        r = plane 0 1 dt ν (waveK0 n m) (φ + j * angle dt (omega 1 k₀)) ∧
        opticalGauss (fun _ _ => ν) r.2 = 0) := by
  obtain ⟨m, hm⟩ := (periodic_iff _ _).mp hp
  change refracted k₀ ν = waveK0 n m at hm
  have he : waveOmega0 n m / ν = omega 1 k₀ := by
    change omega ν (waveK0 n m) = _
    rw [← hm, refracted_omega hν.ne' hx.le]
  have hb : |dt * (waveOmega0 n m / ν) / 2| < 1 := by rw [he]; exact ht
  refine ⟨m, hm.symm, fun j φ => ?_⟩
  dsimp only
  rw [seed_plane_iter m hb, he]
  exact ⟨rfl, (plane_gauss (n := n) (d := 0) (b := 1) (ne := fun _ _ => ν) (e := fun _ => ν)
    (by decide) (fun _ => rfl) _ _ _ _).2⟩

/-- Główne spięcie. Startuje od dowolnego dozwolonego próżniowego modu 3D,
wylicza obie częstości i wyprowadza oba czynniki opóźnienia.
Zmiana współczynnika optycznego oznacza tu zmienną rzeczywistą symbolu. -/
theorem seed_shapiro_bridge (m : ℤ) {dt : ℝ} (ht : dt ≠ 0)
    (hc : 0 < cos (waveK0 n m / 2)) (hb : |dt * waveOmega0 n m / 2| < 1) :
    let k := waveK0 n m
    let w := waveOmega0 n m
    let s := plane (n := n) 0 1 dt 1 k
    (s 0).1 ≠ 0 ∧
    (∀ j : ℕ, ∀ φ : ℝ,
      let r := (opticalYeeStep dt (fun _ _ => 1) (fun _ _ _ => 1))^[j] (s φ)
      r = s (φ + j * angle dt w) ∧
      opticalGauss (fun _ _ => 1) r.1 = 0 ∧ opticalGauss (fun _ _ => 1) r.2 = 0) ∧
    sin (dt * yeeOmega dt 1 k / 2) = dt * sin (k / 2) ∧
    calibrated dt (yeeOmega dt 1 k) = w ∧
    HasDerivAt (yeeOmega dt 1) (cos (k / 2) / clockCos dt w) k ∧
    (∀ ν, groupSlow k ν = latticeGroupSlownessShapiro k ν) ∧
    HasDerivAt (groupSlow k) ((cos (k / 2)) ^ 3)⁻¹ 1 ∧
    HasDerivAt (yeeGroupSlow dt k) (clockCos dt w * ((cos (k / 2)) ^ 3)⁻¹) 1 := by
  have he : omega 1 (waveK0 n m) = waveOmega0 n m := by rw [omega, div_one]; rfl
  have h : |dt * omega 1 (waveK0 n m) / 2| < 1 := by rw [he]; exact hb
  refine ⟨plane_nonzero _ _ _ _ _, ?_, ?_, ?_, ?_, groupSlow_eq _, shapiro_group_index_derivative hc, ?_⟩
  · intro j φ
    dsimp only
    have ht' : |dt * (waveOmega0 n m / 1) / 2| < 1 := by rw [div_one]; exact hb
    rw [seed_plane_iter m ht', div_one]
    exact ⟨rfl, plane_gauss (n := n) (d := 0) (b := 1) (ne := fun _ _ => 1) (e := fun _ => 1)
      (by decide) (fun _ => rfl) _ _ _ _⟩
  · simpa only [div_one] using yee_dispersion ht h.le
  · exact (calibrated_yee ht h.le).trans he
  · simpa only [div_one, he] using yeeOmega_derivative ht h
  · simpa only [he] using yee_shapiro_group_index_derivative ht hc h

end SeedCore.V5.B5Shapiro
