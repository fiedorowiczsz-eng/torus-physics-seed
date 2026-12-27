import SeedCore.V5.Optics.B5CFLPolarization
import SeedCore.V5.Optics.B5CFLExact
import SeedCore.V5.Optics.B5CFLTransfer
import SeedCore.V5.Optics.B5CFLFixed

/-!
Testy regresji. Obejmują dwa rzeczywiste kroki bez korzystania ze wzoru
na potęgę, siatkę jednowęzłową, dwa różne materiały niejednorodne i
nieparzysty torus z ostrzejszym ograniczeniem niż wzór z minimów.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

namespace Tests

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_SharpCFLAndFermatRay
open Filter Matrix

abbrev cube2 (_ : Fin 3) : ℕ := 2
abbrev cube3 (_ : Fin 3) : ℕ := 3
abbrev point (_ : Fin 3) : ℕ := 1

theorem cube2_even (a : Fin 3) : Even (cube2 a) := ⟨1, rfl⟩

/-- Jawne dwa kroki dla e=1, p=3, dt=1. Kontrola znaku oraz kolejności A,E. -/
theorem two_steps_direct :
    let P := checkerField (n := cube2)
    let step := opticalYeeStep (n := cube2) 1 (fun _ _ => 1) (fun _ _ _ => 3)
    step (P, 0) = (-P, (4 : ℝ) • P) ∧ step (step (P, 0)) = (P, (-8 : ℝ) • P) := by
  intro P step
  let M := homogeneous cube2 1 3 (by norm_num) (by norm_num)
  have hk : M.K P = (4 : ℝ) • P := by
    have hc := checker_K (e := 1) (p := 3) (by norm_num) (by norm_num) cube2_even
    rw [show (12 : ℝ) / (1 * 3) = 4 by norm_num] at hc
    exact hc
  have hs : step (P, 0) = (-P, (4 : ℝ) • P) := by
    change opticalYeeStep 1 M.ne M.np (P, 0) = _
    rw [M.step_eq]
    simp only [smul_zero, sub_zero, hk, one_smul, zero_add]
    apply Prod.ext
    · funext a x
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rfl
  refine ⟨hs, ?_⟩
  rw [hs]
  change opticalYeeStep 1 M.ne M.np (-P, (4 : ℝ) • P) = _
  rw [M.step_eq]
  simp only [map_sub, map_neg, map_smul, hk]
  apply Prod.ext <;> funext a x <;>
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Wymiary 1×1×1: wszystkie strumienie znikają i nie ma progu skończonego. -/
theorem one_site (M : Medium point) :
    M.lambdaMax = 0 ∧ ∀ dt, M.EnergyStable dt ∧ ¬M.HasJordan dt := by
  have hk : M.K M.topMode = 0 := by
    rw [M.K_zero_iff]
    intro a b x
    rw [flux, Subsingleton.elim (after a x) x, Subsingleton.elim (after b x) x]
    ring
  have h0 := M.K_topMode.symm.trans hk
  have hz : M.lambdaMax = 0 := (smul_eq_zero_iff_left M.topMode_ne_zero).mp h0
  refine ⟨hz, fun dt => ?_⟩
  have hl : dt ^ 2 * M.lambdaMax < 4 := by rw [hz]; norm_num
  exact ⟨(M.energy_stable_iff dt).mpr hl, fun hj => hl.ne ((M.hasJordan_iff_of_le hl.le).mp hj)⟩

/-- Przy tym samym kroku co w teście dwukrokowym energia na 3×3×3 jest stabilna. -/
theorem odd_cube_boundary :
    let M := homogeneous cube3 1 3 (by norm_num) (by norm_num)
    M.EnergyStable 1 ∧ ¬M.HasJordan 1 ∧ spectralRadius ℂ ((M.yee 1).baseChange ℂ) = 1 := by
  intro M
  have h := homogeneous_boundary cube3 (dt := 1) (e := 1) (p := 3)
    (by norm_num) (by norm_num) (by norm_num)
  have ho : Odd (cube3 0) := ⟨1, rfl⟩
  exact ⟨h.2.2.mpr ⟨0, ho⟩, fun hj => (Nat.not_even_iff_odd.mpr ho) (h.2.1.mp hj 0), h.1⟩

/-- Warstwowe ne i np zmieniają się w dwóch różnych kierunkach. -/
def layered : Medium cube2 where
  ne _ x := if x 0 = 0 then 1 else 2
  np _ _ x := if x 1 = 0 then 1 else 4
  edge_pos _ _ := by split <;> norm_num
  face_pos _ _ _ := by split <;> norm_num
  face_symm _ _ _ := rfl

theorem layered_nonconstant :
    layered.ne 0 0 ≠ layered.ne 0 1 ∧ layered.np 0 1 0 ≠ layered.np 0 1 1 := by
  norm_num [layered, cube2]

/-- λmax ≥ 12/8 wystarcza do wykazania wzrostu przy dt=2. -/
theorem layered_escape :
    4 < 2 ^ 2 * layered.lambdaMax ∧
    1 < spectralRadius ℂ ((layered.yee 2).baseChange ℂ) ∧
    Tendsto (fun k : ℕ =>
      stateL2 ((opticalYeeStep 2 layered.ne layered.np)^[k] (layered.growingState 2))) atTop atTop := by
  have he (a x) : layered.ne a x ≤ 2 := by unfold layered; dsimp; split <;> norm_num
  have hp (a b x) : layered.np a b x ≤ 4 := by unfold layered; dsimp; split <;> norm_num
  have hl := layered.lambdaMax_lower_even cube2_even (by norm_num) (by norm_num) he hp
  have ho : 4 < 2 ^ 2 * layered.lambdaMax := by linarith
  exact ⟨ho, (layered.yee_radius_gt_one_iff 2).mpr ho, layered.growing_escape ho⟩

/-- Niejednorodność na łączach o polaryzacji prostopadłej do pola testowego. -/
def modulated : Medium cube2 where
  ne a x := if a = 2 ∧ x 0 = 0 then 2 else 1
  np _ _ _ := 3
  edge_pos _ _ := by split <;> norm_num
  face_pos _ _ _ := by norm_num
  face_symm _ _ _ := rfl

theorem modulated_boundary :
    modulated.lambdaMax = 4 ∧ modulated.HasJordan 1 ∧
    spectralRadius ℂ ((modulated.yee 1).baseChange ℂ) = 1 ∧ ¬modulated.EnergyStable 1 := by
  have he (a x) : 1 ≤ modulated.ne a x := by unfold modulated; dsimp; split <;> norm_num
  have hp (a b x) : 3 ≤ modulated.np a b x := le_rfl
  have hc : modulated.lambdaMax = 12 / (1 * 3) := by
    rw [modulated.lambdaMax_eq_cap_iff (by norm_num) (by norm_num) he hp]
    refine ⟨checkerField, checker_ne_zero cube2, ?_, ?_, ?_⟩
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases ha : a = 2
      · simp [ha, checkerField]
      · simp [modulated, ha]
    · simp [Medium.magneticSlack, modulated]
    · have h := corner_identity (checkerField (n := cube2))
      rw [linkL2_sq, unitCurlSq, (checkerField_flux_sq_eq_twelve_mul cube2_even).1] at h
      linarith
  have h4 : modulated.lambdaMax = 4 := by rw [hc]; norm_num
  have h := modulated.critical_boundary (dt := 1) (by rw [h4]; norm_num)
  exact ⟨h4, h.1, h.2.1, h.2.2.1⟩

/-- Dwa bloki 2×2 na tym samym torusie co w teście bezpośrednim. -/
theorem multiplicity_cube2 :
    let M := homogeneous cube2 1 3 (by norm_num) (by norm_num)
    Module.finrank ℝ (Module.End.eigenspace (M.yee 1) (-1)) = 2 ∧
      (M.yee 1).charpoly.rootMultiplicity (-1) = 4 := by
  have h := homogeneous_multiplicities cube2_even (dt := 1) (e := 1) (p := 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

/-- Niejednorodny przypadek krytyczny po zejściu do obserwabli. -/
theorem measured_modulated (k : ℕ) :
    ‖(modulated.physicalStep 1 ^ k) (modulated.measured (modulated.topMode, 0))‖ ^ 2 =
      4 + 16 * (k : ℝ) ^ 2 ∧ 2 * (k : ℝ) ≤ modulated.physicalOpNorm 1 k := by
  have hc : (1 : ℝ) ^ 2 * modulated.lambdaMax = 4 := by
    rw [modulated_boundary.1]
    norm_num
  refine ⟨?_, (modulated.critical_opNorm_bounds hc k).1⟩
  rw [modulated.physical_critical_growth hc, modulated_boundary.1]
  ring

/-- Dla ujemnego kroku pozostaje zarówno dokładna norma na obserwablach,
jak też blok przy −1 i promień spektralny 1. -/
theorem reversed_boundary (k : ℕ) :
    modulated.physicalOpNorm (-1) k = Real.sqrt (1 + (k : ℝ) ^ 2) + k ∧
    spectralRadius ℂ ((modulated.physicalStep (-1)).baseChange ℂ) = 1 ∧
    (∃ J : (Fin 2 → ℝ) →ₗ[ℝ] LinearMap.range modulated.observe, Function.Injective J ∧
      ∀ v, modulated.physicalStep (-1) (J v) = J (jordanNeg *ᵥ v)) := by
  have hc : (-1 : ℝ) ^ 2 * modulated.lambdaMax = 4 := by rw [modulated_boundary.1]; norm_num
  rw [modulated.physical_radius, modulated.physical_jordan_iff]
  exact ⟨modulated.critical_opNorm_exact hc k, modulated.yee_radius_one hc.le,
    (modulated.hasJordan_iff_of_le hc.le).mpr hc⟩

/-- Na kracie jednowęzłowej każdy stan obserwowalny jest stały,
choć surowe stany mogą uciekać przy zachowaniu zerowego ładunku. -/
theorem one_site_drift (M : Medium point) :
    M.physicalStep 1 = 1 ∧
    ∃ s : State point, (∀ x, opticalGauss M.ne s.2 x = 0) ∧
      Tendsto (fun k : ℕ => stateL2 ((opticalYeeStep 1 M.ne M.np)^[k] s)) atTop atTop := by
  constructor
  · have hk (P : LinkArray point) : M.K P = 0 := by
      rw [M.K_zero_iff]
      intro a b x
      rw [flux, Subsingleton.elim (after a x) x, Subsingleton.elim (after b x) x]
      ring
    apply LinearMap.ext
    intro u
    obtain ⟨s, rfl⟩ := M.measured_surjective u
    exact (M.physical_fixed_iff one_ne_zero s).mpr ⟨hk _, hk _⟩
  · obtain ⟨P, hn, hp, hg⟩ := M.harmonic_exists
    exact ⟨(0, P), hg, M.drift_escape one_ne_zero hn hp⟩

end Tests
end SeedCore.V5.B5CFL
