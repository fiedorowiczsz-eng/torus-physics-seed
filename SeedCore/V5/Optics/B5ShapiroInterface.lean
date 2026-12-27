import SeedCore.V5.Optics.B5ShapiroAxis
import SeedCore.V5.Optics.B5ShapiroSymbol

/-!
Test bezpośrednio na dodatnich wagach. Na węźle zerowym profilu cosinusowego
skok wagi plakietkowej może wzbudzić pole poprzeczne już w jednym kroku.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants

abbrev fourGrid : Fin 3 → ℕ := fun _ => 4

def nodeWave : Row 4 := fun i => cos ((π / 2) * (i.val : ℝ))

def jump : Row 4 := fun i => if i = 1 then 2 else 1

theorem jump_positive (i : Fin 4) : 0 < jump i := by
  unfold jump
  split <;> norm_num

theorem nodeWave_values : nodeWave 0 = 1 ∧ nodeWave 1 = 0 ∧ nodeWave 2 = -1 := by
  have h2 : ((2 : Fin 4).val : ℝ) = 2 := by norm_num
  have h1 : ((1 : Fin 4).val : ℝ) = 1 := by norm_num
  simp only [nodeWave, Fin.val_zero, Nat.cast_zero, mul_zero, cos_zero, h1, mul_one, cos_pi_div_two,
    h2, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), cos_pi, and_self]

theorem node_mismatch (e p : Row 4) :
    rowForce e p nodeWave 1 = (e 1)⁻¹ * ((p 1)⁻¹ - (p 0)⁻¹) := by
  obtain ⟨h0, h1, h2⟩ := nodeWave_values
  simp [rowForce, rowCurl, show (1 : Fin 4) + 1 = 2 by decide, h0, h1, h2, one_div]

theorem node_not_eigen {e p : Row 4} (he : e 1 ≠ 0) (hp : p 1 ≠ p 0) :
    ¬ ∃ value : ℝ, ∀ i, rowForce e p nodeWave i = value * nodeWave i := by
  rintro ⟨value, h⟩
  have hn := h 1
  rw [node_mismatch, nodeWave_values.2.1, mul_zero] at hn
  exact mul_ne_zero (inv_ne_zero he) (sub_ne_zero.mpr (fun hh => hp (inv_injective hh))) hn

theorem nodeWave_seed :
    planeCosMode (n := fourGrid) 1 = liftField 0 1 nodeWave := by
  have hk : waveK0 fourGrid 1 = π / 2 := by
    norm_num [waveK0, fourGrid]
    ring
  funext a x
  simp only [planeCosMode, liftField, nodeWave, hk]

/-- W punkcie, gdzie amplituda startowa wynosi zero, krok wytwarza `-dt/4`. -/
theorem jump_kick (dt : ℝ) :
    let ne := layerE (n := fourGrid) 0 jump
    let np := layerP (n := fourGrid) 0 jump
    let x : Sites fourGrid := fun _ => 1
    planeCosMode 1 1 x = 0 ∧
    (opticalYeeStep dt ne np (planeCosMode 1, 0)).2 1 x = -dt / 4 := by
  have hz : (planeCosMode (n := fourGrid) 1, (0 : LinkArray fourGrid)) =
      liftState 0 1 (nodeWave, 0) := by
    apply Prod.ext
    · exact nodeWave_seed
    · funext a x
      simp [liftState, liftField]
  have hw := stratified_layers (n := fourGrid) (d := 0) (b := 1) (by decide) jump jump
  have hf : rowForce jump jump nodeWave 1 = -1 / 4 := by
    rw [node_mismatch]
    norm_num [jump]
  dsimp only
  constructor
  · rw [nodeWave_seed]
    simpa only [liftField, ite_true] using nodeWave_values.2.1
  · rw [hz, layer_step (by decide) hw]
    simp only [liftState, liftField, ite_true, rowStep, Pi.zero_apply, mul_zero,
      sub_zero, zero_add, hf]
    ring

theorem jump_no_single_mode {dt : ℝ} (hd : dt ≠ 0) :
    let ne := layerE (n := fourGrid) 0 jump
    let np := layerP (n := fourGrid) 0 jump
    ¬ ∃ c : ℝ, (opticalYeeStep dt ne np (planeCosMode 1, 0)).2 =
      fun a x => c * planeCosMode 1 a x := by
  dsimp only
  rintro ⟨c, hc⟩
  obtain ⟨h0, hk⟩ := jump_kick dt
  simp only [hc, h0, mul_zero] at hk
  exact hd (by linarith)

/-- Liczba falowa `π/3` z próżni nie ma rzeczywistego odpowiednika przy `ν=3`. -/
theorem above_band : ¬ ∃ k, omega 3 k = omega 1 (π / 3) := by
  rw [refraction_exists_iff _ (by norm_num)]
  rw [omega, show π / 3 / 2 = π / 6 by ring, sin_pi_div_six]
  norm_num

end SeedCore.V5.B5Shapiro
