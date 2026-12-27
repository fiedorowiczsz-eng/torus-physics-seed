import SeedCore.V5.Optics.B5ShapiroRigidity
import SeedCore.V5.Optics.B5ShapiroInterior

/-!
Test dwóch kroków bez hipotezy o równaniu własnym. Dla niezdegenerowanej
fali na torusie już dwa odczyty (A,E) rozstrzygają, czy wagi aktywnej
polaryzacji są stałe i mają iloczyn zgodny ze współczynnikiem fali.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice

variable {N : ℕ} [NeZero N] {dt ν k w : ℝ}

theorem angle_sin_ne_zero (hd : dt ≠ 0) (hw : w ≠ 0) (ht : |dt * w / 2| < 1) :
    sin (angle dt w) ≠ 0 := by
  have ha := sin_two_mul (angle dt w / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), angle_dispersion ht.le, ← clockCos] at ha
  have hc := clockCos_pos ht
  rw [ha]
  positivity

def axisData (dt ν k φ : ℝ) : Row N × Row N :=
  (fun i => cos (φ - k * (i.val : ℝ)),
   fun i => omega ν k / clockCos dt (omega ν k) * sin (φ - k * (i.val : ℝ)))

omit [NeZero N] in
theorem plane_half (ht : |dt * omega ν k / 2| < 1) (φ : ℝ) :
    let s := axisData (N := N) dt ν k φ
    (fun i => s.1 i - dt / 2 * s.2 i) =
      fun i => (clockCos dt (omega ν k))⁻¹ *
        carrier k (-(φ + angle dt (omega ν k) / 2)) i := by
  intro s
  funext i
  have hc := (clockCos_pos ht).ne'
  let x := φ - k * (i.val : ℝ)
  let θ := angle dt (omega ν k)
  have he : k * (i.val : ℝ) + -(φ + θ / 2) = -(x + θ / 2) := by unfold x; ring
  change cos x - dt / 2 * (omega ν k / clockCos dt (omega ν k) * sin x) =
    (clockCos dt (omega ν k))⁻¹ * cos (k * (i.val : ℝ) + -(φ + θ / 2))
  rw [he, cos_neg, cos_add]
  unfold θ
  rw [angle_dispersion ht.le, ← clockCos, mul_sub, mul_left_comm _ (cos x), inv_mul_cancel₀ hc]
  ring

theorem rowForce_mul (e p f : Row N) (a : ℝ) (i : Fin N) :
    rowForce e p (fun r => a * f r) i = a * rowForce e p f i := by
  simpa using rowForce_linear e p f f a 0 i

private theorem same_kick {e p g q : Row N} {s : Row N × Row N} (hd : dt ≠ 0)
    (he : rowStep dt e p s = rowStep dt g q s) (i : Fin N) :
    let f := fun r => s.1 r - dt / 2 * s.2 r
    rowForce e p f i = rowForce g q f i := by
  have h := congrFun (congrArg Prod.snd he) i
  simp only [rowStep] at h
  exact mul_left_cancel₀ hd (add_left_cancel h)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d b : Fin 3}
    {e p : Row (n d)} {ne : LinkArray n} {np : PlaqWeight n} {m : ℤ}

theorem plane_step_identifies (h : d ≠ b) (hs : Stratified d b e p ne np)
    (hd : dt ≠ 0) (ht : |dt * omega ν (waveNumber (n d) m) / 2| < 1) (φ : ℝ)
    (hstep : let z := waveNumber (n d) m
      opticalYeeStep dt ne np (plane d b dt ν z φ) =
        plane d b dt ν z (φ + angle dt (omega ν z))) :
    let z := waveNumber (n d) m
    let f : Row (n d) := carrier z (-(φ + angle dt (omega ν z) / 2))
    ∀ i, rowForce e p f i = omega ν z ^ 2 * f i := by
  intro z f i
  have hv := stratified_layers (n := n) (d := d) (b := b) h (fun _ => ν) (fun _ => ν)
  have hb := plane_iter (ν := ν) h hv (by ring) m ht φ 1
  simp only [Function.iterate_one, Nat.cast_one, one_mul] at hb
  have he : rowStep dt e p (axisData dt ν z φ) =
      rowStep dt (fun _ => ν) (fun _ => ν) (axisData dt ν z φ) := by
    apply liftState_injective d b
    rw [← layer_step h hs, ← layer_step h hv]
    exact hstep.trans hb.symm
  have hx := same_kick hd he i
  dsimp only at hx
  have hh := plane_half (N := n d) ht φ
  rw [hh, rowForce_mul, rowForce_mul, carrier_eigen (ν := ν) (by ring)] at hx
  exact mul_left_cancel₀ (inv_ne_zero (clockCos_pos ht).ne') hx

/-- Dwa kolejne kroki z jednego stanu początkowego. Nie zakładamy
przebiegu dla innych faz, dowolnej liczby kroków ani jednorodności. -/
theorem two_steps_iff_uniform (h : d ≠ b) (hs : Stratified d b e p ne np)
    (he : ∀ i, e i ≠ 0) (hp : ∀ i, p i ≠ 0) (hn : ν ≠ 0) (hd : dt ≠ 0)
    (hk : sin (waveNumber (n d) m) ≠ 0)
    (ht : |dt * omega ν (waveNumber (n d) m) / 2| < 1) (φ : ℝ) :
    let z := waveNumber (n d) m
    let θ := angle dt (omega ν z)
    let S := plane (n := n) d b dt ν z
    let F := opticalYeeStep dt ne np
    (F (S φ) = S (φ + θ) ∧ F (F (S φ)) = S (φ + θ + θ)) ↔
      (∀ i, e i = e 0) ∧ (∀ i, p i = p 0) ∧ e 0 * p 0 = ν ^ 2 := by
  intro z θ S F
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h₁] at h₂
    have hw : omega ν (waveNumber (n d) m) ≠ 0 := by
      have hh := nonzero_half hk
      unfold omega
      positivity
    have hθ := angle_sin_ne_zero hd hw ht
    have hf := plane_step_identifies h hs hd ht φ h₁
    have hg := plane_step_identifies h hs hd ht (φ + θ) h₂
    have heq : -(φ + θ + angle dt (omega ν (waveNumber (n d) m)) / 2) =
        -(φ + angle dt (omega ν (waveNumber (n d) m)) / 2) - θ := by ring
    dsimp only at hg
    rw [heq] at hg
    exact two_carriers_uniform he hp hk hθ hf hg
  · rintro ⟨he', hp', hν⟩
    have hu : Stratified d b (fun _ => e 0) (fun _ => p 0) ne np :=
      ⟨fun x => (hs.electric x).trans (he' _), fun x => (hs.magnetic x).trans (hp' _), hs.transverse⟩
    have step (ψ : ℝ) : F (S ψ) = S (ψ + θ) := by
      simpa only [Function.iterate_one, Nat.cast_one, one_mul] using plane_iter h hu hν m ht ψ 1
    exact ⟨step φ, by rw [step, step]⟩

/-- Mod zerowy nie rozróżnia ośrodków. Ma stały potencjał i zerowe pole. -/
theorem stationary_zero_mode (h : d ≠ b) (hs : Stratified d b e p ne np)
    (dt ν φ : ℝ) (j : ℕ) :
    (opticalYeeStep dt ne np)^[j] (plane d b dt ν 0 φ) = plane d b dt ν 0 φ := by
  have he (ψ : ℝ) (i : Fin (n d)) :
      rowForce e p (carrier 0 ψ) i = (0 : ℝ) ^ 2 * carrier 0 ψ i := by
    simp [rowForce, rowCurl, carrier]
  have hw : omega ν 0 = 0 := by simp [omega]
  rw [plane_quadrature, hw, row_quadrature_iter h hs _ _ (he 0) (he (-π / 2)) (by simp)]
  simp [angle]

/-- Dla liczby falowej Nyquista wystarczy szczególna kombinacja trzech
wag. Nie musi to być ośrodek jednorodny. -/
theorem nyquist_plane_iter (h : d ≠ b) (hs : Stratified d b e p ne np)
    (hm : waveNumber (n d) m = π)
    (hw : ∀ i, (e i)⁻¹ * ((p i)⁻¹ + (p (i - 1))⁻¹) * 2 = omega ν π ^ 2)
    (ht : |dt * omega ν π / 2| < 1) (φ : ℝ) (j : ℕ) :
    (opticalYeeStep dt ne np)^[j] (plane d b dt ν π φ) =
      plane d b dt ν π (φ + j * angle dt (omega ν π)) := by
  have he (ψ : ℝ) (i : Fin (n d)) :
      rowForce e p (carrier π ψ) i = omega ν π ^ 2 * carrier π ψ i := by
    have hh := carrier_force e p m ψ i
    dsimp only at hh
    rw [hm, sin_pi, cos_pi, show (1 : ℝ) - -1 = 2 by norm_num, hw i] at hh
    simpa only [carrier, mul_zero, zero_mul, add_zero] using hh
  rw [plane_quadrature, plane_quadrature]
  exact row_quadrature_iter h hs _ _ (he 0) (he (-π / 2)) ht φ j

end SeedCore.V5.B5Shapiro
