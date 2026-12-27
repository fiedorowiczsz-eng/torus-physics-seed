import SeedCore.V5.Optics.B5ShapiroModes

/-!
Fala biegnąca w jednorodnej kolumnie. Kwantyzacja dotyczy tylko osi
propagacji. Częstość, faza kroku, amplituda pola i więzy wynikają z danych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants

def waveNumber (N : ℕ) (m : ℤ) : ℝ := (m : ℝ) * (2 * π / N)

variable {N : ℕ} [NeZero N]

theorem waveNumber_period (N : ℕ) [NeZero N] (m : ℤ) :
    waveNumber N m * N = (m : ℝ) * (2 * π) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold waveNumber
  field_simp

theorem periodic_iff (N : ℕ) [NeZero N] (k : ℝ) :
    (∀ φ : ℝ, cos (φ + k * N) = cos φ) ↔ ∃ m : ℤ, k = waveNumber N m := by
  constructor
  · intro h
    have hc := h 0
    rw [zero_add, cos_zero] at hc
    obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp hc
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    refine ⟨m, mul_right_cancel₀ hn ?_⟩
    rw [waveNumber_period, hm]
  · rintro ⟨m, rfl⟩ φ
    rw [waveNumber_period, Real.cos_add_int_mul_two_pi]

def carrier (k ψ : ℝ) : Row N := fun i => cos (k * (i.val : ℝ) + ψ)

theorem carrier_succ (m : ℤ) (ψ : ℝ) (i : Fin N) :
    carrier (waveNumber N m) ψ (i + 1) = carrier (waveNumber N m) (ψ + waveNumber N m) i := by
  have hi : (i + 1).val = (i.val + 1) % N := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  let q := (i.val + 1) / N
  have hc : (i.val : ℝ) + 1 = (((i.val + 1) % N : ℕ) : ℝ) + (N : ℝ) * q := by
    exact_mod_cast (Nat.mod_add_div (i.val + 1) N).symm
  have he : waveNumber N m * i.val + (ψ + waveNumber N m) =
      (waveNumber N m * ((i + 1).val : ℝ) + ψ) + ((m * (q : ℤ) : ℤ) : ℝ) * (2 * π) := by
    rw [hi]
    push_cast
    linear_combination waveNumber N m * hc + (q : ℝ) * waveNumber_period N m
  unfold carrier
  rw [he, Real.cos_add_int_mul_two_pi]

theorem carrier_pred (m : ℤ) (ψ : ℝ) (i : Fin N) :
    carrier (waveNumber N m) ψ (i - 1) = carrier (waveNumber N m) (ψ - waveNumber N m) i := by
  have h := carrier_succ m (ψ - waveNumber N m) (i - 1)
  rw [sub_add_cancel, sub_add_cancel] at h
  exact h.symm

theorem carrier_laplacian (m : ℤ) (ψ : ℝ) (i : Fin N) :
    let k := waveNumber N m
    let f : Row N := carrier k ψ
    2 * f i - f (i + 1) - f (i - 1) = (2 * sin (k / 2)) ^ 2 * f i := by
  dsimp only
  rw [carrier_succ, carrier_pred]
  let k := waveNumber N m
  let z := k * (i.val : ℝ) + ψ
  change 2 * cos z - cos (k * (i.val : ℝ) + (ψ + k)) -
    cos (k * (i.val : ℝ) + (ψ - k)) = (2 * sin (k / 2)) ^ 2 * cos z
  rw [← add_assoc, ← add_sub_assoc, Real.cos_add z, Real.cos_sub z]
  have hc : cos k = 1 - 2 * sin (k / 2) ^ 2 := by
    have hi := Real.cos_two_mul' (k / 2)
    rw [show 2 * (k / 2) = k by ring] at hi
    nlinarith [sin_sq_add_cos_sq (k / 2)]
  rw [hc]
  ring

/-- Wystarczy iloczyn aktywnych wag równy `ν²`. -/
theorem carrier_eigen {ε μ ν : ℝ} (hν : ε * μ = ν ^ 2) (m : ℤ) (ψ : ℝ) (i : Fin N) :
    rowForce (fun _ => ε) (fun _ => μ) (carrier (waveNumber N m) ψ) i =
      (omega ν (waveNumber N m)) ^ 2 * carrier (waveNumber N m) ψ i := by
  let k := waveNumber N m
  let f : Row N := carrier k ψ
  calc
    _ = (2 * f i - f (i + 1) - f (i - 1)) / (ε * μ) := by
      unfold rowForce rowCurl
      dsimp only [f, k]
      rw [div_eq_mul_inv _ (ε * μ), mul_inv]
      ring
    _ = _ := by
      dsimp only [f, k]
      rw [carrier_laplacian m ψ i, hν, omega, div_pow]
      ring

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d b : Fin 3}

/-- `φ` jest fazą czasową. Potencjał ma amplitudę jeden.
Dodatni przyrost `φ` przy `k > 0` przesuwa grzbiet ku rosnącemu indeksowi. -/
def plane (d b : Fin 3) (dt ν k φ : ℝ) : LinkArray n × LinkArray n :=
  liftState d b (fun i => cos (φ - k * (i.val : ℝ)),
    fun i => omega ν k / clockCos dt (omega ν k) * sin (φ - k * (i.val : ℝ)))

omit [∀ a, NeZero (n a)] in
theorem plane_quadrature (d b : Fin 3) (dt ν k φ : ℝ) :
    plane (n := n) d b dt ν k φ =
      quadrature dt (omega ν k) φ (liftField d b (carrier k 0)) (liftField d b (carrier k (-π / 2))) := by
  have hi (z : ℝ) : cos (z + -π / 2) = sin z := by
    rw [neg_div, ← sub_eq_add_neg, cos_sub_pi_div_two]
  apply Prod.ext <;> funext a x <;>
    by_cases ha : a = b <;>
    simp [plane, liftState, liftField, ha, quadrature, oscillation, carrier,
      hi, cos_sub, sin_sub]
  ring

theorem plane_gauss {ne : LinkArray n} {e : Row (n d)}
    (h : d ≠ b) (he : ∀ x, ne b x = e (x d)) (dt ν k φ : ℝ) :
    opticalGauss ne (plane d b dt ν k φ).1 = 0 ∧ opticalGauss ne (plane d b dt ν k φ).2 = 0 :=
  ⟨liftField_gauss h he _, liftField_gauss h he _⟩

theorem plane_nonzero (d b : Fin 3) (dt ν k : ℝ) :
    (plane (n := n) d b dt ν k 0).1 ≠ 0 := by
  intro h
  have hz := congrFun (congrFun h b) (0 : Sites n)
  simp [plane, liftState, liftField] at hz

/-- Stan po dowolnej liczbie kroków wprost dla `opticalYeeStep`.
Nie zakładamy ani wartości własnej, ani relacji dyspersji. -/
theorem plane_iter {ne : LinkArray n} {np : PlaqWeight n} {ε μ ν dt : ℝ}
    (h : d ≠ b) (hs : Stratified d b (fun _ => ε) (fun _ => μ) ne np)
    (hν : ε * μ = ν ^ 2) (m : ℤ) (ht : |dt * omega ν (waveNumber (n d) m) / 2| < 1)
    (φ : ℝ) (j : ℕ) :
    let k := waveNumber (n d) m
    (opticalYeeStep dt ne np)^[j] (plane d b dt ν k φ) =
      plane d b dt ν k (φ + j * angle dt (omega ν k)) := by
  dsimp only
  rw [plane_quadrature, plane_quadrature]
  exact row_quadrature_iter h hs _ _ (carrier_eigen hν m 0)
    (carrier_eigen hν m (-π / 2)) ht φ j

omit [∀ a, NeZero (n a)] in
/-- Oś i polaryzacja dokładnie jak w `planeCosMode` z SEED. -/
theorem plane_at_zero (m : ℤ) (dt ν : ℝ) :
    (plane (n := n) 0 1 dt ν (waveK0 n m) 0).1 = planeCosMode m := by
  funext a x
  simp [plane, liftState, liftField, planeCosMode]

theorem seed_plane_iter {ν dt : ℝ} (m : ℤ)
    (ht : |dt * (waveOmega0 n m / ν) / 2| < 1) (φ : ℝ) (j : ℕ) :
    (opticalYeeStep dt (fun _ _ => ν) (fun _ _ _ => ν))^[j]
      (plane (n := n) 0 1 dt ν (waveK0 n m) φ) =
        plane 0 1 dt ν (waveK0 n m) (φ + j * angle dt (waveOmega0 n m / ν)) := by
  exact plane_iter (n := n) (d := 0) (b := 1) (ν := ν) (by decide)
    (stratified_layers (by decide) (fun _ => ν) (fun _ => ν)) (by ring) m ht φ j

end SeedCore.V5.B5Shapiro
