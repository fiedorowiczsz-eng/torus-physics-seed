import SeedCore.V5.Optics.B5ShapiroWave

/-!
Test jednorodności na podstawie dwóch niezależnych przesunięć fazowych
tego samego profilu. Dla modów o `sin k ≠ 0` warunki na wagi wynikają
z równań własnych. Mody zerowy i Nyquista mogą tracić tę własność.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open scoped Fin.CommRing

variable {N : ℕ} [NeZero N] {e p : Row N}

/-- Składowa sinusowa odpowiedzi na cosinus wykrywa skok wagi magnetycznej. -/
theorem carrier_force (e p : Row N) (m : ℤ) (ψ : ℝ) (i : Fin N) :
    let k := waveNumber N m
    let x := k * (i.val : ℝ) + ψ
    rowForce e p (carrier k ψ) i =
      (e i)⁻¹ * ((p i)⁻¹ + (p (i - 1))⁻¹) * (1 - cos k) * cos x +
      (e i)⁻¹ * ((p i)⁻¹ - (p (i - 1))⁻¹) * sin k * sin x := by
  dsimp only
  rw [rowForce, rowCurl, carrier_succ, carrier_pred]
  let k := waveNumber N m
  let x := k * (i.val : ℝ) + ψ
  have hp : carrier (waveNumber N m) (ψ + waveNumber N m) i = cos (x + k) := by
    unfold carrier x k
    rw [add_assoc]
  have hm : carrier (waveNumber N m) (ψ - waveNumber N m) i = cos (x - k) := by
    unfold carrier x k
    rw [add_sub_assoc]
  rw [hp, hm, cos_add x, cos_sub x]
  dsimp only [carrier, x, k]
  ring

private theorem two_samples (x θ u v : ℝ) (hθ : sin θ ≠ 0)
    (h₁ : u * cos x + v * sin x = 0)
    (h₂ : u * cos (x - θ) + v * sin (x - θ) = 0) : u = 0 ∧ v = 0 := by
  have hd : sin x * cos (x - θ) - cos x * sin (x - θ) = sin θ := by
    rw [← sin_sub, sub_sub_cancel]
  constructor
  · apply mul_right_cancel₀ hθ
    rw [← hd]
    linear_combination sin x * h₂ - sin (x - θ) * h₁
  · apply mul_right_cancel₀ hθ
    rw [← hd]
    linear_combination cos (x - θ) * h₁ - cos x * h₂

theorem nonzero_half {k : ℝ} (hk : sin k ≠ 0) : sin (k / 2) ≠ 0 := by
  intro hz
  have h := sin_two_mul (k / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), hz, mul_zero, zero_mul] at h
  exact hk h

private theorem weight_test {a b c k ν : ℝ} (ha : a ≠ 0) (hk : sin k ≠ 0)
    (hu : a⁻¹ * (b⁻¹ + c⁻¹) * (1 - cos k) - omega ν k ^ 2 = 0)
    (hv : a⁻¹ * (b⁻¹ - c⁻¹) * sin k = 0) :
    b = c ∧ a * b = ν ^ 2 := by
  have hbc : b = c :=
    inv_injective (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hk)).resolve_left
      (inv_ne_zero ha)))
  have hc : 1 - cos k ≠ 0 := by
    intro hz
    have hh := sin_sq_add_cos_sq k
    rw [← sub_eq_zero.mp hz] at hh
    nlinarith [sq_pos_of_ne_zero hk]
  have hw : omega ν k ^ 2 = 2 * (1 - cos k) / ν ^ 2 := by
    rw [omega, div_pow]
    congr 1
    have hh := cos_two_mul (k / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
    nlinarith [sin_sq_add_cos_sq (k / 2)]
  rw [← hbc, hw] at hu
  refine ⟨hbc, inv_injective ?_⟩
  apply mul_right_cancel₀ (mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) hc)
  rw [mul_inv]
  linear_combination hu

/-- Dwie kwadratury wykrywają stałość obu aktywnych wag na całym torusie.
Same wagi mogą być różne, ustalony jest ich iloczyn. -/
theorem two_carriers_uniform (he : ∀ i, e i ≠ 0) (hp : ∀ i, p i ≠ 0)
    {m : ℤ} {ν ψ θ : ℝ} (hk : sin (waveNumber N m) ≠ 0) (hθ : sin θ ≠ 0)
    (hf : ∀ i, rowForce e p (carrier (waveNumber N m) ψ) i =
      omega ν (waveNumber N m) ^ 2 * carrier (waveNumber N m) ψ i)
    (hg : ∀ i, rowForce e p (carrier (waveNumber N m) (ψ - θ)) i =
      omega ν (waveNumber N m) ^ 2 * carrier (waveNumber N m) (ψ - θ) i) :
    (∀ i, e i = e 0) ∧ (∀ i, p i = p 0) ∧ e 0 * p 0 = ν ^ 2 := by
  let k := waveNumber N m
  have hw (i : Fin N) : p i = p (i - 1) ∧ e i * p i = ν ^ 2 := by
    let x := k * (i.val : ℝ) + ψ
    let u := (e i)⁻¹ * ((p i)⁻¹ + (p (i - 1))⁻¹) * (1 - cos k) - omega ν k ^ 2
    let v := (e i)⁻¹ * ((p i)⁻¹ - (p (i - 1))⁻¹) * sin k
    have h₁ := hf i
    have h₂ := hg i
    rw [carrier_force, carrier] at h₁ h₂
    rw [← add_sub_assoc] at h₂
    have hx : u * cos x + v * sin x = 0 := by
      unfold u v x k
      linear_combination h₁
    have hy : u * cos (x - θ) + v * sin (x - θ) = 0 := by
      unfold u v x k
      linear_combination h₂
    obtain ⟨hu, hv⟩ := two_samples x θ u v hθ hx hy
    exact weight_test (he i) hk hu hv
  have hp' (i : Fin N) : p i = p 0 := by
    have hnat (j : ℕ) : p (j : Fin N) = p 0 := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.cast_succ, (hw _).1, add_sub_cancel_right, ih]
    simpa using hnat i.val
  refine ⟨fun i => ?_, hp', (hw 0).2⟩
  apply mul_right_cancel₀ (hp 0)
  rw [(hw 0).2, ← hp' i, (hw i).2]

end SeedCore.V5.B5Shapiro
