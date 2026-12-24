import SeedCore.L1_Clock12_60

/-!
# SeedCore.Bridges.Book_LekcjaModulo_CircleBridge — Most B1 (`K1/K2 → K9 LekcjaModulo.Czesc1`)

Spaja obrót na okręgu `Okrag = AddCircle 1` (`j / k` obrotów) z częścią pierwszą książki
`LekcjaModulo.Czesc1` bezpośrednio z tarczą zegarową `SeedCore.L0_Seed.blochC`
i krokiem fazy `SeedCore.L1_Clock12_60.phaseStep`.

- Aktywne bramki: `0` (bezwarunkowe wynikanie w jądrze Lean).
- Gotowy do promocji do `SeedCore`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.Bridges.Book_LekcjaModulo_CircleBridge

open SeedCore

theorem rot_zero : L0_Seed.rot 0 = 1 := by
  unfold L0_Seed.rot
  apply Complex.ext <;> simp

theorem rot_add (α β : ℝ) :
    L0_Seed.rot (α + β) = L0_Seed.rot α * L0_Seed.rot β := by
  unfold L0_Seed.rot
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Real.cos_add, Real.sin_add] <;>
    ring

theorem rot_nat_mul (ω : ℝ) (n : ℕ) :
    (L0_Seed.rot ω) ^ n = L0_Seed.rot ((n : ℝ) * ω) := by
  induction n with
  | zero =>
    simp [rot_zero]
  | succ k ih =>
    have hk : (((k + 1 : ℕ) : ℝ) * ω) = (k : ℝ) * ω + ω := by
      push_cast
      ring
    rw [pow_succ, ih, ← rot_add, hk]

theorem phaseStep_pow (ω : ℝ) (n : ℕ) :
    (L1_Clock12_60.phaseStep ω) ^ n = L0_Seed.rot (2 * (n : ℝ) * ω) := by
  unfold L1_Clock12_60.phaseStep
  rw [← pow_mul, rot_nat_mul]
  congr 1
  push_cast
  ring

theorem rot_two_pi_mul_nat (m : ℕ) :
    L0_Seed.rot (2 * Real.pi * (m : ℝ)) = 1 := by
  have h2pi : L0_Seed.rot (2 * Real.pi) = 1 := by
    unfold L0_Seed.rot
    apply Complex.ext <;> simp
  induction m with
  | zero =>
    simp [rot_zero]
  | succ k ih =>
    have hk : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) = 2 * Real.pi * (k : ℝ) + 2 * Real.pi := by
      push_cast
      ring
    rw [hk, rot_add, ih, one_mul, h2pi]

/-- **Twierdzenie mostowe B1 (`LekcjaModulo.Czesc1 ↔ L1_Clock12_60 ↔ L0_Seed`):**
Podział pełnego półobrotu tarczy przez `k > 0` (`ω = π / k`) gwarantuje dokładny powrót
wskazówki `L0_Seed.blochC` po każdych `k * m` krokach operatora `L0_Seed.F`. -/
theorem lekcja_modulo_circle_return (k : ℕ) (hk : 0 < k) (m : ℕ) (u : L0_Seed.SeedPair) :
    L0_Seed.blochC ((L0_Seed.F (Real.pi / (k : ℝ)))^[k * m] u) = L0_Seed.blochC u := by
  rw [L1_Clock12_60.iterate_F_blochC, phaseStep_pow]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have harg : 2 * ((k * m : ℕ) : ℝ) * (Real.pi / (k : ℝ)) = 2 * Real.pi * (m : ℝ) := by
    push_cast
    field_simp [hk0]
  rw [harg, rot_two_pi_mul_nat, one_mul]

end SeedCore.Bridges.Book_LekcjaModulo_CircleBridge
