import SeedCore.L0_Seed

/-!
# SeedCore.Bridges.Hilbert_PauliQubit_Bridge — Most B2 (`K1_Seed ↔ K5_Hilbert / Pauli / FCC`)

Łączy skończenie wymiarową reprezentację macierzowo-hilbertowską (`Fin 2 → ℂ`, `MacierzC 2`
z `MatrixHilbertAndTsirelson` / `PauliSymplectic`) bezpośrednio z kanonicznym Ziarnem `L0_Seed`.

- Aktywne bramki: `0` (twierdzenia bezwarunkowe).
- Gotowy do promocji do `SeedCore`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.Bridges.Hilbert_PauliQubit_Bridge

open SeedCore

/-- Zanurzenie pary Ziarna w wektor stanu kubitu `ℂ²` (`Fin 2 → ℂ`). -/
def pairToKet (u : L0_Seed.SeedPair) : Fin 2 → ℂ :=
  fun i => if i = 0 then u.1 else u.2

/-- Odczyt pary Ziarna z wektora `Fin 2 → ℂ`. -/
def ketToPair (ψ : Fin 2 → ℂ) : L0_Seed.SeedPair :=
  (ψ 0, ψ 1)

/-- Działanie macierzy `2 × 2` (`MacierzC 2`) na wektorze stanu `ℂ²`. -/
def matAct2 (A : Fin 2 → Fin 2 → ℂ) (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => A i 0 * ψ 0 + A i 1 * ψ 1

/-- Macierz Pauliego `σ_x` w reprezentacji `MacierzC 2`. -/
def pauliXMat : Fin 2 → Fin 2 → ℂ :=
  fun i j => if i = j then 0 else 1

/-- Macierz unitarna obrotu kwadraturowego odpowiadająca krokowi `L0_Seed.Q ω`. -/
def unitaryQMat (ω : ℝ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => if i = j then (Real.cos ω : ℂ) else Complex.I * (Real.sin ω : ℂ)

/-- Działanie macierzy `unitaryQMat ω` na wektorze `pairToKet u` jest identyczne z `L0_Seed.Q ω u`. -/
theorem unitaryQMat_acts_as_seed_Q (ω : ℝ) (u : L0_Seed.SeedPair) :
    ketToPair (matAct2 (unitaryQMat ω) (pairToKet u)) = L0_Seed.Q ω u := by
  unfold ketToPair matAct2 unitaryQMat pairToKet L0_Seed.Q
  refine Prod.ext ?_ ?_ <;> simp

/-- Wartość oczekiwana operatora `σ_x` w stanie `pairToKet u` równa się dokładnie osi `L0_Seed.blochX u`. -/
theorem pauliX_expectation_eq_seed_blochX (u : L0_Seed.SeedPair) :
    (star (pairToKet u 0) * matAct2 pauliXMat (pairToKet u) 0 +
      star (pairToKet u 1) * matAct2 pauliXMat (pairToKet u) 1).re = L0_Seed.blochX u := by
  unfold matAct2 pauliXMat pairToKet L0_Seed.blochX
  simp [Complex.add_re, Complex.mul_re]
  ring

/-- **Twierdzenie mostowe B2 (`K5 Hilbert/Pauli ↔ L0_Seed`):**
Reprezentacja macierzowa `unitaryQMat ω` w `ℂ²` zachowuje kanoniczny klin `L0_Seed.canonicalWedge`. -/
theorem unitaryQMat_preserves_seed_wedge (ω : ℝ) (u v : L0_Seed.SeedPair) :
    L0_Seed.canonicalWedge
      (ketToPair (matAct2 (unitaryQMat ω) (pairToKet u)))
      (ketToPair (matAct2 (unitaryQMat ω) (pairToKet v))) =
      L0_Seed.canonicalWedge u v := by
  rw [unitaryQMat_acts_as_seed_Q, unitaryQMat_acts_as_seed_Q]
  exact L0_Seed.Q_preserves_wedge ω u v

end SeedCore.Bridges.Hilbert_PauliQubit_Bridge
