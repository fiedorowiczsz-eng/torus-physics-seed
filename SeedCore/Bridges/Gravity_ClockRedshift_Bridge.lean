import SeedCore.L0_Seed

/-!
# SeedCore.Bridges.Gravity_ClockRedshift_Bridge — Most B2 (`K1_Seed ↔ K7_ClockAndQuantumGravity`)

Łączy wykładniczy czynnik tempa zegara `tempoZegara(φ) = exp(-φ)` oraz metrykę izotropową
`radialA`, `radialB` z `TorusPhysics.QuantumGravity.RadialBoundary` bezpośrednio z zegarem
kwadraturowym Ziarna `SeedCore.L0_Seed.Q`.

- Aktywne bramki: `0` (twierdzenia bezwarunkowe).
- Gotowy do promocji do `SeedCore`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.Bridges.Gravity_ClockRedshift_Bridge

open SeedCore

/-- Wykładniczy czynnik spowolnienia tempa zegara w potencjale grawitacyjnym `φ = M / r`. -/
def clockTempo (φ : ℝ) : ℝ :=
  Real.exp (-φ)

/-- Współczynnik czasowy metryki izotropowej `A(M, r) = (tempoZegara(M/r))² = exp(-2M/r)`. -/
def radialA (M r : ℝ) : ℝ :=
  (clockTempo (M / r)) ^ 2

/-- Współczynnik radialny `B(M, r) = 1 / A(M, r)`. -/
def radialB (M r : ℝ) : ℝ :=
  1 / radialA M r

/-- Lokalny krok ewolucji Ziarna przeskalowany o tempo zegara grawitacyjnego. -/
def redshiftedSeedStep (M r ω₀ : ℝ) (u : L0_Seed.SeedPair) : L0_Seed.SeedPair :=
  L0_Seed.Q (clockTempo (M / r) * ω₀) u

theorem isotropic_metric_reciprocity (M r : ℝ) :
    radialA M r * radialB M r = 1 := by
  unfold radialB
  have hpos : 0 < radialA M r := by
    unfold radialA clockTempo
    positivity
  rw [one_div, mul_inv_cancel₀ hpos.ne']

/-- **Twierdzenie mostowe B2 (`K7 QuantumGravity ↔ L0_Seed`):**
Przesunięcie ku czerwieni (lokalna dylatacja kroku zegara `clockTempo`) zachowuje dokładnie
kanoniczny klin spinorowy `L0_Seed.canonicalWedge`. -/
theorem redshifted_clock_preserves_seed_wedge (M r ω₀ : ℝ) (u v : L0_Seed.SeedPair) :
    L0_Seed.canonicalWedge (redshiftedSeedStep M r ω₀ u) (redshiftedSeedStep M r ω₀ v) =
      L0_Seed.canonicalWedge u v :=
  L0_Seed.Q_preserves_wedge _ u v

theorem redshifted_clock_preserves_seed_normSq (M r ω₀ : ℝ) (u : L0_Seed.SeedPair) :
    L0_Seed.normSq (redshiftedSeedStep M r ω₀ u) = L0_Seed.normSq u :=
  L0_Seed.Q_preserves_normSq _ u

theorem redshifted_ticks_additive (M r ω₁ ω₂ : ℝ) (u : L0_Seed.SeedPair) :
    redshiftedSeedStep M r (ω₁ + ω₂) u =
      redshiftedSeedStep M r ω₁ (redshiftedSeedStep M r ω₂ u) := by
  unfold redshiftedSeedStep
  rw [mul_add, L0_Seed.Q_add]

end SeedCore.Bridges.Gravity_ClockRedshift_Bridge
