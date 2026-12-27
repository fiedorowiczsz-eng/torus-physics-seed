import SeedCore.V5.Charge.ChargeCBonds
import SeedCore.V5.Charge.ChargeCCanonical

/-!
# Zakaz faz związanych z ramą Higgsa z samej energii skoków

Ustalamy dowolną konfigurację Higgsa. Przy zmianie łączy porównujemy
ten sam zbiór przekształceń materii, mogący zależeć od ustalonego
Higgsa i od węzła. Nie wymagamy prawa grupowego, ciągłości, jawnej
liniowości ani komutowania z SU(2). Zachowanie całego iloczynu JR
na parach wektorów i odwracalność są warunkami na włóknie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ} {a : Fin 3}
variable {Φ : Sites n → Mat2} {F : Sites n → IsoSpinor → IsoSpinor}

/-- Trzy różnice energii dla przeciwnych łączy na jednej osi przestrzennej. -/
def ThreeGaps (r : ℝ) (a : Fin 3) (F : Sites n → IsoSpinor → IsoSpinor) : Prop :=
  ∀ M : Mat2, TestAxis M → ∀ Ψ : DoubletField n,
    bondEnergy r a M (fun x => F x (Ψ x)) = bondEnergy r a M Ψ

theorem ThreeGaps.colour (h : ThreeGaps r a F) (ho : ∀ x, Function.Surjective (F x))
    (hu : ∀ x X Z, jrInner (F x X) (F x Z) = jrInner X Z)
    (x : Sites n) : ColourEquivariant (F x) := by
  choose S hs using fun y => (linear_of_unitary (ho y) (hu y)).exists
  have hS (y : Sites n) : (S y : IsoSpinor → IsoSpinor) = F y := funext (hs y)
  rw [← hS x]
  apply bonds_colour (r := r) (a := a)
  intro M hm X
  have ho' (z : Sites n) : Function.Surjective (S z) := by rw [hS]; exact ho z
  have hu' (z : Sites n) (V W : IsoSpinor) : jrInner (S z V) (S z W) = jrInner V W := by
    rw [hs,hs,hu]
  have he (Ψ : DoubletField n) :
      bondEnergy r a M (fun z => S z (Ψ z)) = bondEnergy r a M Ψ := by
    simp only [hs,h M hm]
  exact congrFun (fibre_gradient ho' hu' (bond_rate r a M) he (fun _ => X)) x

/-- Niezmienniczość przy danym Φ dla sześciu pól łączy. Wystarczy
testować stały parametr czynnika addytywnego, lecz wszystkie spinory. -/
def SixEnergies (m r g : ℝ) (a : Fin 3) (Φ : Sites n → Mat2)
    (F : Sites n → IsoSpinor → IsoSpinor) : Prop :=
  ∀ M : Mat2, SixLinks M → ∀ Ψ : DoubletField n,
    jrEnergy m r g (probeLink n a M) Φ (fun x => F x (Ψ x)) =
      jrEnergy m r g (probeLink n a M) Φ Ψ

/-- Można dodać dowolny składnik zależny od spinora, ale niezależny od
próbnego łącza, a także dowolną stałą dla każdego pola łączy z osobna. -/
theorem offset_energy_gaps {V : DoubletField n → ℝ} {C : Mat2 → ℝ}
    (h : ∀ M : Mat2, SixLinks M → ∀ Ψ : DoubletField n,
      jrEnergy m r g (probeLink n a M) Φ (fun x => F x (Ψ x)) +
        V (fun x => F x (Ψ x)) + C M = jrEnergy m r g (probeLink n a M) Φ Ψ + V Ψ + C M) :
    ThreeGaps r a F := by
  intro M hm Ψ
  have hn : SixLinks (-M) := Or.inr (by rw [neg_neg]; exact hm)
  rw [← energy_gap m r g a M Φ, ← energy_gap m r g a M Φ]
  linear_combination h M (Or.inl hm) Ψ - h (-M) hn Ψ

theorem SixEnergies.gaps (h : SixEnergies m r g a Φ F) : ThreeGaps r a F := by
  intro M hm Ψ
  have hn : SixLinks (-M) := Or.inr (by rw [neg_neg]; exact hm)
  rw [← energy_gap m r g a M Φ, ← energy_gap m r g a M Φ, h M (Or.inl hm),h (-M) hn]

theorem SixEnergies.colour (h : SixEnergies m r g a Φ F) (ho : ∀ x, Function.Surjective (F x))
    (hu : ∀ x X Z, jrInner (F x X) (F x Z) = jrInner X Z)
    (x : Sites n) : ColourEquivariant (F x) :=
  ThreeGaps.colour (SixEnergies.gaps h) ho hu x

/-- Przeciwne fazy na całych P,D są niemożliwe także przy ustalonym
Higgsie i dowolnym doborze ramy w jednym wyróżnionym węźle. -/
theorem energy_forbids_split {R : ℝ → Sites n → IsoSpinor → IsoSpinor}
    (he : ∀ t, ThreeGaps r a (R t))
    (ho : ∀ t x, Function.Surjective (R t x))
    (hu : ∀ t x X Z, jrInner (R t x X) (R t x Z) = jrInner X Z)
    (x : Sites n) {u : SeedPair} (hu' : normSq u = 1)
    {q : ℝ} (hs : ∀ t P D, R t x (mix u P D) =
      mix u (fourierPhase (-q*t) • P) (fourierPhase (q*t) • D)) : q = 0 :=
  no_opposite_action (T := fun t => R t x)
    (fun t => ThreeGaps.colour (he t) (ho t) (hu t) x) hu' hs

end SeedCore.V5.ChargeC
