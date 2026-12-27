import SeedCore.L5_CoulombAndGreen
import SeedCore.L5_TransverseMaxwellAndOpticsImpact

/-! # B8.1. Odwrotność dodatniego laplasjanu SEED na torusie prostokątnym

Analiza Fouriera SEED nie zawiera czynnika objętości. W syntezie dzielimy
przez liczbę węzłów. W operatorze `lap` nie ma jeszcze czynnika h⁻².
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Rozmiar grupy dualnej jest liczbą węzłów. -/
theorem card_modes (d : Fin 3 → ℕ) [∀ a, NeZero (d a)] :
    Fintype.card (Mode d) = Fintype.card (Sites d) := by
  simp [Mode, Sites, Fintype.card_pi, ZMod.card]

theorem card_cube (N : ℕ) [NeZero N] : Fintype.card (Sites (cube N)) = N ^ 3 := by
  simp [Sites, cube, Fintype.card_pi]

theorem mean_coefficient (f : ScalarField n) :
    coefficient 0 f = ((∑ x, f x : ℝ) : ℂ) := by
  simp [coefficient, index, planeWave, modePhase]

/-- Brak ładunku całkowitego jest konieczny i wystarczający. -/
theorem green_solves_iff (f : ScalarField n) :
    lap (lapGreen f) = f ↔ ∑ x, f x = 0 := by
  constructor
  · intro h
    exact (lap_solvable_iff_zero_mean f).mp ⟨lapGreen f, sum_lapGreen f, h⟩
  · exact lap_lapGreen

/-- Na danych nieneutralnych L5 zwraca całe pole zerowe. -/
theorem green_off_domain (f : ScalarField n) (hf : ∑ x, f x ≠ 0) : lapGreen f = 0 := by
  simp [lapGreen, hf]

/-- Zerowy mod potencjału jest ustalony dla każdych danych. -/
theorem green_mean_coefficient (f : ScalarField n) : coefficient 0 (lapGreen f) = 0 := by
  rw [mean_coefficient, sum_lapGreen, Complex.ofReal_zero]

/-- Mnożnik na każdym niezerowym modzie rzeczywistego operatora z L5. -/
theorem green_coefficient (f : ScalarField n) (hf : ∑ x, f x = 0)
    (m : Mode n) (hm : m ≠ 0) :
    coefficient m (lapGreen f) = coefficient m f / (symbolSq m : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (symbolSq_pos m hm).ne')).mpr
  rw [mul_comm, ← coefficient_lap, lap_lapGreen hf]

/-- Dokładna synteza na dowolnym torusie SEED. Równość w ℂ stwierdza też
zerowanie się części urojonej całej sumy. -/
theorem lapGreen_fourier (f : ScalarField n) (hf : ∑ x, f x = 0) (x : Sites n) :
    (lapGreen f x : ℂ) =
      (Fintype.card (Sites n) : ℂ)⁻¹ *
        ∑ m ∈ Finset.univ.erase (0 : Mode n),
          coefficient m f / (symbolSq m : ℂ) * planeWave (index m) x := by
  have hc : (Fintype.card (Mode n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← card_modes, ← div_eq_inv_mul, eq_div_iff hc, mul_comm, ← fourier_synthesis]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Mode n)),
    green_mean_coefficient, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun m hm => by
    rw [green_coefficient f hf m (Finset.mem_erase.mp hm).1]

/-- Symbol operatora h⁻² lap. -/
def scaledSymbol (h : ℝ) (m : Mode n) : ℝ := symbolSq m / h ^ 2

/-- Odwrotność z fizycznym krokiem h. -/
def scaledGreen (h : ℝ) (f : ScalarField n) : ScalarField n := fun x => h ^ 2 * lapGreen f x

/-- Rzeczywiste równanie Poissona na siatce z krokiem h. -/
theorem scaledGreen_solves {h : ℝ} (hh : 0 < h) (f : ScalarField n)
    (hf : ∑ x, f x = 0) (x : Sites n) :
    lap (scaledGreen h f) x / h ^ 2 = f x := by
  have hs : lap (scaledGreen h f) x = h ^ 2 * lap (lapGreen f) x := by
    unfold lap scaledGreen divergence diff electro
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs, lap_lapGreen hf, mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]

set_option maxHeartbeats 600000 in
/-- Wersja fizyczna na kostce N³ z wyjętym modem stałym. -/
theorem scaledGreen_fourier_cube (N : ℕ) [NeZero N] (h : ℝ) (f : ScalarField (cube N))
    (hf : ∑ x, f x = 0) (x : Sites (cube N)) :
    (scaledGreen h f x : ℂ) =
      ((N : ℂ) ^ 3)⁻¹ * ∑ m ∈ Finset.univ.erase (0 : Mode (cube N)),
        coefficient m f / (scaledSymbol h m : ℂ) * planeWave (index m) x := by
  rw [scaledGreen, Complex.ofReal_mul, lapGreen_fourier f hf, card_cube,
    Nat.cast_pow, mul_left_comm, Finset.mul_sum]
  refine congrArg (fun z : ℂ => ((N : ℂ) ^ 3)⁻¹ * z) ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [scaledSymbol, Complex.ofReal_div, div_div_eq_mul_div]
  ring

end SeedCore.V5.B8Green

end
