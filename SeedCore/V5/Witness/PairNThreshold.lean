import SeedCore.V5.Witness.PairNLayer
import SeedCore.V5.YangMills.B1RestrictCapFlow

/-!
# Jawna skala ładunku dla warstwy

Na starcie płaskim obie energie materii osobno znikają. Pozostaje
dokładnie 6N w oszacowaniu energii, gdzie N jest liczbą węzłów warstwy.
Próg opisuje warunek wystarczający capSmall, a nie konieczną granicę
dynamicznej zgodności z energetyką obciętą.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

theorem layer_bonds (a : Fin 3) (x : Sites n) :
    (linkCoeff 0 layerP a x).re = 0 ∧ (linkCoeff 0 layerD a x).re = 0 := by
  have hr (a : Fin 3) (y : Sites n) :
      (pairInner (layer x) (pauli a (layer y))).im = 0 := by
    by_cases hx : x 0 = 0 <;> by_cases hy : y 0 = 0 <;> fin_cases a <;>
      simp [layer, pole, pairInner, pauli, linearStep, hx, hy]
  have hz (z : SeedPair) : pairInner 0 z = 0 := by simp [pairInner]
  simp [linkCoeff, layerP, layerD, hz, hr]

theorem layer_energy_zero (hu : normSq u = 1) (q : ℝ) :
    jrCoupledEnergy u 0 0 0 q (start (n := n) u 0) = 0 := by
  simp only [jrCoupledEnergy, start, jrEnergy_join hu, matterEnergy_eq_linkDecomp,
    gridLink_zero, star_one, one_mul, (layer_bonds (n := n) _ _).1, (layer_bonds (n := n) _ _).2]
  simp [localMassEnergy, emEnergy, flux_zero]

theorem start_number (hu : normSq u = 1) (A₀ : LinkArray n) :
    jrTotalNorm (start u A₀) = 2 * layerSize n := by
  simp only [jrTotalNorm, start, join, jrDensity_mix hu, Finset.sum_add_distrib,
    (layer_density (n := n) _).1, (layer_density (n := n) _).2, layerSize, two_mul]

theorem capSmall_iff (hu : normSq u = 1) (q : ℝ) :
    capSmall u 0 0 0 q (start (n := n) u 0) ↔
      48 * q ^ 2 * layerSize n < Real.pi ^ 2 := by
  unfold capSmall energyCeiling
  rw [layer_energy_zero hu, start_number hu, abs_zero]
  ring_nf

def testCharge (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : ℝ :=
  Real.pi / (8 * Real.sqrt (layerSize n))

theorem testCharge_pos : 0 < testCharge n := by
  have h := layerSize_pos (n := n)
  unfold testCharge
  positivity

theorem testCharge_small (hu : normSq u = 1) :
    capSmall u 0 0 0 (testCharge n) (start (n := n) u 0) := by
  rw [capSmall_iff hu, testCharge, div_pow, mul_pow, Real.sq_sqrt layerSize_pos.le]
  have h := layerSize_pos (n := n)
  field_simp
  norm_num

theorem small_of_abs_le (hu : normSq u = 1) {q : ℝ} (h : |q| ≤ testCharge n) :
    capSmall u 0 0 0 q (start (n := n) u 0) := by
  have hs := (capSmall_iff hu _).mp (testCharge_small (n := n) hu)
  have he : q ^ 2 ≤ testCharge n ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  exact (capSmall_iff hu _).mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num)) layerSize_pos.le) hs)

end SeedCore.V5.PairN
