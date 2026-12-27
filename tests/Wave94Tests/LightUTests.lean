import SeedCore.V5.Witness.LightUGrid
import SeedCore.V5.Witness.LightUODE
import SeedCore.V5.Witness.LightUMatter
import SeedCore.V5.Witness.LightUSpin
import SeedCore.V5.Witness.LightUCurrent
import SeedCore.V5.Witness.LightULocal
import SeedCore.V5.Witness.LightUSolution
import SeedCore.V5.Witness.LightUFlux
import SeedCore.V5.Witness.LightUEnergy
import SeedCore.V5.Witness.LightUWitness

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LightU

/-!
Independent signs, scales and failure cases for the two-flavour solution.
The last test keeps both Gauss laws and changes just the common weight.
-/

namespace Tests

theorem negative_charge :
    ∃ z : Path, Witness 1 (by norm_num) .scalar (-3) 0 z ∧
      HasDerivAt (V z) 6 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → 0 < B z t := by
  obtain ⟨z,hw,he,h⟩ := excited (-3) (by norm_num)
  obtain ⟨δ,hδ,hi⟩ := h.early (by norm_num)
  refine ⟨z,hw 1 (by norm_num) .scalar,?_,δ,hδ,?_⟩
  · exact he.acceleration.congr_deriv (by norm_num)
  · intro t ht htδ
    linarith [(hi t ht htδ).2]

theorem tiny_charge_huge_flux :
    ∃ z : Path, Witness 0 le_rfl .chiral (1/1000) (bias (largeFlux (1/1000) 1000000)) z ∧
      1000000 < |(1/1000) * B z 0| ∧ 1000000 < |B z 0| ∧
      (∀ t, Product.energy (model 0 le_rfl .chiral (1/1000)) (z t) =
        Product.energy (model 0 le_rfl .chiral (1/1000)) (z 0)) := by
  obtain ⟨z,hw,_,hu,_⟩ := huge (1/1000) 1000000 (by norm_num)
  exact ⟨z,hw 0 le_rfl .chiral,(le_max_left _ _).trans_lt hu.1,
    (le_max_left _ _).trans_lt hu.2,(hw 0 le_rfl .chiral).energy_conserved⟩

/-- At q = 0 unit amplitudes and both constraints are compatible with
an identically zero flux. The nonzero-charge hypothesis matters. -/
theorem zero_charge_static :
    ∃ z : Path, Witness 1 (by norm_num) .chiral 0 0 z ∧
      ∀ t, P z t ≠ 0 ∧ D z t ≠ 0 ∧ B z t = 0 := by
  let s : ℝ → Reduced := fun _ => initial 0
  have hv : field 0 (initial 0) = 0 := by
    refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
    all_goals simp [field, initial, source]
  have ho : Orbit 0 s := fun t => (hasDerivAt_const t (initial 0)).congr_deriv hv.symm
  have hw := ho.witness (a := 0) rfl 1 (by norm_num) .chiral
  refine ⟨path s,hw,fun t => ⟨(hw.solution.nonzero t).1,(hw.solution.nonzero t).2,?_⟩⟩
  change flux (sheet 0) 2 0 0 = 0
  rw [sheet_zero, flux_zero]

/-- At r ≠ 0 the Wilson term immediately produces a right-handed
component on the unoccupied layer even with the initial potential zero. -/
theorem wilson_leak (q r : ℝ) (hr : r ≠ 0) :
    (diracWilsonH 0 r q 0 PairN.layerP (after 0 (0 : Site))).2.1 ≠ 0 := by
  rw [twoSites_hamiltonian, twoSites_twice]
  simp [PairN.layerP, PairN.layer, layer_iff, shifted_ne, betaSpin, pole, hr]

/-- Omitting the factor 1/2 preserves both constraints on this path,
but the Maxwell equation then forbids it as a product-system solution. -/
theorem unit_weight_fails (q : ℝ) (hq : q ≠ 0) :
    ∃ z : Path, Witness 0 le_rfl .chiral q 0 z ∧
      (∀ t, Law (reweighted 0 le_rfl .chiral q 1 zero_lt_one) (z t)) ∧
      ¬ LocalSystem (reweighted 0 le_rfl .chiral q 1 zero_lt_one) z := by
  obtain ⟨z,hw,_,he⟩ := excited q hq
  have h := hw 0 le_rfl .chiral
  refine ⟨z,h,?_,?_⟩
  · intro t
    obtain ⟨s,hs⟩ := h.slice t
    rw [hs]
    constructor
    · intro x
      simp [gaussSU, covDivE, lift, bracket, matter, spin_charge]
    · intro x
      simp [gaussR, lift, electric, sheet_div, spin_density, reweighted, model, duo, pol,
        Fin.sum_univ_two]
  · have hn : currentR (model 0 le_rfl .chiral q) (z 0).1 ≠ 0 := by
      rw [h.current]
      exact he.current_ne hq
    rw [h.weight_iff hn]
    norm_num

end Tests

end SeedCore.V5.LightU
