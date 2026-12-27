import SeedCore.V5.Witness.SlabDirac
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
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

/-- The diagonal hopping coefficients are the same in both colours.
The statement includes the Wilson current in every direction. -/
theorem single_current (r q : ℝ) (A : LinkArray twoSites) (v : Amp)
    (j : Fin 3) (x : Site) :
    jrNumberCurrent r (parallelLink q (fun _ _ => 1) A) (colours v) j x =
      2 * diracWilsonCurrent r q A (up v) j x := by
  have he : mixedCoeff r j (plus (v x)) (plus (v (after j x))) =
      linkCoeff r (up v) j x := mixedCoeff_same r j (up v) x
  have hw := weighted_link_current 1 r q A (up v) j x
  rw [Complex.ofReal_one,one_mul,one_mul] at hw
  rw [jrNumberCurrent,jrCurrent_eval,one_mul,parallelLink,colours,colours,neutral_bond,he,
    mul_left_comm, Complex.mul_re]
  simp only [Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,hw]

theorem cancel_current (r q : ℝ) (a : Plane) (v : Amp) (K : Color) (j : Fin 3) (x : Site) :
    jrCurrent K.val r (parallelLink (-q) (fun _ _ => 1) (sheet a)) (colours v) j x +
    jrCurrent K.val r (parallelLink q (fun _ _ => 1) (sheet a)) (colours (flip v)) j x = 0 := by
  have hz (hj : j ≠ 2) :
      star (gridLink (-q) (sheet a) j x) = star (gridLink q (sheet a) j x) := by
    rw [trivial_link _ _ hj,trivial_link _ _ hj]
  rw [jrCurrent_eval,jrCurrent_eval,← Complex.add_re,← mul_add]
  simp only [parallelLink,colours,flip,flavour_cancellation r j K _ _ hz,mul_zero,
    Complex.zero_re]

theorem transverse_current (r q : ℝ) (a : Plane) (v : Amp) (j : Fin 3) (hj : j ≠ 2)
    (x : Site) : twoSpeciesCurrent r q (sheet a) (up (flip v)) (up v) j x = 0 := by
  have he : linkCoeff r (up (flip v)) j x = linkCoeff r (up v) j x := by
    rw [← mixedCoeff_same,← mixedCoeff_same]
    exact mixed_transverse r hj _ _
  have hx := weighted_link_current 1 r q (sheet a) (up (flip v)) j x
  have hy := weighted_link_current 1 r (-q) (sheet a) (up v) j x
  rw [trivial_link _ _ hj,he,one_mul] at hx
  rw [trivial_link _ _ hj,one_mul] at hy
  exact sub_eq_zero.mpr (hx.symm.trans hy)

/-- Nonzero Wilson hopping between different sites is fully retained. -/
def J (r q : ℝ) (a : Plane) (v : Amp) : Plane :=
  fun x => q * twoSpeciesCurrent r q (sheet a) (up (flip v)) (up v) 2 x

theorem full_source (r q : ℝ) (a : Plane) (v : Amp) (j : Fin 3) (x : Site) :
    q * twoSpeciesCurrent r q (sheet a) (up (flip v)) (up v) j x =
      sheet (J r q a v) j x := by
  by_cases hj : j = 2
  · subst j
    simp [J,sheet]
  · simp [sheet,hj,transverse_current r q a v j hj]

end SeedCore.V5.Slab
