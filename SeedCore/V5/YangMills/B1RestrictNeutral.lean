import SeedCore.V5.YangMills.B1RestrictSources
import SeedCore.V5.YangMills.B1RestrictGauss

/-!
# Dwie linie, niezerowa materia i zerowe tło

Ortogonalne spiny o równych chiralnościach dają pełny zerowy izospin
oraz wszystkie zerowe prądy. Jest to stan o dodatniej gęstości, również
po rozłożeniu na dodatnią i ujemną linię ładunku.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ}

def neutralPair (z : ℂ) : IsoSpinor := ![((z,0),(z,0)), ((0,z),(0,z))]

def neutralRest (m t : ℝ) : DoubletField n :=
  join pole (restPosPsi m pole t) (restPosPsi m (0,1) t)

theorem neutral_at (m t : ℝ) (x : Sites n) :
    neutralRest m t x = neutralPair (rot (-m * t)) := by
  rw [neutralRest, join, mix_as_iso, frame_pole, actSpinor_one]
  simp [restPosPsi, pole, neutralPair]

theorem neutral_density (m t : ℝ) (x : Sites n) : jrDensity (neutralRest m t x) = 4 := by
  rw [neutralRest, join, jrDensity_mix pole_unit]
  simp only [diracDensity, restPosPsi, normSq_rot_smul, pole_unit]
  norm_num [normSq]

theorem neutral_colour (z : ℂ) {K : Mat2} (hK : IsSu2Alg K) :
    colourDensity K (neutralPair z) = 0 := by
  have he : jrInner (neutralPair z) (isoActSpinor K (neutralPair z)) =
      2 * star z * z * K.trace := by
    simp [jrInner, Fin.sum_univ_two, diracInner, pairInner, neutralPair, actSpinor_apply,
      Matrix.trace_fin_two]
    ring
  rw [colourDensity, he, hK.2, mul_zero, Complex.zero_re]

theorem neutral_bond (z : ℂ) (r : ℝ) (a : Fin 3) {K : Mat2} (hK : IsSu2Alg K) :
    jrBond r a K (neutralPair z) (neutralPair z) = 0 := by
  have he : jrBond r a K (neutralPair z) (neutralPair z) =
      -2 * (r : ℂ) * star z * z * K.trace := by
    simp [jrBond, jrInner, Fin.sum_univ_two, diracInner, pairInner, neutralPair, actSpinor_apply,
      Matrix.trace_fin_two, onSpin, hop]
    ring
  rw [he, hK.2, mul_zero]

variable [∀ a, NeZero (n a)]

theorem neutral_current (m r q t : ℝ) {K : Mat2} (hK : IsSu2Alg K) (a : Fin 3) (x : Sites n) :
    jrCurrent K r (embed pole q 0) (neutralRest m t) a x = 0 := by
  rw [jrCurrent_eval, embed_zero_link, Matrix.mul_one, neutral_at, neutral_at,
    neutral_bond _ _ _ hK, mul_zero, Complex.zero_re]

theorem neutral_gauss (m q t : ℝ) :
    gaussLaw (n := n) q 0 (embed pole q 0) (axisLinks pole 0)
      (fun _ => blochHiggs pole) 0 (neutralRest m t) := by
  intro x K hK
  rw [neutral_at, neutral_colour _ hK]
  simp [colourDivergence, axisLinks, axisSite, colourPair]

theorem neutral_solution (m r q : ℝ) :
    embeddedJRMaxwell (n := n) pole m r 0 q (neutralRest m) (fun _ => 0) (fun _ => 0) := by
  have hp := restFrame_positive_witness (n := n) m r (-q) pole
  have hd := restFrame_positive_witness (n := n) m r q (0,1)
  apply (embeddedJRMaxwell_iff_twoSpecies pole_unit m r q _ _
    (restPosPsi m pole) (restPosPsi m (0,1))).mpr
  refine ⟨hd.1.1, hp.1.1, hd.1.2.1, ?_⟩
  intro t a x
  simp only [twoSpeciesCurrent, hd.2.1 t, hp.2.1 t, sub_self, mul_zero, magnetic_zero,
    Pi.zero_apply]
  exact hasDerivAt_const _ _

end SeedCore.V5.B1Restrict
