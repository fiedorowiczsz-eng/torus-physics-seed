import SeedCore.V5.Charge.ChargeCLines
import SeedCore.V5.YangMills.B1RestrictColour

/-!
# Granica prostego włożenia dwóch smaków

Para na przeciwnych liniach może skasować obie gęstości ładunku.
Jej prąd wzdłuż osi Higgsa jest jednak ujemnym prądem twoSpeciesCurrent
przed przemnożeniem przez q. Wniosek o koniecznym zerze źródła
Maxwella ma jawną hipotezę zaniku prądu koloru wzdłuż tej osi.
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
open SeedCore.V5.B1Restrict (axis inFrame_diagonal colourDensity pure_inner pure_density)
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {u : SeedPair} {K : Mat2}

theorem first_line_inner (hu : normSq u = 1) (hK : IsSu2Alg K) (P D : DiracSpinor) :
    jrInner (mix u P 0) (isoActSpinor K (mix u D 0)) =
      (axis u K : ℂ) * diracInner P D := by
  have move (X Y : IsoSpinor) :
      jrInner (isoActSpinor (frame u) X) Y = jrInner X (isoActSpinor (frame u)ᴴ Y) := by
    rw [jrInner_adj, conjTranspose_conjTranspose]
  rw [mix_as_iso, mix_as_iso, move, ← actSpinor_mul, ← actSpinor_mul]
  change jrInner ![P,0] (isoActSpinor (inFrame u K) ![D,0]) = _
  have hz (Y : DiracSpinor) : diracInner 0 Y = 0 := by simp [diracInner,pairInner]
  simp only [jrInner, Fin.sum_univ_two, actSpinor_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_zero, add_zero, (inFrame_diagonal hu hK).1, hz]
  simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]

/-- Brak wyrazu pozadiagonalnego, ponieważ smaki są niezależne. -/
theorem split_colour (hu : normSq u = 1) (hK : IsSu2Alg K) (P D : DiracSpinor) :
    colourDensity K (mix u P 0) + colourDensity K (mix u 0 D) =
      axis u K * (diracDensity P - diracDensity D) := by
  rw [pure_density hu hK, colourDensity, first_line_inner hu hK, diracInner_self,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Wkład obu smaków do abelowego prądu, każdy z własną wagą. -/
def splitElectric (u : SeedPair) (r q : ℝ) (A : LinkArray n)
    (P D : DiracField n) : LinkArray n :=
  (-q) • jrNumberCurrent r (scalarLinks (-q) A) (join u P 0) +
    q • jrNumberCurrent r (scalarLinks q A) (join u 0 D)

/-- Wspólna oś obu smaków, bez znaku pochodzącego od ładunku abelowego. -/
def splitAxialColour (u : SeedPair) (r q : ℝ) (A : LinkArray n)
    (P D : DiracField n) : LinkArray n :=
  jrCurrent (blochHiggs u) r (scalarLinks (-q) A) (join u P 0) +
    jrCurrent (blochHiggs u) r (scalarLinks q A) (join u 0 D)

theorem split_electric_eq (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n)
    (P D : DiracField n) :
    splitElectric u r q A P D = q • twoSpeciesCurrent r q A D P := by
  rw [splitElectric, (negative_transport hu q A P).number, (positive_transport hu q A D).number,
    (pure_currents hu r q A P).1.1, (pure_currents hu r q A D).2.1]
  funext a x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoSpeciesCurrent]
  ring

theorem split_axial_colour_eq (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n)
    (P D : DiracField n) :
    splitAxialColour u r q A P D = -twoSpeciesCurrent r q A D P := by
  rw [splitAxialColour, (negative_transport hu q A P).current, (positive_transport hu q A D).current,
    jrAxis_join hu, jrAxis_join hu, current_zero_input, current_zero_input]
  funext a x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply, twoSpeciesCurrent]
  ring

theorem split_current_obstruction (hu : normSq u = 1) {r q : ℝ} {A : LinkArray n}
    {P D : DiracField n} (h : splitAxialColour u r q A P D = 0) :
    twoSpeciesCurrent r q A D P = 0 ∧ splitElectric u r q A P D = 0 := by
  rw [split_axial_colour_eq hu, neg_eq_zero] at h
  exact ⟨h,by rw [split_electric_eq hu,h,smul_zero]⟩

end SeedCore.V5.ChargeC
