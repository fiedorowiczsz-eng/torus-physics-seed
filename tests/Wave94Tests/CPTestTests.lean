import SeedCore.V5.Sector.CPTestActive
import SeedCore.V5.Sector.CPTestAlignment
import SeedCore.V5.Sector.CPTestAlternating
import SeedCore.V5.Sector.CPTestAngle
import SeedCore.V5.Sector.CPTestBands
import SeedCore.V5.Sector.CPTestCanonical
import SeedCore.V5.Sector.CPTestCharge
import SeedCore.V5.Sector.CPTestCombined
import SeedCore.V5.Sector.CPTestCounter
import SeedCore.V5.Sector.CPTestDensity
import SeedCore.V5.Sector.CPTestDeparture
import SeedCore.V5.Sector.CPTestEmbed
import SeedCore.V5.Sector.CPTestEscape
import SeedCore.V5.Sector.CPTestExcitation
import SeedCore.V5.Sector.CPTestFlow
import SeedCore.V5.Sector.CPTestFrozen
import SeedCore.V5.Sector.CPTestFull
import SeedCore.V5.Sector.CPTestGrade
import SeedCore.V5.Sector.CPTestGradeAxis
import SeedCore.V5.Sector.CPTestHelicity
import SeedCore.V5.Sector.CPTestIntersect
import SeedCore.V5.Sector.CPTestJoint
import SeedCore.V5.Sector.CPTestLattice
import SeedCore.V5.Sector.CPTestNoExtension
import SeedCore.V5.Sector.CPTestParitySign
import SeedCore.V5.Sector.CPTestQuarter
import SeedCore.V5.Sector.CPTestRadial
import SeedCore.V5.Sector.CPTestReverse
import SeedCore.V5.Sector.CPTestScalar
import SeedCore.V5.Sector.CPTestSharp
import SeedCore.V5.Sector.CPTestSheets
import SeedCore.V5.Sector.CPTestSigns
import SeedCore.V5.Sector.CPTestSpatial
import SeedCore.V5.Sector.CPTestSwap
import SeedCore.V5.Sector.CPTestSymmetries
import SeedCore.V5.Sector.CPTestTangent
import SeedCore.V5.Sector.CPTestTilt
import SeedCore.V5.Sector.CPTestVariation
import SeedCore.V5.Sector.CPTestWeyl
import SeedCore.V5.Sector.CPTestYMParity
import SeedCore.V5.Sector.CPTestYMParityCost
import SeedCore.V5.Sector.CPTestYMShift
import SeedCore.V5.Sector.CPTestYMTurn
import SeedCore.V5.Sector.CPTestYukawa

/-!
# Testy rozdzielające trzy kandydatury symetrii

Wszystkie liczby w nazwach krat oznaczają długość każdego z trzech boków.
Wyniki o ruchu pełnym dotyczą fizycznych danych 36A, a TwoFlow oznacza L5.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1General (motion total regular_cap regular_wilson regular_correction
  rescale correction conjugacy scale_total global_zero)
open SeedCore.V5.B1Bridge (units dilate)
open SeedCore.V5.B1Restrict (wilsonEnergy capEnergy faceSum)
open SeedCore.V5.B1Bridge (axisState axis_physical G G_iff)
open SeedCore.V5.B1Restrict (axisLinks axisSite axis_square ad_axis_back
  gaussLaw densityAligned currentAligned scalarBalanced constantHiggs)
open SeedCore.L5_DiracMaxwellTwoSpecies (State2)
open scoped Fin.CommRing

open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict (capSmall transverse)

namespace Tests

abbrev cube1 : Fin 3 → ℕ := fun _ => 1
abbrev cube2 : Fin 3 → ℕ := fun _ => 2
abbrev cube3 : Fin 3 → ℕ := fun _ => 3
abbrev cube4 : Fin 3 → ℕ := fun _ => 4

def massive : Couplings := ⟨1,1,0,1,1,zero_le_one⟩
def chiral : Couplings := ⟨1,1,1,1,1,zero_le_one⟩

/-- Prąd gałęzi ma wartość 1, prąd liczby 2, źródło pola 0. -/
theorem branch_sign :
    let D : DiracField cube2 := fun _ => ((1,0),0)
    diracWilsonCurrent 1 1 0 D 2 0 = 1 ∧ diracWilsonCurrent 1 (-1) 0 (C D) 2 0 = 1 ∧
    jrNumberCurrent 1 (embed pole 1 0) (join pole (C D) D) 2 0 = 2 ∧
    jrChargeCurrent pole 1 1 (embed pole 1 0) (join pole (C D) D) = 0 := by
  intro D
  obtain ⟨h₁,h₂,h₃,_⟩ := chiral_example pole_unit 1 1 (0 : Sites cube2)
  refine ⟨h₁,h₂,?_,h₃⟩
  rw [(C_JR_currents pole_unit 1 1 0 D).1,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,h₁,mul_one]

/-- Test przy łączu i, z niezerowym wkładem samego Wilsona w obu gałęziach. -/
theorem wilson_sign :
    let A : LinkArray cube3 := fun _ _ => Real.pi / 2
    let D : DiracField cube3 := fun _ => ((1,0),(1,0))
    wilsonLinkCurrent 1 1 A D 0 0 = -2 ∧ wilsonLinkCurrent 1 (-1) A (C D) 0 0 = -2 ∧
    twoSpeciesCurrent 1 1 A D (C D) = 0 := by
  intro A D
  have hw : wilsonLinkCurrent 1 1 A D 0 0 = -2 := by
    norm_num [wilsonLinkCurrent,A,D,pairInner,gridLink,fourierPhase_eq,rot,Complex.star_def]
  exact ⟨hw,by rw [C_Wilson_current,hw],C_charge_current _ _ _ _⟩

theorem imaginary_phase (D : DiracField cube3) (A : LinkArray cube3) :
    diracWilsonCurrent 1 (-1) A (Complex.I • C D) = diracWilsonCurrent 1 1 A D :=
  phase_C_current (by simp) _ _ _ _

theorem variational_check (D : DiracField cube3) (A : LinkArray cube3) :
    diracWilsonCurrent 1 (-1) A (C D) = diracWilsonCurrent 1 1 A D := by
  refine reversal_current (m := 1) C ?_ (C_Hamiltonian 1 1 1) one_ne_zero D A
  intro X Y
  simp only [realInner,C,C_inner,Complex.star_def,Complex.conj_re]

theorem neutral_density_can_fail :
    let D : DiracField cube1 := fun _ => coincident
    (∀ x, diracDensity (C D x) = diracDensity (D x)) ∧
    ¬densityAligned pole (join pole (C D) D) ∧
    ¬gaussLaw 1 0 (embed pole 1 0) (axisLinks pole 0) (constantHiggs pole) 0
      (join pole (C D) D) :=
  C_density_failure pole_unit one_ne_zero 0 0

theorem any_shift_can_fail (d : Sites cube4) :
    ∃ s : State2 cube4, trans d s = s ∧
      (∀ x, diracDensity (s.1.2 x) = diracDensity (s.1.1 x)) ∧
      ¬densityAligned pole (join pole s.1.2 s.1.1) :=
  ⟨homogeneousData coincident,rfl,(C_density_failure (n := cube4) pole_unit one_ne_zero 0 0).1,
    (C_density_failure (n := cube4) pole_unit one_ne_zero 0 0).2.1⟩

theorem homogeneous_defect :
    mixedCoeff 1 0 (chargeConj (down 1)) (down 1) = -2 * Complex.I ∧
    jrCurrent transverse 1 (embed pole 1 0) (fun _ => Escape.spin) 0 (0 : Sites cube1) = 4 :=
  ⟨by rw [down_bond,one_pow,mul_one],Escape.transverse_four _ _ _⟩

theorem parity_short (s : State2 cube2) (h : parityAxis s = s) :
    densityAligned pole (join pole s.1.2 s.1.1) :=
  (parity_density_iff (n := cube2) pole_unit).mpr (fun _ => le_rfl) s h

theorem parity_long :
    ¬∀ s : State2 cube3, parityAxis s = s → densityAligned pole (join pole s.1.2 s.1.1) := by
  rw [parity_density_iff pole_unit]
  exact fun h => (by decide : ¬(3 : ℕ) ≤ 2) (h 0)

theorem odd_no_order_two (d : Fin 3) (hd : d+d = 0) : d = 0 := by
  by_contra hn
  obtain ⟨k,hk⟩ := ((period_two d).mp ⟨hn,hd⟩).1
  omega

theorem half_no_site (x : Sites cube4) :
    x + half cube4 0 ≠ x ∧ x + half cube4 0 + half cube4 0 = x :=
  half_action 0 ⟨2,rfl⟩ x

theorem raw_turn_zero {Ψ : DoubletField cube4}
    (h : bare pole (fun x => x + half cube4 0) id Ψ = Ψ) : Ψ = 0 :=
  bare_half_zero pole_unit 0 ⟨2,rfl⟩ h

theorem parity_arbitrary_angle {z : ℂ} {θ : ℝ}
    (h : Angle.Occupied (n := cube1) pole z θ paritySpinor) :
    Angle.Bad (n := cube1) pole z θ paritySpinor 1 1 0 :=
  Angle.parity_bad pole_unit (Angle.parity_signs pole_unit h) 1 1 0

theorem central_half {θ : ℝ}
    (h : Angle.Occupied pole 1 θ (shiftSpin (half cube4 0))) :
    hopfRot θ pole = 1 ∨ hopfRot θ pole = -1 :=
  Angle.central pole_unit (Angle.shift_signs pole_unit (half_properties 0 ⟨2,rfl⟩).2 h)

theorem incompatible (s : State2 cube2)
    (hc : exchange s = s) (ht : halfAxis 1 s = s) : s.1.1 = 0 ∧ s.1.2 = 0 :=
  C_shiftH_zero (half cube2 1) s ((exchange_fixed s).mp hc) ht

theorem signed_masses :
    ¬diracWilsonH 1 1 (-1) 0 (C (fun _ : Sites cube2 => down 1)) =
      -C (diracWilsonH (-1) 1 1 0 (fun _ => down 1)) := by
  rw [C_mass_iff]
  rintro (h|h)
  · norm_num at h
  · have hh := congrFun h 0
    simp [down] at hh

theorem signed_chiral :
    ¬chiralDW 1 1 1 (-1) 0 (C (fun _ : Sites cube2 => down 1)) =
      -C (chiralDW 1 1 (-1) 1 0 (fun _ => down 1)) := by
  rw [C_chiral_iff 1 1 1 one_ne_zero]
  intro h
  have hh := congrFun h 0
  simp [down] at hh

theorem isolated_axial_source :
    let D : DiracField cube2 := orbitSpin 0 SeedCore.V5.B1Restrict.axialSpin
    densityAligned pole (join pole (C D) D) ∧
    currentAligned pole 1 (embed pole 1 0) (join pole (C D) D) ∧
    gaussLaw 1 0 (embed pole 1 0) (axisLinks pole 0) (constantHiggs pole) 0 (join pole (C D) D) ∧
    ∀ lam v, ¬scalarBalanced pole lam v 1 (join pole (C D) D) :=
  C_Higgs_failure pole_unit (fun _ => (by decide : (1 : ℕ) < 2)) one_ne_zero one_ne_zero 1 0

theorem massive_initial_test :
    let s : State2 cube2 := homogeneousData ((1,0),0)
    currentAligned pole 1 (embed pole 1 s.2.1) (join pole s.1.2 s.1.1) ∧
    gaussLaw 1 0 (embed pole 1 s.2.1) (axisLinks pole s.2.2) (constantHiggs pole) 0
      (join pole s.1.2 s.1.1) :=
  massive_initial_aligned pole_unit 1 1 (Or.inr rfl)

theorem no_full_exchange {T : Data cube2 → Data cube2}
    (ht : ∀ s, (∀ x, G 1 (push pole_unit 1 s).val x = 0) →
      T (push pole_unit 1 s) = push pole_unit 1 (exchange s)) :
    ¬Symmetry massive (wilsonEnergy 1) 1 T :=
  NoExtension.no_extension pole_unit massive (wilsonEnergy 1) one_ne_zero ht

theorem forbidden_even_parity :
    ¬Symmetry (n := cube2) chiral (capEnergy 1) 1 (spaceH pole_unit) := by
  rw [spaceH_iff one_ne_zero (regular_cap 1) (faces_cap 1) pole_unit]
  exact one_ne_zero

theorem allowed_odd_parity :
    Symmetry (n := cube2) chiral (capEnergy 1) 1
      (YMParity.pull (show (-1 : ℝ) * -1 = 1 by norm_num)).onData :=
  full_parity one_ne_zero (regular_cap 1) (faces_cap 1) _ (by simp)

theorem off_axis_fixed :
    spaceH pole_unit (Tilt.sample cube2) = Tilt.sample cube2 ∧
    (∀ x, G 1 (Tilt.sample cube2).val x = 0) ∧
    (¬∃ A, (Tilt.sample cube2).val.1.1 = embed pole 1 A) ∧
    ¬∃ E, SeedCore.V5.B1Bridge.unpack (Tilt.sample cube2).val.2.1 = axisLinks pole E :=
  ⟨Tilt.in_Fix,Tilt.full_gauss 1,Tilt.off_axis 1⟩

theorem actual_escape :
    (∃ z, Escape.Escaping (n := cube1) massive (wilsonEnergy 1) 1 z) ∧
    (∃ z, Escape.Escaping (n := cube1) massive (capEnergy 1) 1 z) :=
  Escape.wilson_and_cap rfl one_ne_zero

theorem combined_half_escape :
    (∃ z, Joint.Breaks (n := cube4) pole_unit 0 massive (wilsonEnergy 1) 1 z) ∧
    (∃ z, Joint.Breaks (n := cube4) pole_unit 0 massive (capEnergy 1) 1 z) :=
  Joint.wilson_and_cap pole_unit 0 ⟨2,rfl⟩ massive one_ne_zero

theorem parity_curl :
    flux (fun a x => 1 * twoSpeciesCurrent (n := cube3) 1 1 0 Sheets.D Sheets.P a x) 2 0 0 = 2 :=
  (Sheets.curl_current (n := cube3) (by decide) 1 1).trans (mul_one _)

theorem alternating_curl :
    flux (fun a x => (1/100) * Alternating.current (n := cube4) (1/100) a x) 2 0 0 = -1/50 := by
  rw [Alternating.curl_current (n := cube4) ⟨2,rfl⟩ (by decide)]
  norm_num

theorem small_charge {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (hc : Fintype.card (Sites n) = 64) :
    capSmall pole 0 0 0 (1/100) (Weyl.jr pole (Alternating.data n)) := by
  have h : 96 * (1/100 : ℝ) ^ 2 * Fintype.card (Sites n) < Real.pi ^ 2 := by
    rw [hc]
    nlinarith [Real.two_le_pi]
  exact Alternating.sufficient (n := n) (q := 1/100) pole_unit h

theorem active_64 {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (hc : Fintype.card (Sites n) = 64)
    (he : Even (n 0)) (hl : 2 < n 0) :
    ∃ z : ℝ → State2 n, Alternating.Active pole_unit (show (0 : ℝ) ≤ 1 from zero_le_one)
      1 (1/100) z :=
  Alternating.active (n := n) (u := pole) (q := 1/100) (lam := 1) (v := 1)
    pole_unit he hl zero_le_one (Or.inr (one_pow 2)) (by norm_num) (small_charge hc)

theorem full_grade :
    Symmetry (n := cube4) (Alternating.settings (show (0 : ℝ) ≤ 1 from zero_le_one) 1)
      (capEnergy (1/100)) (1/100) (Grade.sigma pole_unit) :=
  Grade.sigma_symmetry pole_unit (by norm_num) (regular_cap _) (faces_cap _) rfl rfl rfl

theorem exact_active :
    ∃ z : ℝ → State2 cube4, Alternating.Active pole_unit (show (0 : ℝ) ≤ 1 from zero_le_one)
      1 (1/100) z :=
  active_64 (n := cube4) (by rw [Fintype.card_pi,Fin.prod_univ_three]; norm_num [cube4])
    ⟨2,rfl⟩ (by decide)

/-- Nawet na jednej komórce dwie różne wartości łączy wykrywają niezerowe r. -/
theorem wilson_breaks_grade :
    ¬Symmetry (n := cube1) ⟨0,1,0,1,1,zero_le_one⟩ (wilsonEnergy 1) 1
      (Grade.sigma pole_unit) := by
  rw [Grade.sigma_iff pole_unit one_ne_zero (regular_wilson 1) (faces_wilson 1)]
  norm_num

/-- Symetria przestrzenna i więz pozostają, choć lokalna inwolucja przestaje działać. -/
theorem half_without_grade {z : ℝ → Data cube4}
    (hz : motion massive (capEnergy 1) 1 (fun t => (z t).val))
    (h₀ : z 0 = push pole_unit 1 (Alternating.data cube4)) :
    (∀ t, shiftH pole_unit (half cube4 0) (z t) = z t) ∧
    (∀ t x, G 1 (z t).val x = 0) ∧ ¬∀ t, Grade.sigma pole_unit (z t) = z t := by
  obtain ⟨hh,hg⟩ := Alternating.stays_half pole_unit ⟨2,rfl⟩ one_ne_zero (regular_cap 1)
    (faces_cap 1) hz h₀
  refine ⟨hh,hg,?_⟩
  rw [Alternating.grade_iff pole_unit ⟨2,rfl⟩ (by decide) one_ne_zero (regular_cap 1)
    (faces_cap 1) hz h₀]
  norm_num [massive]

theorem frozen_wilson {z : ℝ → Data cube2}
    (hz : motion (Alternating.settings (show (0 : ℝ) ≤ 1 from zero_le_one) 1) (wilsonEnergy 1)
      1 (fun t => (z t).val))
    (h₀ : Grade.sigma pole_unit (z 0) = z 0)
    (hΦ : (z 0).val.1.2.1 = fun _ => fromSeed pole) (hMom : (z 0).val.2.2 = 0) :
    ∀ t, (z t).val.1.2.1 = (fun _ => fromSeed pole) ∧ (z t).val.2.2 = 0 :=
  (Grade.frozen_iff pole_unit one_ne_zero (regular_wilson 1) (faces_wilson 1)
    rfl rfl rfl hz h₀ hΦ hMom).mpr (Or.inr (one_pow _))

theorem radial_departure {z : ℝ → Data cube2}
    (hz : motion (Alternating.settings (show (0 : ℝ) ≤ 1 from zero_le_one) 0) (capEnergy 1)
      1 (fun t => (z t).val))
    (h₀ : Grade.sigma pole_unit (z 0) = z 0)
    (hΦ : (z 0).val.1.2.1 = fun _ => fromSeed pole) (hMom : (z 0).val.2.2 = 0) :
    ¬∀ t, (z t).val.1.2.1 = (fun _ => fromSeed pole) ∧ (z t).val.2.2 = 0 := by
  rw [Grade.frozen_iff pole_unit one_ne_zero (regular_cap 1) (faces_cap 1)
    rfl rfl rfl hz h₀ hΦ hMom]
  norm_num [Alternating.settings]

end Tests
end SeedCore.V5.CPTest
