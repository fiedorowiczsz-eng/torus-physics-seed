import SeedCore.V5.Charge.ChargeCOrbitBase

/-!
# Przeniesienie gęstości przy zachowaniu różnicy

Dwie amplitudy o gęstościach a,b zastępujemy amplitudami o gęstościach
2a+b oraz a+2b. Różnica gęstości jest taka sama. Obie nowe amplitudy
są niezerowe poza wspólną próżnią, a stare można odtworzyć. To celowa
zmiana liczby w konstrukcji dotyczącej tylko więzów i cechowania.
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
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.L5_DiracMaxwellTwoSpecies

def expandSpin (p v : DiracSpinor) : DiracSpinor :=
  if p = 0 then v else
    ((Real.sqrt ((2 * diracDensity p + diracDensity v) / diracDensity p) : ℝ) : ℂ) • p

theorem expandSpin_density (p v : DiracSpinor) :
    diracDensity (expandSpin p v) = 2 * diracDensity p + diracDensity v := by
  by_cases hp : p = 0
  · rw [expandSpin,ite_eq_left hp,(spin_zero_iff p).mpr hp]
    ring
  have hn := mt (spin_zero_iff p).mp hp
  have hd := spin_nonneg p
  have he := spin_nonneg v
  rw [expandSpin,ite_eq_right hp,scaled_spin_density,Real.sq_sqrt (by positivity),
    div_mul_cancel₀ _ hn]

theorem expandSpin_ne {p v : DiracSpinor} (h : (p,v) ≠ (0 : DWPair)) : expandSpin p v ≠ 0 := by
  intro he
  have hh := (spin_zero_iff _).mpr he
  rw [expandSpin_density] at hh
  have hp := spin_nonneg p
  have hv := spin_nonneg v
  exact h (Prod.ext ((spin_zero_iff p).mp (by linarith)) ((spin_zero_iff v).mp (by linarith)))

theorem expandSpin_recover {p v x y : DiracSpinor}
    (hd : diracDensity p = diracDensity x) (hv : diracDensity v = diracDensity y)
    (he : expandSpin p v = expandSpin x y) : p = x := by
  by_cases hp : p = 0
  · exact hp.trans ((spin_zero_iff x).mp (hd.symm.trans ((spin_zero_iff p).mpr hp))).symm
  have hx : x ≠ 0 := fun h => hp ((spin_zero_iff p).mp (hd.trans ((spin_zero_iff x).mpr h)))
  have hpos : 0 < diracDensity x := (spin_nonneg x).lt_of_ne (Ne.symm (mt (spin_zero_iff x).mp hx))
  have hy := spin_nonneg y
  have hn : (↑(Real.sqrt ((2 * diracDensity x + diracDensity y) / diracDensity x)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [expandSpin,ite_eq_right hp,ite_eq_right hx,hd,hv] at he
  exact (smul_right_inj hn).mp he

def expandPair (X : DWPair) : DWPair :=
  (expandSpin X.1 X.2,expandSpin X.2 X.1)

theorem expandPair_injective : Function.Injective expandPair := by
  intro X Y he
  have h₁ : expandSpin X.1 X.2 = expandSpin Y.1 Y.2 := congrArg Prod.fst he
  have h₂ : expandSpin X.2 X.1 = expandSpin Y.2 Y.1 := congrArg Prod.snd he
  have e₁ := congrArg diracDensity h₁
  have e₂ := congrArg diracDensity h₂
  rw [expandSpin_density,expandSpin_density] at e₁ e₂
  have hd : diracDensity X.1 = diracDensity Y.1 := by linarith
  have hp : diracDensity X.2 = diracDensity Y.2 := by linarith
  exact Prod.ext (expandSpin_recover hd hp h₁) (expandSpin_recover hp hd h₂)

theorem expandPair_ne {X : DWPair} (hn : X ≠ 0) :
    (expandPair X).1 ≠ 0 ∧ (expandPair X).2 ≠ 0 := by
  refine ⟨expandSpin_ne hn,expandSpin_ne (fun he => hn ?_)⟩
  exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)

def orbitPair (q : ℝ) (X : DWPair) : DWPair := expandPair (pairBase q X)

theorem orbitPair_zero (q : ℝ) : orbitPair q 0 = 0 := by
  have h := pairBase_density q 0
  have e : pairBase q 0 = 0 := by
    refine Prod.ext ((spin_zero_iff _).mp ?_) ((spin_zero_iff _).mp ?_)
    · exact h.1.trans ((spin_zero_iff 0).mpr rfl)
    · exact h.2.trans ((spin_zero_iff 0).mpr rfl)
  simp [orbitPair,e,expandPair,expandSpin]

theorem orbitPair_density (q : ℝ) (X : DWPair) :
    diracDensity (orbitPair q X).1 - diracDensity (orbitPair q X).2 =
      diracDensity X.1 - diracDensity X.2 := by
  simp only [orbitPair,expandPair,expandSpin_density,(pairBase_density q X).1,
    (pairBase_density q X).2]
  ring

theorem orbitPair_ne (q : ℝ) {X : DWPair} (hn : X ≠ 0) :
    (orbitPair q X).1 ≠ 0 ∧ (orbitPair q X).2 ≠ 0 :=
  expandPair_ne (pairBase_nonzero q hn)

end SeedCore.V5.ChargeC
