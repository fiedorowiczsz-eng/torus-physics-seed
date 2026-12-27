import SeedCore.V5.Charge.ChargeCOrbitPeriod

/-!
# Wybór reprezentanta orbity na jednym włóknie DW

Porządek współrzędnych jest taki jak w State2, najpierw D, potem P.
W części czysto algebraicznej nie wymagamy ciągłości włożenia, więc
można wybrać jeden reprezentant każdej orbity. Dla każdej dopuszczalnej
wagi faza przenosząca go do danego stanu jest już jednoznaczna poza
próżnią, nawet gdy rzeczywisty parametr nie jest jednoznaczny.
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

abbrev DWPair := DiracSpinor × DiracSpinor

def pairTurn (q t : ℝ) (X : DWPair) : DWPair :=
  (phase q t • X.1,phase (-q) t • X.2)

theorem pairTurn_add (q s t : ℝ) (X : DWPair) :
    pairTurn q (s+t) X = pairTurn q s (pairTurn q t X) := by
  simp only [pairTurn,(phase_character q).add,(phase_character (-q)).add,mul_smul]

theorem pairTurn_zero (q : ℝ) (X : DWPair) : pairTurn q 0 X = X := by
  simp [pairTurn,(phase_character q).start,(phase_character (-q)).start]

theorem phase_sub_iff (q s t : ℝ) : phase q (s-t) = 1 ↔ phase q s = phase q t := by
  have hn : phase q t ≠ 0 := right_ne_zero_of_mul_eq_one ((phase_character q).unitary t)
  rw [← mul_left_inj' hn,← (phase_character q).add,sub_add_cancel,one_mul]

theorem pairTurn_eq {q s t : ℝ} {X : DWPair} (hn : X ≠ 0) :
    pairTurn q s X = pairTurn q t X ↔ phase q (s-t) = 1 := by
  rw [phase_sub_iff]
  constructor
  · intro h
    by_cases h₁ : X.1 = 0
    · have h₂ : X.2 ≠ 0 := fun h₂ => hn (Prod.ext h₁ h₂)
      have he : phase (-q) s = phase (-q) t := (smul_left_inj h₂).mp (congrArg Prod.snd h)
      rw [phase_negate,phase_negate] at he
      exact star_injective he
    · exact (smul_left_inj h₁).mp (congrArg Prod.fst h)
  · intro h
    simp only [pairTurn,phase_negate,h]

theorem unit_spin_density {z : ℂ} (hz : star z * z = 1) (p : DiracSpinor) :
    diracDensity (z • p) = diracDensity p := by
  apply Complex.ofReal_injective
  rw [← diracInner_self,spin_scale_left,spin_scale_right,← mul_assoc,hz,one_mul,diracInner_self]

def pairOrbit (q : ℝ) (X : DWPair) : Set DWPair := Set.range fun t => pairTurn q t X

theorem pairOrbit_turn (q t : ℝ) (X : DWPair) :
    pairOrbit q (pairTurn q t X) = pairOrbit q X := by
  ext Z
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s+t,pairTurn_add q s t X⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s-t,by simp only [← pairTurn_add,sub_add_cancel]⟩

def orbitChoice (O : Set DWPair) (h : O.Nonempty) : DWPair := h.choose

def pairBase (q : ℝ) (X : DWPair) : DWPair :=
  orbitChoice (pairOrbit q X) ⟨X,0,pairTurn_zero q X⟩

theorem pairBase_turn (q t : ℝ) (X : DWPair) :
    pairBase q (pairTurn q t X) = pairBase q X := by
  unfold pairBase
  congr 1
  exact pairOrbit_turn q t X

theorem pairBase_exists (q : ℝ) (X : DWPair) :
    ∃ t, pairTurn q t (pairBase q X) = X := by
  have hb : pairBase q X ∈ pairOrbit q X :=
    (show (pairOrbit q X).Nonempty from ⟨X,0,pairTurn_zero q X⟩).choose_spec
  obtain ⟨s,hs⟩ := hb
  exact ⟨-s,by rw [← hs,← pairTurn_add,neg_add_cancel,pairTurn_zero]⟩

def pairAngle (q : ℝ) (X : DWPair) : ℝ := (pairBase_exists q X).choose

theorem pair_recover (q : ℝ) (X : DWPair) : pairTurn q (pairAngle q X) (pairBase q X) = X :=
  (pairBase_exists q X).choose_spec

theorem pairBase_nonzero (q : ℝ) {X : DWPair} (hn : X ≠ 0) : pairBase q X ≠ 0 := by
  intro h
  have hh := pair_recover q X
  rw [h] at hh
  exact hn (hh.symm.trans (by simp [pairTurn]))

theorem pairBase_density (q : ℝ) (X : DWPair) :
    diracDensity (pairBase q X).1 = diracDensity X.1 ∧
    diracDensity (pairBase q X).2 = diracDensity X.2 := by
  have he := pair_recover q X
  have hd := congrArg (fun V : DWPair => diracDensity V.1) he
  have hp := congrArg (fun V : DWPair => diracDensity V.2) he
  simp only [pairTurn,unit_spin_density ((phase_character q).unitary _)] at hd
  simp only [pairTurn,unit_spin_density ((phase_character (-q)).unitary _)] at hp
  exact ⟨hd,hp⟩

theorem pairAngle_phase {q a : ℝ} (hk : ∀ s, phase q s = 1 → phase a s = 1)
    {X : DWPair} (hn : X ≠ 0) (t : ℝ) :
    phase a (pairAngle q (pairTurn q t X)) = phase a t * phase a (pairAngle q X) := by
  rw [← (phase_character a).add,← phase_sub_iff]
  apply hk
  apply (pairTurn_eq (pairBase_nonzero q hn)).mp
  rw [pairTurn_add,pair_recover,← pairBase_turn q t X,pair_recover]

end SeedCore.V5.ChargeC
