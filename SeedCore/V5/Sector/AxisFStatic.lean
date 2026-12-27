import SeedCore.V5.Sector.AxisFGlobal
import SeedCore.V5.YangMills.B1YMConservation
import SeedCore.V5.YangMills.B1YMPicard

/-!
# Równanie spinowe na stałym tle

Osobne narzędzie do zdegenerowanego przypadku q = 0. Istnienie
globalne wynika z oszacowania normy całym ładunkiem liczbowym.
Nie używa skalowania przez 1/q ani osadzenia U = embed u q A.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

variable [∀ a, NeZero (n a)] {c : Couplings} {s : Phase n}
variable {Y : ℝ → DoubletField n}

def SpinFlow (c : Couplings) (s : Phase n) (Y : ℝ → DoubletField n) : Prop :=
  ∀ t, HasDerivAt Y ((-Complex.I) • dirac c (s.1.1,s.1.2.1,Y t)) t

theorem static_spin (c : Couplings) (s : Phase n) :
    ∃! Y : ℝ → DoubletField n, Y 0 = s.1.2.2 ∧ SpinFlow c s Y := by
  let F : DoubletField n → DoubletField n :=
    fun X => (-Complex.I) • dirac c (s.1.1,s.1.2.1,X)
  have he : ContDiff ℝ 1 (fun X : DoubletField n => (s.1.1,s.1.2.1,X)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ 1 F :=
    ContDiff.const_smul (-Complex.I) ((dirac_smooth c (n := n)).comp he)
  refine B1YM.global_by_bound hf s.1.2.2 ?_
  intro T hT
  refine ⟨Real.sqrt (B1YM.number s.1.2.2), ?_⟩
  intro X η hi _ hd t ht
  have hn := B1YM.fixed_on_interval (f := fun t => B1YM.number (X t))
    (fun r hr => fermion_number_rate c s.1.1 s.1.2.1 (η := η r) (hd r hr))
    ht (show (0 : ℝ) ∈ Set.Icc (-T) T from ⟨neg_nonpos.mpr hT.le,hT.le⟩)
  rw [← hi, ← hn]
  exact number_bound (X t)

def updateSpin (s : Phase n) (X : DoubletField n) : Phase n :=
  ((s.1.1, s.1.2.1, X), s.2)

theorem SpinFlow.number (h : SpinFlow c s Y) (hi : Y 0 = s.1.2.2) (t : ℝ) :
    B1YM.number (Y t) = B1YM.number s.1.2.2 := by
  rw [← hi]
  apply B1YM.fixed_on_line (f := fun t => B1YM.number (Y t)) _ t 0
  intro r
  apply fermion_number_rate c s.1.1 s.1.2.1 (η := 1)
  rw [one_smul]
  exact h r

theorem SpinFlow.energy (h : SpinFlow c s Y) (hi : Y 0 = s.1.2.2)
    (W : Links n → ℝ) (t : ℝ) :
    total c W (updateSpin s (Y t)) = total c W s := by
  have hd (r) : HasDerivAt (fun r => matter c (s.1.1,s.1.2.1,Y r)) 0 r := by
    refine (matter_frozen_rate c s.1.1 s.1.2.1 (h r)).congr_deriv ?_
    rw [← spin_variation, frozen_spin_zero]
  have he := B1YM.fixed_on_line hd t 0
  rw [hi] at he
  simp only [matter] at he
  simp only [total, B1General.H, fullEnergyWith, higgsMatter, updateSpin, he]


end SeedCore.V5.AxisF
