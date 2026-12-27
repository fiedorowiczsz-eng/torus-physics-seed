import SeedCore.V5.YangMills.B1GeneralScale
import SeedCore.V5.YangMills.B1Perturbation

/-! Translating the additional magnetic force to the variational API. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1General

variable {n : Fin 3 → ℕ}

open B1Restrict.Regular (C11 smooth_pair_lip compose_clm_smooth)
open Set Metric
variable [∀ a, NeZero (n a)] {W : Links n → ℝ}
open B1Bridge
open B1Change (delta delta_pair vel Solves)

def correction (W : Links n → ℝ) (U : Links n) := W U - B1Restrict.wilsonEnergy 1 U

theorem corrected (W : Links n → ℝ) (c : Couplings) (U F : Links n)
    (Φ P : Sites n → Mat2) (Ψ : DoubletField n) :
    H c W U F Φ P Ψ = B1Bridge.energy c U F Φ P Ψ + correction W U := by
  simp only [H,B1Bridge.energy,B1Restrict.fullEnergy,B1Restrict.fullEnergyWith,correction]
  ring

def acceleration (c : Couplings) (W : Links n → ℝ) (w : Fields n) : Mom n :=
  force c w + delta (correction W) w

theorem left_rate (hP : C11 (correction W)) (c : Couplings) (s : Phase n) (K : Electric n)
    {γ : ℝ → Links n} (h : B1Restrict.LeftPath s.1.1 (unpack K) γ) :
    HasDerivAt (fun t => H c W (γ t) (unpack s.2.1)
      (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2)
      (B1Restrict.edgePair (unpack K) (unpack (acceleration c W s.1).1)) 0 := by
  have ht : HasDerivAt γ (-(vel s.1 (K,0))) 0 :=
    ((derivative_prod_iff _ _ _).mp (left_tangent s K h)).1
  have hh := (hP.derivative (γ 0)).comp_hasDerivAt 0 ht
  simp only [corrected W]
  refine ((B1Bridge.left_rate c s K h).add hh).congr_deriv ?_
  rw [h.1,map_neg,← electric_pair,← electric_pair,acceleration,map_add,
    metric_comm (K,0) (delta _ _),delta_pair]
  rfl

theorem scalar_rate (W : Links n → ℝ) (c : Couplings) (s : Phase n)
    (hs : physical s.1.1) (D : Scalar n) :
    HasDerivAt (fun t => H c W s.1.1 (unpack s.2.1)
      (B1Restrict.changeHiggs (asMatrices s.1.2.1) (asMatrices D) t)
      (asMatrices s.2.2) s.1.2.2)
      (-B1Restrict.sitePair (asMatrices D) (asMatrices (acceleration c W s.1).2)) 0 := by
  simp only [corrected W]
  refine ((B1Bridge.scalar_rate c s hs D).add_const (correction W s.1.1)).congr_deriv ?_
  have hz : vel s.1 (0,D) = 0 := by
    change (fun a x => linkSpeed (s.1.1 a x) ((0 : Electric n) a x)) = (0 : Links n)
    funext a x
    simp [linkSpeed]
  rw [← scalar_pair,← scalar_pair,acceleration,map_add,metric_comm (0,D) (delta _ _),
    delta_pair,hz,map_zero,neg_zero,add_zero]

end SeedCore.V5.B1General
