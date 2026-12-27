import SeedCore.V5.Sector.UniRadialEnergy
import SeedCore.V5.Unification.UniReduce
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

open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def gradientEnergy (φ : Sites n → ℝ) :=
  ∑ a : Fin 3, ∑ x, (φ (after a x) - φ x)^2 / 2

def radiusEnergy (c : Couplings) (φ πh : Sites n → ℝ) :=
  (∑ x, πh x ^ 2) / 2 + gradientEnergy φ + ∑ x, c.lam * (φ x ^ 2 - c.v ^ 2)^2

def reducedEnergy (c : Couplings) (b : Mode) (q : ℝ) (s : RadialState n) :=
  twoSpeciesTotalEnergy c.m c.r q s.1.2 s.1.1 s.2.1.1 s.2.1.2 +
  radiusEnergy c s.2.2.1 s.2.2.2 +
  c.gY * (onsiteSum b s.2.2.1 s.1.1 - onsiteSum b s.2.2.1 s.1.2)

theorem scalar_spatial (φ : Sites n → ℝ) :
    spatial (fun _ _ => 1) (radialField φ) = gradientEnergy φ := by
  let H := fromSeed pole
  have hc (a : Fin 3) (x : Sites n) : covariantDiff (fun _ _ => 1) (radialField φ) a x =
      (φ (after a x) - φ x) • H.val := by simp [covariantDiff,radialField,sub_smul,H]
  simp only [spatial,gradientEnergy,hc,conjTranspose_smul,star_trivial,herm,trPair_smul_left,
    trPair_smul,H,seed_length pole_unit,mul_one,sq]

theorem scalar_mechanics (c : Couplings) (s : RadialState n) :
    kinetic (toWorld s).2.1 + bosonic c (bare (toWorld s).1) =
      radiusEnergy c s.2.2.1 s.2.2.2 := by
  have hh : wilson (n := n) (fun _ _ => 1) = 0 := by
    norm_num [wilson,wilsonPlaquetteAction,wilsonActionMat,plaquette,Matrix.trace_fin_two]
  have hv : quartic c (radialField s.2.2.1) =
      ∑ x, c.lam * (s.2.2.1 x ^ 2 - c.v ^ 2) ^ 2 := by
    simp [quartic,radialField,trPair_smul_left,trPair_smul,seed_length pole_unit,sq]
  simp only [kinetic,toWorld,lock,bare,scalar_inner,realPair,bosonic,hh,scalar_spatial,hv,
    radiusEnergy,zero_add,add_assoc,sq]

theorem exact_reduced (c : Couplings) (b : Mode) (q : ℝ) (s : RadialState n) :
    energy (quartet c b q) (toWorld s) = reducedEnergy c b q s := by
  let w := toWorld s
  have hv : vEnergy (quartet c b q) w.1 =
      bosonic c (bare w.1) + (1/2) * ∑ i : Four, oneSpeciesEnergy c b q i.1 s.2.1.1 s.2.2.1
        (if i.1 = 0 then s.1.1 else s.1.2) := by
    rw [vEnergy]
    simp only [w,toWorld,locked_one]
    rfl
  change kinetic w.2.1 + vEnergy (quartet c b q) w.1 + emEnergy s.2.1.1 s.2.1.2 = _
  rw [hv,← add_assoc,show kinetic w.2.1 + bosonic c (bare w.1) = _ from scalar_mechanics c s]
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,oneSpeciesEnergy,reducedEnergy,
    twoSpeciesTotalEnergy,pol]
  ring

theorem on_radius (c : Couplings) (b : Mode) (q : ℝ) (s X : RadialState n) :
    ReducedEquation c b q s X ↔ ∀ Y : RadialState n,
      HasDerivAt (fun t : ℝ => reducedEnergy c b q (s + t • Y)) (reducedForm X Y) 0 := by
  simp only [ReducedEquation,exact_reduced]

end SeedCore.V5.Product
