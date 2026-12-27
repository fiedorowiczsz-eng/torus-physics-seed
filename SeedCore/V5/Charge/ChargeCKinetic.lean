import SeedCore.V5.Charge.ChargeCShiftedPair
import SeedCore.V5.Charge.ChargeCQuadratic

/-!
# Skok kinetyczny z dwóch łączy o zamienionych końcach

W cyklu długości dwa działają na tych samych amplitudach H₊ i H₋.
Po odjęciu znika człon Wilsona. Połowa różnicy to unitarny skok
kinetyczny K = −iα, niezależny od r.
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
open SeedCore.L5_DiracMaxwellTwoSpecies

def kineticStep (a : Fin 3) : DiracSpinor → DiracSpinor := hop 0 1 a

theorem kinetic_neg (a : Fin 3) (p : DiracSpinor) :
    hop 0 (-1) a p = -kineticStep a p := by
  apply eq_neg_of_add_eq_zero_left
  rw [kineticStep,add_comm,hop_sum]
  simp

theorem kinetic_difference (r : ℝ) (a : Fin 3) (X : IsoSpinor) :
    onSpin (hop r 1 a) X - onSpin (hop r (-1) a) X =
      (2 : ℝ) • onSpin (kineticStep a) X := by
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,onSpin,hop_difference]
  rw [← hop_difference 0,kinetic_neg,sub_neg_eq_add,two_smul]
  rfl

theorem kinetic_inner (a : Fin 3) (p v : DiracSpinor) :
    (diracInner (kineticStep a p) (kineticStep a v)).re = (diracInner p v).re := by
  have he := hop_pair_sum 0 a p v
  have hn (x y : DiracSpinor) : diracInner (-x) (-y) = diracInner x y := by
    rw [← neg_one_smul ℂ x,← neg_one_smul ℂ y,spin_scale_left,spin_scale_right,
      star_neg,star_one,neg_one_mul,neg_one_mul,neg_neg]
  rw [kinetic_neg,kinetic_neg,hn] at he
  unfold kineticStep at he ⊢
  unfold hopFactor at he
  linarith only [he]

theorem kinetic_density (a : Fin 3) (p : DiracSpinor) :
    diracDensity (kineticStep a p) = diracDensity p := by
  simpa only [diracInner_self,Complex.ofReal_re] using kinetic_inner a p p

theorem kinetic_iso (a : Fin 3) (X Y : IsoSpinor) :
    (jrInner (onSpin (kineticStep a) X) (onSpin (kineticStep a) Y)).re = (jrInner X Y).re := by
  simp only [jrInner,Complex.re_sum,onSpin,kinetic_inner]

variable {ι : Type} [Fintype ι]

theorem kinetic_many_adj (a : Fin 3) (U V : Multiplet ι) :
    fibrePair U (manyHop 0 1 a V) = fibrePair V (manyHop 0 (-1) a U) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg Complex.re (jrBond_adj 0 a 1 (U i) (V i))
  simpa only [manyHop,jrBond,conjTranspose_one,actSpinor_one,Complex.star_def,Complex.conj_re] using h

theorem kinetic_many_norm (w : ℝ) (a : Fin 3) (U : Multiplet ι) :
    magnitude w (manyHop 0 (-1) a U) = magnitude w U := by
  have he (V : IsoSpinor) : jrDensity (onSpin (hop 0 (-1) a) V) = jrDensity V := by
    have hn (p : DiracSpinor) : diracDensity (-p) = diracDensity p := by
      simp [diracDensity,normSq]
    simp only [jrDensity,onSpin,kinetic_neg,hn,kinetic_density]
  simp only [magnitude,pairing,fibre_self,manyHop,he]

omit [Fintype ι] in
theorem kinetic_many_difference (r : ℝ) (a : Fin 3) (U : Multiplet ι) :
    manyHop r 1 a U - manyHop r (-1) a U = (2 : ℝ) • manyHop 0 1 a U :=
  funext fun _ => kinetic_difference r a _

theorem kinetic_many_pair (r : ℝ) (a : Fin 3) (U V : Multiplet ι) :
    fibrePair U (manyHop r 1 a V) - fibrePair U (manyHop r (-1) a V) =
      2 * fibrePair V (manyHop 0 (-1) a U) := by
  rw [fibre_symm U,fibre_symm U,← fibre_sub,kinetic_many_difference,fibre_scale,
    fibre_symm _ U,kinetic_many_adj]

end SeedCore.V5.ChargeC
