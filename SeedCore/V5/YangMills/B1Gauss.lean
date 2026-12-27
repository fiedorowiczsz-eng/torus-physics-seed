import SeedCore.V5.YangMills.B1Comparison
import SeedCore.V5.YangMills.B1YMFlow

/-!
Comparison of the local charge on the unreduced phase space. Testing a
matrix against all three colors agrees with setting the whole Gauss
matrix to zero, including the Higgs torque. A background charge would
add a separate term and is not included in this comparison.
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
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Bridge

variable {n : Fin 3 → ℕ}


variable [∀ a, NeZero (n a)]

theorem divergence_pair (U : Links n) (E : Electric n) (K : Color) (x : Sites n) :
    trPair (covDivE U E x) K.val = B1Restrict.colourDivergence U (unpack E) K.val x := by
  rw [covDivE,trPair_sum,B1Restrict.colourDivergence]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [trPair_sub_left,trPair_incoming,trPair_comm (E a x).val,trPair_comm (E a (before a x)).val]
  rfl

theorem gauss_pair (s : Phase n) (K : Color) (x : Sites n) :
    trPair (gauss s x) K.val =
      B1Restrict.colourDivergence s.1.1 (unpack s.2.1) K.val x -
      B1Restrict.colourPair (s.2.2 x).val
        (Complex.I • (K.val * (s.1.2.1 x).val - (s.1.2.1 x).val * K.val)) +
      B1Restrict.colourDensity K.val (s.1.2.2 x) := by
  rw [gauss,trPair_sub_left,trPair_sub_left,divergence_pair,trPair_torque,
    charge_pair,sub_neg_eq_add]
  rfl

theorem gauss_iff {s : Phase n} (hs : Physical s) :
    GaussLaw s ↔ B1Restrict.gaussLaw 1 0 s.1.1 (unpack s.2.1)
      (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2 := by
  have he (K : Mat2) : B1Restrict.colourPair K 0 = 0 := by simp [B1Restrict.colourPair]
  unfold B1Restrict.gaussLaw
  simp only [one_mul,Pi.zero_apply,he,add_zero]
  constructor
  · intro h x K hK
    have hh := (gauss_pair s ⟨K,hK⟩ x).symm
    rw [h x] at hh
    exact hh.trans (by simp [trPair])
  · intro h x
    let K : Color := ⟨gauss s x,gauss_color hs x⟩
    have hh : trPair K.val K.val = 0 := (gauss_pair s K x).trans (h x K.val K.property)
    by_contra hn
    have hn' : K ≠ 0 := fun hk => hn (congrArg Subtype.val hk)
    exact (trPair_pos hn').ne' hh

end SeedCore.V5.B1Bridge
