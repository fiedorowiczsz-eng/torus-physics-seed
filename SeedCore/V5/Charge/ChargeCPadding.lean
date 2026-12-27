import SeedCore.V5.Charge.ChargeCDataLift

/-!
# Dowolnie zadane końce krawędzi w dopuszczalnych danych DW

Trzeci węzeł wyrównuje całkowite normy bez zmiany końców krawędzi.
W tym kroku korzystamy z rozwiązywalności równania dywergencji
na periodycznym torusie udowodnionej w SEED.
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

def densityVector (a : ℝ) : DiracSpinor := ((Real.sqrt a,0),0)

theorem densityVector_value {a : ℝ} (ha : 0 ≤ a) : diracDensity (densityVector a) = a := by
  have he : densityVector a = (Real.sqrt a : ℂ) • (((1,0),0) : DiracSpinor) := by
    simp [densityVector]
  rw [he,scaled_spin_density,Real.sq_sqrt ha]
  simp [diracDensity,normSq]

variable {n : Fin 3 → ℕ} {x y z : Sites n}

def padded (x y z : Sites n) (p v : DiracSpinor) (a : ℝ) : DiracField n :=
  fun w => if w = z then densityVector a else packet x y p v w

theorem padded_total (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p v : DiracSpinor) {a : ℝ} (ha : 0 ≤ a) :
    (∑ w, diracDensity (padded x y z p v a w)) = a + (diracDensity p + diracDensity v) := by
  have he (w : Sites n) : diracDensity (padded x y z p v a w) =
      (if w = z then a else 0) + diracDensity (packet x y p v w) := by
    by_cases hw : w = z
    · subst w
      simp [padded,packet,densityVector_value ha,hxz.symm,hyz.symm,(spin_zero_iff _).mpr rfl]
    · simp [padded,hw]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,packet_number hxy]

variable [∀ b, NeZero (n b)]

theorem arbitrary_ends (h3 : 3 ≤ Fintype.card (Sites n)) (hxy : x ≠ y)
    (q : ℝ) (X Y : IsoSpinor) :
    ∃ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 ∧
      ![P x,D x] = X ∧ ![P y,D y] = Y := by
  obtain ⟨z,hxz,hyz⟩ := third_site h3 x y
  let a := diracDensity (X 0) + diracDensity (Y 0)
  let b := diracDensity (X 1) + diracDensity (Y 1)
  let P := padded x y z (X 0) (Y 0) b
  let D := padded x y z (X 1) (Y 1) a
  have ha : 0 ≤ a := add_nonneg (spin_nonneg _) (spin_nonneg _)
  have hb : 0 ≤ b := add_nonneg (spin_nonneg _) (spin_nonneg _)
  have he : (∑ w, diracDensity (D w)) = ∑ w, diracDensity (P w) := by
    unfold D P
    rw [padded_total hxy hxz hyz _ _ ha,padded_total hxy hxz hyz _ _ hb]
    exact add_comm a b
  obtain ⟨E,⟨hg,_⟩,_⟩ := twoSpecies_neutral_gauss_solvable q D P he
  refine ⟨P,D,E,hg,?_,?_⟩
  · simp only [P,D,padded,packet,ite_eq_right hxz,ite_true,as_pair]
  · simp only [P,D,padded,packet,ite_eq_right hyz,ite_eq_right hxy.symm,ite_true,as_pair]

end SeedCore.V5.ChargeC
