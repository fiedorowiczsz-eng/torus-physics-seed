import SeedCore.V5.Charge.ChargeCDataLift

/-!
# Od liczby całkowitej do normy symetryzowanej próby

Wystarczają dopuszczalne dane w dwóch miejscach. Trzeci węzeł
pozwala użyć ich dla trzech różnych par i wyeliminować niewiadome
lokalne normy. Równości norm pojedynczych gatunków nie zakładamy.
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {F : SiteEncoding n ι} {d : Model ι} {q : ℝ} {Φ : Scalar n}

theorem Observables.dipole (h : Observables d q Φ F) {x y : Sites n} (hxy : x ≠ y)
    (X : IsoSpinor) :
    d.weight * (fibrePair (F x X) (F x X) +
      fibrePair (F y (reverseDW X)) (F y (reverseDW X))) = 2 * jrDensity X := by
  let P := packet x y (X 0) (X 1)
  let D := packet x y (X 1) (X 0)
  obtain ⟨E,⟨hg,_⟩,_⟩ := twoSpecies_neutral_gauss_solvable q D P
    (by unfold P D; rw [packet_number hxy,packet_number hxy,add_comm])
  have he := h.number P D E hg
  rw [particles_local] at he
  have hz : (![0,0] : IsoSpinor) = 0 := by funext i; fin_cases i <;> rfl
  have ha (z : Sites n) : fibrePair (F z ![P z,D z]) (F z ![P z,D z]) =
      (if z = x then fibrePair (F x X) (F x X) else 0) +
      (if z = y then fibrePair (F y (reverseDW X)) (F y (reverseDW X)) else 0) := by
    by_cases hzx : z = x
    · subst z
      simp only [P,D,packet,ite_true,ite_eq_right hxy,add_zero,as_pair]
    by_cases hzy : z = y
    · subst z
      simp only [P,D,packet,ite_true,ite_eq_right hzx,zero_add,reverseDW]
    rw [show P z = 0 by simp [P,packet,hzx,hzy],show D z = 0 by simp [D,packet,hzx,hzy],
      hz,h.zero,(fibre_zero _).mpr rfl,ite_eq_right hzx,ite_eq_right hzy,add_zero]
  simp only [ha,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  rw [he,pairNumber,packet_number hxy,packet_number hxy,jrDensity,Fin.sum_univ_two]
  ring

theorem Observables.sym_number (h : Observables d q Φ F)
    (h3 : 3 ≤ Fintype.card (Sites n)) (x : Sites n) (X : IsoSpinor) :
    d.weight / 2 * fibrePair (twins (F x) X) (twins (F x) X) = (jrInner X X).re := by
  obtain ⟨y,hxy,_⟩ := third_site h3 x x
  obtain ⟨z,hxz,hyz⟩ := third_site h3 x y
  rw [twins_pair,jrInner_self,Complex.ofReal_re]
  linear_combination (h.dipole hxy X + h.dipole hxz.symm X - h.dipole hyz.symm X) / 2

theorem Observables.bound (h : Observables d q Φ F)
    (h3 : 3 ≤ Fintype.card (Sites n)) (x : Sites n) :
    NumberBound (d.weight / 2) (twins (F x)) :=
  fun X => (h.sym_number h3 x X).le

end SeedCore.V5.ChargeC
