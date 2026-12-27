import SeedCore.V5.Charge.ChargeCKinetic
import SeedCore.V5.Charge.ChargeCCurrentBound

/-!
# Dopuszczalna para na cyklu długości dwa

Wystarczy jedna para sąsiadów połączona w obu kierunkach.
Jeśli dane DW mają przeciwne różnice gęstości, wolno je umieścić
w tych węzłach i rozwiązać równanie dywergencji bez tła.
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

open SeedCore.L5_EmbeddedJRMaxwell (jrInner_conj)

def Cancel (X Y : IsoSpinor) : Prop :=
  diracDensity (X 0) + diracDensity (Y 0) = diracDensity (X 1) + diracDensity (Y 1)

theorem kinetic_cross (r : ℝ) (a : Fin 3) (Y X : IsoSpinor) :
    (jrInner (onSpin (kineticStep a) Y) (onSpin (hop r 1 a) X)).re -
      (jrInner (onSpin (kineticStep a) Y) (onSpin (hop r (-1) a) X)).re =
      2 * (jrInner X Y).re := by
  rw [← Complex.sub_re,← jr_sub,kinetic_difference,← Complex.coe_smul,jrInner_smul]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,kinetic_iso,
    ← jrInner_conj X Y,Complex.star_def,Complex.conj_re]

variable {ι : Type} [Fintype ι] {d : Model ι} {q : ℝ} {a : Fin 3}

def backImage (d : Model ι) (q : ℝ) (a : Fin 3) (G : IsoSpinor → Multiplet ι)
    (Y : IsoSpinor) : Multiplet ι :=
  manyHop 0 (-1) a (pickCharge d.Q q (G (onSpin (kineticStep a) Y)))

theorem matched_pair {F G : IsoSpinor → Multiplet ι} {X Y : IsoSpinor}
    (hq : q ≠ 0)
    (hp : MatchesLink d q 1 a (G (onSpin (kineticStep a) Y)) (F X) (onSpin (kineticStep a) Y) X)
    (hm : MatchesLink d q (-1) a (G (onSpin (kineticStep a) Y)) (F X) (onSpin (kineticStep a) Y) X)
    (t : ℝ) :
    pairing d.weight (turnFamily d.Q t (F X)) (backImage d q a G Y) =
      (jrInner (turnDW q t X) Y).re := by
  have he := congrArg₂ (· - ·) (hp.shift hq t) (hm.shift hq t)
  rw [← mul_sub,kinetic_many_pair,kinetic_cross,mul_left_comm] at he
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) he

variable {n : Fin 3 → ℕ} [∀ b, NeZero (n b)] {x y : Sites n}
variable {F : SiteEncoding n ι} {Φ : Scalar n}

omit [Fintype ι] in
theorem packet_gauss (hxy : x ≠ y) (q : ℝ) {X Y : IsoSpinor} (h : Cancel X Y) :
    ∃ E, twoSpeciesGauss q (packet x y (X 1) (Y 1)) (packet x y (X 0) (Y 0)) E = 0 := by
  obtain ⟨E,⟨he,_⟩,_⟩ := twoSpecies_neutral_gauss_solvable q
    (packet x y (X 1) (Y 1)) (packet x y (X 0) (Y 0))
    (by rw [packet_number hxy,packet_number hxy]; exact Eq.symm h)
  exact ⟨E,he⟩

theorem Observables.ends (h : Observables d q Φ F) (hxy : x ≠ y)
    {X Y : IsoSpinor} (hc : Cancel X Y) :
    magnitude d.weight (F x X) + magnitude d.weight (F y Y) =
      jrDensity X + jrDensity Y := by
  let P := packet x y (X 0) (Y 0)
  let D := packet x y (X 1) (Y 1)
  obtain ⟨E,hg⟩ := packet_gauss hxy q hc
  have he := h.number P D E hg
  rw [particles_local] at he
  have hz : (![0,0] : IsoSpinor) = 0 := by funext i; fin_cases i <;> rfl
  have ha (z : Sites n) : fibrePair (F z ![P z,D z]) (F z ![P z,D z]) =
      (if z = x then fibrePair (F x X) (F x X) else 0) +
      (if z = y then fibrePair (F y Y) (F y Y) else 0) := by
    by_cases hzx : z = x
    · subst z
      simp only [P,D,packet,ite_true,ite_eq_right hxy,add_zero,as_pair]
    by_cases hzy : z = y
    · subst z
      simp only [P,D,packet,ite_true,ite_eq_right hzx,zero_add,as_pair]
    rw [show P z = 0 by simp [P,packet,hzx,hzy],show D z = 0 by simp [D,packet,hzx,hzy],
      hz,h.zero,(fibre_zero _).mpr rfl,ite_eq_right hzx,ite_eq_right hzy,add_zero]
  simp only [ha,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  rw [magnitude,magnitude,pairing,pairing,← mul_add,he,pairNumber,
    packet_number hxy,packet_number hxy,jrDensity,jrDensity,Fin.sum_univ_two,Fin.sum_univ_two]
  ring

end SeedCore.V5.ChargeC
