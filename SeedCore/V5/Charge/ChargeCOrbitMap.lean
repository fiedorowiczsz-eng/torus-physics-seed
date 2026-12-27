import SeedCore.V5.Charge.ChargeCGroupScale
import SeedCore.V5.Charge.ChargeCRadial

/-!
# Wierna mapa jednego węzła dla dowolnych grup o właściwym okresie

Kolejne warstwy kodują reprezentanta orbity i fazę. Każdy z dwóch
przeskalowanych spinorów jest niezerowy dla każdego niezerowego wejścia.
Odczyt wszystkich użytych faz oraz warunek na ich wspólne jądro
przywraca pierwotny stan, bez wyboru gałęzi logarytmu w dekoderze.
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
open scoped Classical

variable {ι : Type} {d : Model ι} {q : ℝ} (G : SignedGroups d q)

def SignedGroups.encode (X : DWPair) (i : ι) : IsoSpinor :=
  if i ∈ G.pos then groupTag d G.pos q (orbitPair q X).1 (pairAngle q X) i
  else if i ∈ G.neg then groupTag d G.neg (-q) (orbitPair q X).2 (pairAngle q X) i
  else 0

theorem SignedGroups.encode_pos (X : DWPair) {i : ι} (hi : i ∈ G.pos) :
    G.encode X i = groupTag d G.pos q (orbitPair q X).1 (pairAngle q X) i := by
  rw [SignedGroups.encode,ite_eq_left hi]

theorem SignedGroups.encode_neg (X : DWPair) {i : ι} (hi : i ∈ G.neg) :
    G.encode X i = groupTag d G.neg (-q) (orbitPair q X).2 (pairAngle q X) i := by
  have hn := fun hp => Finset.disjoint_left.mp G.disjoint hp hi
  rw [SignedGroups.encode,ite_eq_right hn,ite_eq_left hi]

theorem SignedGroups.encode_zero : G.encode 0 = 0 := by
  funext i
  simp [SignedGroups.encode,orbitPair_zero,groupTag_zero]

theorem SignedGroups.neutral (X : DWPair) (i : ι) : charge (G.encode X i) = 0 := by
  unfold SignedGroups.encode
  split_ifs <;> simp only [groupTag_neutral,empty_charge]

theorem SignedGroups.covariant (t : ℝ) (X : DWPair) (i : ι) :
    G.encode (pairTurn q t X) i = phase (d.Q i) t • G.encode X i := by
  by_cases hn : X = 0
  · have he : pairTurn q t 0 = 0 := by simp [pairTurn]
    rw [hn,he,G.encode_zero,Pi.zero_apply,smul_zero]
  have hb : orbitPair q (pairTurn q t X) = orbitPair q X := by
    rw [orbitPair,pairBase_turn]
    rfl
  have ht (hi : i ∈ G.pos ∪ G.neg) :=
    pairAngle_phase (a := d.Q i) (fun u hu => (G.period u).mpr hu i hi) hn t
  by_cases hp : i ∈ G.pos
  · rw [G.encode_pos _ hp,G.encode_pos _ hp,hb,groupTag,groupTag,
      ht (Finset.mem_union.mpr (Or.inl hp)),mul_smul]
  by_cases hm : i ∈ G.neg
  · rw [G.encode_neg _ hm,G.encode_neg _ hm,hb,groupTag,groupTag,
      ht (Finset.mem_union.mpr (Or.inr hm)),mul_smul]
  simp [SignedGroups.encode,hp,hm]

theorem SignedGroups.density [Fintype ι] (X : DWPair) :
    d.weight * ∑ i, d.Q i * jrDensity (G.encode X i) =
      q * (diracDensity X.1 - diracDensity X.2) := by
  have hu : (∑ i, d.Q i * jrDensity (G.encode X i)) =
      ∑ i ∈ G.pos ∪ G.neg, d.Q i * jrDensity (G.encode X i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ h
    rw [Finset.mem_union,not_or] at h
    simp [SignedGroups.encode,h.1,h.2,(density_zero_iff _).mpr rfl]
  rw [hu,Finset.sum_union G.disjoint,mul_add,← orbitPair_density q X]
  have hp : d.weight * ∑ i ∈ G.pos, d.Q i * jrDensity (G.encode X i) =
      q * diracDensity (orbitPair q X).1 := by
    rw [← groupTag_sum G.forward (orbitPair q X).1 (pairAngle q X)]
    exact congrArg (d.weight * ·) (Finset.sum_congr rfl fun i hi => by rw [G.encode_pos X hi])
  have hm : d.weight * ∑ i ∈ G.neg, d.Q i * jrDensity (G.encode X i) =
      -q * diracDensity (orbitPair q X).2 := by
    rw [← groupTag_sum G.backward (orbitPair q X).2 (pairAngle q X)]
    exact congrArg (d.weight * ·) (Finset.sum_congr rfl fun i hi => by rw [G.encode_neg X hi])
  rw [hp,hm,neg_mul,← sub_eq_add_neg,← mul_sub]

theorem SignedGroups.injective : Function.Injective G.encode := by
  intro X Y he
  have hp (i : ι) (hi : i ∈ G.pos) :
      (orbitPair q X).1 = (orbitPair q Y).1 ∧
        ((orbitPair q X).1 ≠ 0 → phase (d.Q i) (pairAngle q X) = phase (d.Q i) (pairAngle q Y)) :=
    groupTag_read G.forward ((G.encode_pos X hi).symm.trans ((congrFun he i).trans (G.encode_pos Y hi)))
  have hm (i : ι) (hi : i ∈ G.neg) :
      (orbitPair q X).2 = (orbitPair q Y).2 ∧
        ((orbitPair q X).2 ≠ 0 → phase (d.Q i) (pairAngle q X) = phase (d.Q i) (pairAngle q Y)) :=
    groupTag_read G.backward ((G.encode_neg X hi).symm.trans ((congrFun he i).trans (G.encode_neg Y hi)))
  obtain ⟨i,hi⟩ := G.pos_nonempty
  obtain ⟨j,hj⟩ := G.neg_nonempty
  have hb : orbitPair q X = orbitPair q Y := Prod.ext (hp i hi).1 (hm j hj).1
  have hv : pairBase q X = pairBase q Y := expandPair_injective hb
  by_cases hn : X = 0
  · by_contra hne
    have hy : Y ≠ 0 := fun hy => hne (hn.trans hy.symm)
    exact (orbitPair_ne q hy).1 (congrArg Prod.fst (hb.symm.trans (by rw [hn,orbitPair_zero])))
  have ht : phase q (pairAngle q X - pairAngle q Y) = 1 := by
    apply (G.period _).mp
    intro k hk
    rw [phase_sub_iff]
    rcases Finset.mem_union.mp hk with ha | ha
    · exact (hp k ha).2 (orbitPair_ne q hn).1
    · exact (hm k ha).2 (orbitPair_ne q hn).2
  have hx := (pairTurn_eq (pairBase_nonzero q hn)).mpr ht
  rw [pair_recover,hv,pair_recover] at hx
  exact hx

end SeedCore.V5.ChargeC
