import SeedCore.V5.Charge.UniRankSpin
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

variable {ι : Type} [Fintype ι]

/-- At one site, test an arbitrary input of a single charge. The spin
intertwiner acts separately at each end of a link. The last condition is
the colour neutrality required of the lift at U=I, E=0, Π=0. -/
structure FibreEmbedding (Q : ι → ℝ) (q r : ℝ) where
  T : ι → Fin 2 → DiracSpinor →ₗ[ℂ] DiracSpinor
  charged : ∀ i j p, (Q i : ℂ) • T i j p = (q : ℂ) • T i j p
  hopping : ∀ i j a s p, T i j (hop r s a p) = hop r s a (T i j p)
  nontrivial : ∃ i, (fun j => T i j poleUp) ≠ 0
  neutral : ∀ p, ∑ i, charge (fun j => T i j p) = 0

def chargeFibre (Q : ι → ℝ) (q : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => Q i = q

theorem mem_chargeFibre (Q : ι → ℝ) (q : ℝ) (i : ι) :
    i ∈ chargeFibre Q q ↔ Q i = q := by
  classical
  simp [chargeFibre]

namespace FibreEmbedding

variable {Q : ι → ℝ} {q r : ℝ} (L : FibreEmbedding Q q r)

def test (i : ι) : IsoSpinor := fun j => L.T i j poleUp

theorem supported {i : ι} (h : L.test i ≠ 0) : i ∈ chargeFibre Q q := by
  rw [mem_chargeFibre]
  by_contra he
  have hn : (Q i : ℂ) - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  apply h
  funext j
  apply (smul_eq_zero_iff_right hn).mp
  change ((Q i : ℂ) - (q : ℂ)) • L.T i j poleUp = 0
  rw [sub_smul,L.charged,sub_self]

theorem active_source {i : ι} (h : L.test i ≠ 0) : charge (L.test i) ≠ 0 := by
  let u := ((L.test i 0).1.1,(L.test i 1).1.1)
  have he : L.test i = polarized u := by
    funext j
    rw [test,pole_velocity (L.T i j) r (L.hopping i j)]
    fin_cases j <;> rfl
  rw [he] at h ⊢
  exact fun hz => h (polarized_rigidity u hz)

include L in
theorem minimum : 2 ≤ (chargeFibre Q q).card := by
  classical
  obtain ⟨i,hi⟩ := L.nontrivial
  have hi' := L.supported hi
  by_contra! h
  have h1 : (chargeFibre Q q).card ≤ 1 := by omega
  have hn : ∑ j, charge (L.test j) = 0 := L.neutral _
  rw [Finset.sum_eq_single i] at hn
  · exact L.active_source hi hn
  · intro j _ hj
    have hz : L.test j = 0 := by
      by_contra he
      exact hj (Finset.card_le_one.mp h1 j (L.supported he) i hi')
    rw [hz]
    apply color_ext
    intro K
    rw [charge_pair]
    simp [jrInner,diracInner,pairInner,trPair]
  · simp

end FibreEmbedding

/-- Two geometrically independent colour replicas per nonzero charge
are necessary for a universal pointwise intertwiner in the stated class. -/
theorem four_required {Q : ι → ℝ} {q r : ℝ} (hq : q ≠ 0)
    (P : FibreEmbedding Q (-q) r) (D : FibreEmbedding Q q r) : 4 ≤ Fintype.card ι := by
  classical
  have hd : Disjoint (chargeFibre Q (-q)) (chargeFibre Q q) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rw [mem_chargeFibre] at hi hj
    apply hq
    linarith
  have hu := Finset.card_le_univ (chargeFibre Q (-q) ∪ chargeFibre Q q)
  rw [Finset.card_union_of_disjoint hd] at hu
  have hp := P.minimum
  have hm := D.minimum
  omega

theorem two_insufficient {Q : Fin 2 → ℝ} {q r : ℝ} (hq : q ≠ 0)
    (P : FibreEmbedding Q (-q) r) (D : FibreEmbedding Q q r) : False := by
  have hh := four_required hq P D
  norm_num at hh

end SeedCore.V5.Product
