import SeedCore.V5.Charge.ChargeCSelfLink

/-!
# Konieczność obu dokładnych wag także w przypadku jednej komórki

Wystarczy jeden dopuszczalny stan z ekstremalną wartością prądu.
Warunek przeciwnych znaków pochodzi z torusowego prawa Gaussa.
Warunek modułu ładunku pochodzi z równości liczby i prądu.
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

variable {ι : Type} [Fintype ι] {d : Model ι} {q : ℝ} {n : Fin 3 → ℕ}
variable [∀ b, NeZero (n b)] {F : SiteEncoding n ι} {Φ : Scalar n}

omit [Fintype ι] [∀ b, NeZero (n b)] in
theorem single_sum [Subsingleton (Sites n)] (f : Sites n → ℝ) (x : Sites n) :
    (∑ z, f z) = f x := by
  rw [Finset.sum_eq_single x]
  · exact fun y _ hy => (hy (Subsingleton.elim _ _)).elim
  · simp

theorem CurrentLift.one_pair [Subsingleton (Sites n)]
    (h : CurrentLift d q Φ F) (hq : q ≠ 0) : (∃ i, d.Q i = -q) ∧ (∃ j, d.Q j = q) := by
  let P : DiracField n := fun _ => fastPair 0
  let D : DiracField n := fun _ => fastPair 1
  have hg : twoSpeciesGauss q D P 0 = 0 := by
    funext z
    simp [twoSpeciesGauss,P,D,fastPair,diracDensity,normSq,divergence,diff]
  let W := dataWorld F Φ P D 0 0
  let U := F 0 fastPair
  have hv : ∀ i, W.1.2.2 i = fun _ => U i := by
    intro i
    funext z
    rw [Subsingleton.elim z 0]
    rfl
  have hn : magnitude d.weight U = 2 := by
    have he := h.number P D 0 hg
    rw [particles_local,single_sum _ 0,pairNumber,single_sum _ 0,single_sum _ 0] at he
    exact he.trans (by norm_num [P,D,fastPair,diracDensity,normSq])
  have ht : MatchesLink d q 1 2 U U fastPair fastPair := by
    have he := h.toObservables.matches hg 2 0
    rw [Subsingleton.elim (after 2 0) 0] at he
    exact he
  have hs (i : ι) (hi : W.1.2.2 i ≠ 0) : d.Q i = q ∨ d.Q i = -q :=
    fast_supported ht hq hn (fun hz => hi (by rw [hv,hz]; rfl))
  have ho : ∃ i, W.1.2.2 i ≠ 0 := by
    by_contra! hz
    have he : U = 0 := funext fun i => congrFun ((hv i).symm.trans (hz i)) 0
    rw [he,magnitude,pairing,(fibre_zero _).mpr rfl,mul_zero] at hn
    norm_num at hn
  obtain ⟨i,hi⟩ := ho
  have hq' : d.Q i ≠ 0 := by
    rcases hs i hi with e | e <;> simp [e,hq]
  obtain ⟨j,hij,hj⟩ := occupied_partner (s := W) (h.law P D 0 hg).2 hq' hi
  rcases hs i hi with e | e <;> rcases hs j hj with f | f
  · rw [e,f] at hij
    exact ((mul_self_nonneg _).not_gt hij).elim
  · exact ⟨⟨j,f⟩,⟨i,e⟩⟩
  · exact ⟨⟨i,e⟩,⟨j,f⟩⟩
  · rw [e,f] at hij
    exact ((mul_self_nonneg _).not_gt hij).elim

theorem CurrentLift.required_pair (h : CurrentLift d q Φ F) (hq : q ≠ 0) :
    (∃ i, d.Q i = -q) ∧ (∃ j, d.Q j = q) := by
  by_cases hs : Subsingleton (Sites n)
  · exact h.one_pair hq
  have hn : ∃ x y : Sites n, x ≠ y := by
    by_contra! he
    exact hs ⟨he⟩
  obtain ⟨_,_,hxy⟩ := hn
  obtain ⟨⟨i,_,_,hi,_⟩,⟨j,_,_,hj,_⟩⟩ := h.all_sizes hq hxy
  exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩

end SeedCore.V5.ChargeC
