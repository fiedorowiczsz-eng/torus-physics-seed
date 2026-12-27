import SeedCore.V5.Witness.PairNAlignment
import SeedCore.V5.Witness.PairNLayer

/-!
# Ostrość założeń o parametrach materii

Na tej samej warstwie zgodność równania Higgsa z polem stałym wymaga
gY = 0 już na starcie. Ponadto przy A(0)=0 zachowanie czystości Weyla
przez trajektorię tej warstwy wymusza także m=r=0.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {m r gY q : ℝ}

theorem layer_scalar_iff (hu : normSq u = 1) (lam v gY : ℝ) :
    scalarBalanced (n := n) u lam v gY (join u layerP layerD) ↔
      gY = 0 ∧ (lam = 0 ∨ v ^ 2 = 1) := by
  constructor
  · intro h
    have hh := ((scalarBalanced_iff hu lam v gY layerP layerD).mp h 0).2
    have he : gY = 0 := hh.resolve_right (by
      simp [diracInner, pairInner, layerP, layerD, layer, pole, axial, Complex.I_ne_zero])
    rw [he] at h
    exact ⟨he, (scalarBalanced_zero hu lam v _).mp h⟩
  · rintro ⟨rfl,hv⟩
    exact (scalarBalanced_zero hu lam v _).mpr hv

/-- Sąsiedzi po lewej i prawej stronie warstwy pokrywają się przy długości 2.
W obu przypadkach przeniesienie przez operator Wilsona jest niezerowe. -/
theorem wilson_off_layer (hn : 1 < n 0) (q : ℝ) :
    (wilsonLap q 0 layer (after 0 (0 : Sites n))).1 ≠ 0 := by
  have h1 : (1 : Fin (n 0)) ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at hh
    exact Nat.one_ne_zero hh
  by_cases hh : (1 : Fin (n 0)) + 1 = 0 <;>
    norm_num [wilsonLap, Fin.sum_univ_three, gridLink_zero, layer, pole, after, before, h1, hh]

variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem layer_split_iff (hu : normSq u = 1) (hn : 1 < n 0)
    (hp : P 0 = layerP) (hd : D 0 = layerD) (ha : A 0 = 0)
    (h : embeddedJRMaxwell u m r gY q (paired u P D) A E) :
    (∀ t, Split (P t) (D t)) ↔ m = 0 ∧ r = 0 ∧ gY = 0 := by
  constructor
  · intro hs
    have hh := ((jrEvolution_iff hu m r gY q A P D).mp h.1).1
    have hor (x : Sites n) : (chiralDW m r gY (-q) 0 layerP x).2.1 = 0 := by
      have hz : (fun t => (P t x).2.1) = fun _ => 0 := by
        funext t
        rw [(hs t).1 x]
        rfl
      have hr := (hh 0 x).2.2.1
      rw [hz,ha,hp] at hr
      have he := hr.unique (hasDerivAt_const _ _)
      exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    have h1 : (1 : Fin (n 0)) ≠ 0 := by
      intro he
      have he' := congrArg Fin.val he
      rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at he'
      exact Nat.one_ne_zero he'
    have ho := hor (after 0 (0 : Sites n))
    have hz : layer (after 0 (0 : Sites n)) = 0 := by simp [layer, after, h1]
    simp only [chiralDW_explicit, layerP, weyl_vanish, hz, smul_zero, add_zero, zero_add,
      Prod.smul_fst, smul_eq_mul] at ho
    have hr : r = 0 := by
      have he := (mul_eq_zero.mp ho).resolve_right (wilson_off_layer hn (-q))
      simpa using he
    have hc := hor 0
    simp [chiralDW_explicit, layerP, weyl_vanish, hr, layer, pole] at hc
    exact ⟨by simpa using congrArg Complex.re hc,hr,by simpa using congrArg Complex.im hc⟩
  · rintro ⟨rfl,rfl,rfl⟩ t
    exact split_preserved hu h (by rw [hp,hd]; exact layer_split) t

end SeedCore.V5.PairN
