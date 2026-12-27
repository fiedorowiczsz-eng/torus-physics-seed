import Mathlib.Data.ZMod.Defs
import SeedCore.V5.Zeeman.B7WilsonFreeSpectrum

/-!
# B7.2. Wybór charakteru o niezerowym elemencie macierzowym

Rzuty na znaki translacji zachowują energię i sektor β. Jeżeli pewien
funkcjonał addytywny nie znika na wektorze, to pozostaje niezerowy
na przynajmniej jednym składniku wspólnego rozkładu.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology Fin.CommRing

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {m r q E s : ℝ} {Ψ : DiracField n}

def Corner (e : Fin 3 → ℝ) (U : DiracField n) : Prop :=
  (∀ a, e a = 1 ∨ e a = -1) ∧ ∀ a, Parity a (e a : ℂ) U

theorem select_axis (hs : s ^ 2 = 1) (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ)
    (F : DiracField n →+ ℂ) (hf : F Ψ ≠ 0) (a : Fin 3) :
    ∃ (Φ : DiracField n) (e : ℝ), F Φ ≠ 0 ∧ Chiral s Φ ∧ Eigen m r q 0 E Φ ∧
      (e = 1 ∨ e = -1) ∧ Parity a (e : ℂ) Φ ∧
      ∀ b c, Parity b c Ψ → Parity b c Φ := by
  have ht := he.translate_of (a := a) (fun _ _ => rfl)
  have hp := free_period_two hs hc he a
  by_cases h : F (Ψ + translate a Ψ) = 0
  · refine ⟨Ψ - translate a Ψ, -1, ?_, ?_, he.sub ht, Or.inr rfl, ?_,
      fun _ _ h' => h'.minus a⟩
    · rw [map_add] at h
      rw [map_sub]
      intro h'
      apply hf
      linear_combination (h + h') / 2
    · change betaD Ψ - translate a (betaD Ψ) = (s : ℂ) • (Ψ - translate a Ψ)
      unfold Chiral at hc
      rw [hc, translate_smul, smul_sub]
    · rw [Complex.ofReal_neg, Complex.ofReal_one]
      exact parity_minus hp
  · refine ⟨Ψ + translate a Ψ, 1, h, ?_, he.add ht, Or.inl rfl, ?_,
      fun _ _ h' => h'.plus a⟩
    · change betaD Ψ + translate a (betaD Ψ) = (s : ℂ) • (Ψ + translate a Ψ)
      unfold Chiral at hc
      rw [hc, translate_smul, smul_add]
    · rw [Complex.ofReal_one]
      exact parity_plus hp

theorem select_corner (hs : s ^ 2 = 1) (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ)
    (F : DiracField n →+ ℂ) (hf : F Ψ ≠ 0) :
    ∃ (Φ : DiracField n) (e : Fin 3 → ℝ), Φ ≠ 0 ∧ F Φ ≠ 0 ∧ Chiral s Φ ∧
      Eigen m r q 0 E Φ ∧ Corner e Φ := by
  obtain ⟨U,u,hu,hcu,heu,su,pu,_⟩ := select_axis hs hc he F hf 0
  obtain ⟨V,v,hv,hcv,hev,sv,pv,kv⟩ := select_axis hs hcu heu F hu 1
  obtain ⟨W,w,hw,hcw,hew,sw,pw,kw⟩ := select_axis hs hcv hev F hv 2
  refine ⟨W, ![u,v,w], ?_, hw, hcw, hew, ?_, ?_⟩
  · exact fun hz => hw (by rw [hz, map_zero])
  · intro a
    fin_cases a
    · exact su
    · exact sv
    · exact sw
  · intro a
    fin_cases a
    · exact kw _ _ (kv _ _ pu)
    · exact kw _ _ pv
    · exact pw

theorem select_pair (hs : s ^ 2 = 1) (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ)
    {D : LinkArray n} (hd : innerD Ψ (dH r q 0 D Ψ) ≠ 0) :
    ∃ (U V : DiracField n) (u v : Fin 3 → ℝ), U ≠ 0 ∧ V ≠ 0 ∧
      Chiral s U ∧ Chiral s V ∧ Eigen m r q 0 E U ∧ Eigen m r q 0 E V ∧
      Corner u U ∧ Corner v V ∧ innerD U (dH r q 0 D V) ≠ 0 := by
  let L : DiracField n →+ ℂ := {
    toFun := fun U => innerD U (dH r q 0 D Ψ)
    map_zero' := by simp [innerD, diracInner, pairInner]
    map_add' := by
      intro U V
      rw [← innerD_star, innerD_add, star_add, innerD_star, innerD_star] }
  obtain ⟨U,u,nu,hu,hcu,heu,pu⟩ := select_corner hs hc he L hd
  let R : DiracField n →+ ℂ := {
    toFun := fun V => innerD (dH r q 0 D U) V
    map_zero' := by simp [innerD, diracInner, pairInner]
    map_add' := innerD_add _ }
  have hr : R Ψ ≠ 0 := by
    change innerD (dH r q 0 D U) Ψ ≠ 0
    rw [← dH_hermitian]
    exact hu
  obtain ⟨V,v,nv,hv,hcv,hev,pv⟩ := select_corner hs hc he R hr
  exact ⟨U,V,u,v,nu,nv,hcu,hcv,heu,hev,pu,pv,by rw [dH_hermitian]; exact hv⟩

theorem Corner.even_of_minus {u : Fin 3 → ℝ} (hu : Corner u Ψ) (hn : Ψ ≠ 0)
    {a : Fin 3} (ha : u a = -1) : Even (n a) := by
  have hp := hu.2 a
  rw [ha, Complex.ofReal_neg, Complex.ofReal_one] at hp
  have hh (x : Sites n) (k : ℕ) :
      Ψ (Function.update x a (x a + (k : Fin (n a)))) = ((-1 : ℂ) ^ k) • Ψ x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hp.apply (Function.update x a (x a + (k : Fin (n a))))
      rw [after, Function.update_self, Function.update_idem, ih] at h
      rw [Nat.cast_succ, ← add_assoc, h, smul_smul, pow_succ']
  have he : Ψ = ((-1 : ℂ) ^ (n a)) • Ψ := by
    funext x
    have h := hh x (n a)
    rwa [Fin.natCast_self, add_zero, Function.update_eq_self] at h
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
  apply smul_left_injective ℂ hn
  change ((-1 : ℂ) ^ (n a)) • Ψ = (1 : ℂ) • Ψ
  rw [one_smul]
  exact he.symm

theorem Corner.energy {u : Fin 3 → ℝ} (hu : Corner u Ψ)
    (hs : s ^ 2 = 1) (hn : Ψ ≠ 0) (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ) :
    s*E = m + r*(3 - ∑ i, u i) := by
  rw [Fin.sum_univ_three, corner_energy hs hn hc he (hu.2 0) (hu.2 1) (hu.2 2)]
  ring

/-- Dwa różne znaki o tej samej sumie w trzech wymiarach różnią się na
dokładnie dwóch osiach, z przeciwnymi różnicami. -/
theorem equal_weight_signs {u v : Fin 3 → ℝ}
    (hu : ∀ a, u a = 1 ∨ u a = -1) (hv : ∀ a, v a = 1 ∨ v a = -1)
    (he : ∑ i, u i = ∑ i, v i) (hne : u ≠ v) :
    ∃ a b, a ≠ b ∧ u a = -1 ∧ v a = 1 ∧ u b = 1 ∧ v b = -1 ∧
      ∀ c, c ≠ a → c ≠ b → u c = v c := by
  have hlt : ∃ a, u a < v a := by
    by_contra! h
    exact hne (funext fun a => ((Finset.sum_eq_sum_iff_of_le
      (fun i _ => h i)).mp he.symm a (Finset.mem_univ _)).symm)
  have hgt : ∃ b, v b < u b := by
    by_contra! h
    exact hne (funext fun a => (Finset.sum_eq_sum_iff_of_le
      (fun i _ => h i)).mp he a (Finset.mem_univ _))
  obtain ⟨a,ha⟩ := hlt
  obtain ⟨b,hb⟩ := hgt
  have hab : a ≠ b := by rintro rfl; exact (lt_asymm ha hb)
  have hap : u a = -1 ∧ v a = 1 := by
    rcases hu a with h | h <;> rcases hv a with k | k <;> rw [h,k] at ha ⊢ <;> norm_num at *
  have hbp : u b = 1 ∧ v b = -1 := by
    rcases hu b with h | h <;> rcases hv b with k | k <;> rw [h,k] at hb ⊢ <;> norm_num at *
  refine ⟨a,b,hab,hap.1,hap.2,hbp.1,hbp.2,?_⟩
  intro c hca hcb
  have hs : ({a,b,c} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hab, Ne.symm hca, Ne.symm hcb])
  rw [← hs] at he
  simp [hab, Ne.symm hca, Ne.symm hcb] at he
  linarith [hap.1,hap.2,hbp.1,hbp.2]

end SeedCore.V5.B7Wilson
