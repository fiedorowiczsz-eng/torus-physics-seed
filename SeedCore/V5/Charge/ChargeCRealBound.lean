import SeedCore.V5.Charge.ChargeCReal
import SeedCore.V5.Charge.ChargeCPencil
import SeedCore.V5.Charge.ChargeCMultiplicity

/-!
# Dlaczego gałęzie antyliniowe nie obniżają wymaganej krotności

Jeżeli istnieje tylko jeden smak o właściwym znaku, wybieramy spinor
o czystej jednej linii koloru w tym smaku. Jego składowa koloru wzdłuż
tej linii ma moduł równy całej gęstości. Do skasowania koloru pozostałe
smaki musiałyby mieć co najmniej tak wielką łączną gęstość. Niosą one
jednak ładunek przeciwnego znaku i uniemożliwiłyby przeniesienie danego
niezerowego ładunku netto.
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
open SeedCore.V5.Product

theorem spin_nonneg (p : DiracSpinor) : 0 ≤ diracDensity p := by
  unfold diracDensity normSq
  positivity

theorem charge_le_number {u : SeedPair} (hu : normSq u = 1) (X : IsoSpinor) :
    jrChargeDensity u 1 X ≤ jrDensity X := by
  rw [← mix_unmix hu X,jrChargeDensity_mix hu,jrDensity_mix hu,one_mul]
  linarith [spin_nonneg (unmix u X).1]

theorem pure_saturates {u : SeedPair} (hu : normSq u = 1) (p : DiracSpinor) :
    jrChargeDensity u 1 (mix u p 0) = -jrDensity (mix u p 0) := by
  rw [jrChargeDensity_mix hu,jrDensity_mix hu,(spin_zero_iff _).mpr rfl]
  ring

variable {ι : Type} {s : ℝ} {d : Model ι} {L : ι → RealFibre}

/-- Nie trzeba zakładać, że istnieje choć jeden smak o właściwym
znaku. Przy jego braku każdy niezerowy spinor daje wymagany test. -/
theorem one_support_pure (hs : s ≠ 0) (hφ : ∀ i, IntertwinesPhase s (d.Q i) (L i))
    (h : ¬∃ i j, i ≠ j ∧ d.Q i = s ∧ d.Q j = s) :
    ∃ (p : DiracSpinor) (u : SeedPair), p ≠ 0 ∧ normSq u = 1 ∧
      ∀ i, d.Q i = s → ∃ v, L i p = mix u v 0 := by
  by_cases he : ∃ i, d.Q i = s
  · obtain ⟨i,hi⟩ := he
    have hh := hφ i
    rw [hi] at hh
    obtain ⟨B,hB⟩ := IntertwinesPhase.complex hh hs
    obtain ⟨p,hp,u,v,hu,hv⟩ := pencil_pure B
    refine ⟨p,u,hp,hu,fun j hj => ?_⟩
    have heq : i = j := by by_contra hn; exact h ⟨i,j,hn,hi,hj⟩
    subst j
    exact ⟨v,(hB p).symm.trans hv⟩
  · exact ⟨((1,0),0),pole,by simp,pole_unit,fun i hi => (he ⟨i,hi⟩).elim⟩

variable [Fintype ι]

theorem real_multiplicity (hs : s ≠ 0) (hφ : ∀ i, IntertwinesPhase s (d.Q i) (L i))
    (hc : ∀ p u, normSq u = 1 → (∑ i, jrChargeDensity u 1 (L i p)) = 0)
    (he : ∀ p, d.weight * ∑ i, d.Q i * jrDensity (L i p) = s * diracDensity p) :
    ∃ i j, i ≠ j ∧ d.Q i = s ∧ d.Q j = s := by
  by_contra hn
  obtain ⟨p,u,hp,hu,hpure⟩ := one_support_pure hs hφ hn
  have hb (i : ι) :
      s * (d.Q i * jrDensity (L i p)) ≤ -(s*s) * jrChargeDensity u 1 (L i p) := by
    by_cases hz : L i p = 0
    · simp [hz,(density_zero_iff _).mpr rfl,jrChargeDensity,jrInner,diracInner,pairInner]
    rcases IntertwinesPhase.sign (hφ i) hz with hi | hi
    · obtain ⟨v,hv⟩ := hpure i hi
      rw [hi,hv,pure_saturates hu,neg_mul_neg,mul_assoc]
    · rw [hi,← mul_assoc,mul_neg,neg_mul,neg_mul,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (charge_le_number hu _) (mul_self_nonneg _)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [← Finset.mul_sum,← Finset.mul_sum,hc p u hu,mul_zero] at ht
  have hz : s*s * diracDensity p ≤ 0 := by
    rw [mul_assoc, ← he, ← mul_assoc, mul_comm s, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos d.positive.le ht
  exact (mul_pos (mul_self_pos.mpr hs) ((spin_nonneg p).lt_of_ne
    (Ne.symm (mt (spin_zero_iff p).mp hp)))).not_ge hz

end SeedCore.V5.ChargeC
