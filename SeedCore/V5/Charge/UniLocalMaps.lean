import SeedCore.V5.Charge.UniRankSharp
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

theorem signed_jump (r s : ℝ) (a : Fin 3) (p : DiracSpinor) :
    hop r s a p = ((1 + s : ℝ) / 2 : ℝ) • hop r 1 a p +
      ((1 - s : ℝ) / 2 : ℝ) • hop r (-1) a p := by
  rw [← Complex.coe_smul,← Complex.coe_smul]
  apply Prod.ext <;>
    simp only [hop,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_ofNat] <;> module

theorem hopping_iff (r : ℝ) (T : DiracSpinor →ₗ[ℂ] DiracSpinor) :
    (∀ a s p, T (hop r s a p) = hop r s a (T p)) ↔
    (∀ a p, T (hop r 1 a p) = hop r 1 a (T p)) ∧
    (∀ a p, T (hop r (-1) a p) = hop r (-1) a (T p)) := by
  constructor
  · intro h
    exact ⟨fun a => h a 1,fun a => h a (-1)⟩
  · rintro ⟨hf,hb⟩ a s p
    rw [signed_jump r s a p,← Complex.coe_smul,← Complex.coe_smul,map_add,
      map_smul,map_smul,hf,hb,Complex.coe_smul,Complex.coe_smul,← signed_jump]

theorem real_character_injective {q p : ℝ}
    (h : ∀ t : ℝ, fourierPhase (q*t) = fourierPhase (p*t)) : q = p := by
  by_contra hn
  let t := Real.pi / (q-p)
  have he : fourierPhase (q*t - p*t) = 1 := by
    unfold fourierPhase at *
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,h]
    exact div_self (Complex.exp_ne_zero _)
  have hp : q*t - p*t = Real.pi := by
    rw [← sub_mul]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr hn)
  rw [hp,fourierPhase,Complex.exp_pi_mul_I] at he
  norm_num at he

theorem charged_iff (q Q : ℝ) (T : DiracSpinor →ₗ[ℂ] DiracSpinor) :
    (∀ p, (Q : ℂ) • T p = (q : ℂ) • T p) ↔
    ∀ (t : ℝ) p, fourierPhase (Q*t) • T p = T (fourierPhase (q*t) • p) := by
  constructor
  · intro h t p
    rw [map_smul]
    by_cases hz : T p = 0
    · simp [hz]
    have he : (Q : ℂ) = q := smul_left_injective ℂ hz (h p)
    rw [Complex.ofReal_injective he]
  · intro h p
    by_cases hz : T p = 0
    · simp [hz]
    have he : Q = q := real_character_injective fun t =>
      smul_left_injective ℂ hz ((h t p).trans (map_smul T _ _))
    rw [he]

variable {ι : Type} [Fintype ι]

/-- Constructor using the physical two hops and exact finite phases. -/
def ofLocalMaps {Q : ι → ℝ} {q r : ℝ}
    (T : ι → Fin 2 → DiracSpinor →ₗ[ℂ] DiracSpinor)
    (hQ : ∀ i j (t : ℝ) p, fourierPhase (Q i*t) • T i j p = T i j (fourierPhase (q*t) • p))
    (hf : ∀ i j a p, T i j (hop r 1 a p) = hop r 1 a (T i j p))
    (hb : ∀ i j a p, T i j (hop r (-1) a p) = hop r (-1) a (T i j p))
    (live : ∃ i, (fun j => T i j poleUp) ≠ 0)
    (hz : ∀ p, ∑ i, charge (fun j => T i j p) = 0) : FibreEmbedding Q q r :=
  ⟨T,fun i j => (charged_iff _ _ _).mpr (hQ i j),
    fun i j => (hopping_iff _ _).mpr ⟨hf i j,hb i j⟩,live,hz⟩

end SeedCore.V5.Product
