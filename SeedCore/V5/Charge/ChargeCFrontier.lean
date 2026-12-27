import SeedCore.V5.Charge.ChargeCSharp
import SeedCore.V5.Charge.ChargeCChiral

/-!
# Granica stosowalności przeszkody

Pytamy o istnienie niezerowego sprzężenia oraz niezerowych danych
z oboma więzami. Nie żądamy przeciwnych ładunków na liniach P,D,
nie zakładamy ewolucji ani nie wprowadzamy półklasycznych antycząstek.
Przy takim sformułowaniu wyjątek chiralny jest warunkiem koniecznym
i wystarczającym.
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
open SeedCore.V5.B1Restrict (gaussLaw)

theorem neutral_higgs : HiggsAction (fun _ X => X) :=
  ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩

theorem active_chiral_charge :
    chiral ((1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have he : (1 : ℂ) • leftProbe = (0 : ℂ) • leftProbe := by
    rw [← Complex.ofReal_one, ← chiral_left _ ((-1 : ℝ) : ℂ), h]
    simp
  exact one_ne_zero (unit_inner_cancel left_unit he)

/-- Warunki reprezentacyjne i dane na jednej warstwie czasu. Do
sprawdzenia części nieabelowej wybrano U = I, Φ = H_pole i oba pędy
nieabelowe równe zero. Używamy oryginalnego gaussLaw z SeedCore.V5. -/
def NeutralSingle (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r g : ℝ) : Prop :=
  ∃ (A : ProductRep) (B : ℝ → SeedCore.V5.B1YM.Color → SeedCore.V5.B1YM.Color)
    (F : Energy n) (Q : Internal) (Ψ : DoubletField n) (E : LinkArray n),
    ProductAction A ∧ HiggsAction B ∧ StandardEnergy m r g A B F ∧ Generates (A 1) Q ∧
    Q ≠ 0 ∧ Ψ ≠ 0 ∧ abelianGauss Q Ψ E = 0 ∧
    gaussLaw 1 0 (fun _ _ => 1) 0 (fun _ => blochHiggs pole) 0 Ψ

theorem neutral_single_iff (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r g : ℝ) :
    NeutralSingle n m r g ↔ m = 0 ∧ r = 0 ∧ g = 0 := by
  constructor
  · rintro ⟨A,B,F,Q,Ψ,E,hA,hB,hF,hg,hQ,hΨ,hG,_⟩
    by_contra hn
    have hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0 := by tauto
    exact hQ ((gauss_dichotomy hA.real (hF.normal hA hB) hnd hg hG).resolve_left hΨ).1
  · rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨Ψ,E,hΨ,hG,hC⟩ :=
      (both_gauss_iff (n := n) 1 (-1) (fun _ _ => 1) (fun _ => blochHiggs pole)).mpr (by norm_num)
    exact ⟨weylRep 1 (-1),fun _ X => X,weylEnergy n 1 (-1),_,Ψ,E,
      weyl_product _ _, neutral_higgs, weyl_standard _ _,
      by rw [weyl_part]; exact chiral_generator 1 (-1),active_chiral_charge,hΨ,hG,hC⟩

end SeedCore.V5.ChargeC
