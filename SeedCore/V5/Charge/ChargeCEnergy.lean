import SeedCore.V5.Charge.ChargeCJR
import SeedCore.V5.Charge.ChargeCProduct
import SeedCore.V5.YangMills.B1RestrictSpin

/-!
# Od niezmienniczości energii do symetrii całego operatora

Dla unitarnej transformacji pojedynczego włókna wykorzystujemy
pochodną energii względem dowolnej wariacji spinora z SeedCore.V5.
Niezmienniczość rzeczywistej energii dla wszystkich konfiguracji
wystarcza, aby wyprowadzić komutowanie z hamiltonianem JR.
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
open SeedCore.V5.B1Restrict (spinPair spinPair_separates jrEnergy_spin_derivative)

variable {n : Fin 3 → ℕ} {R : ℝ → Internal}

def pointwise (T : Internal) (Ψ : DoubletField n) : DoubletField n := fun x => T (Ψ x)

theorem pointwise_affine (T : Internal) (Ψ V : DoubletField n) (s : ℝ) :
    pointwise T (Ψ + s • V) = pointwise T Ψ + s • pointwise T V := by
  funext x
  simp only [pointwise, Pi.add_apply, Pi.smul_apply, map_add, ← Complex.coe_smul, map_smul]

theorem RealAction.pointwise_onto (hr : RealAction R) (t : ℝ) :
    Function.Surjective (pointwise (R t) (n := n)) := by
  intro V
  exact ⟨pointwise (R (-t)) V, funext fun x => by
    change R t (R (-t) (V x)) = V x
    rw [← hr.add, add_neg_cancel, hr.start]⟩

theorem RealAction.spin_pair (hr : RealAction R) (t : ℝ) (V W : DoubletField n) :
    spinPair (pointwise (R t) V) (pointwise (R t) W) = spinPair V W := by
  simp only [spinPair, pointwise, hr.unitary]

variable [∀ a, NeZero (n a)] {m r g : ℝ}

/-- Tylko hermitowskość Higgsa i unitarność działania na materii.
Na tym etapie macierze łączy mogą być dowolne. -/
theorem energy_to_operator (hr : RealAction R) (t : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (he : ∀ Ψ, jrEnergy m r g U Φ (pointwise (R t) Ψ) = jrEnergy m r g U Φ Ψ)
    (Ψ : DoubletField n) :
    pointwise (R t) (jrDiracH m r g U Φ Ψ) = jrDiracH m r g U Φ (pointwise (R t) Ψ) := by
  apply spinPair_separates
  intro V
  obtain ⟨W,rfl⟩ := hr.pointwise_onto t V
  rw [hr.spin_pair]
  have h₁ := jrEnergy_spin_derivative m r g U Φ hΦ Ψ W
  have h₂ := jrEnergy_spin_derivative m r g U Φ hΦ (pointwise (R t) Ψ) (pointwise (R t) W)
  have heq : (fun s : ℝ => jrEnergy m r g U Φ (pointwise (R t) Ψ + s • pointwise (R t) W)) =
      fun s : ℝ => jrEnergy m r g U Φ (Ψ + s • W) := by
    funext s
    rw [← pointwise_affine, he]
  rw [heq] at h₂
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (h₁.unique h₂)

theorem operator_to_energy (hr : RealAction R) (t : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2)
    (hc : ∀ Ψ, pointwise (R t) (jrDiracH m r g U Φ Ψ) = jrDiracH m r g U Φ (pointwise (R t) Ψ))
    (Ψ : DoubletField n) :
    jrEnergy m r g U Φ (pointwise (R t) Ψ) = jrEnergy m r g U Φ Ψ := by
  unfold jrEnergy
  rw [← hc]
  simp only [pointwise, hr.unitary]

/-- Warunek na pole abelowe a = 0 przy stałym parametrze cechowania.
Pozostałe składniki energii, niezależne od Ψ, kasują się na tej warstwie. -/
def EnergySymmetry (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r g : ℝ) (T : Internal) : Prop :=
  ∀ (U : NonAbelianLinks n 2), (∀ a x, IsSU2Mat (U a x)) →
    ∀ Φ : Sites n → Mat2, (∀ x, IsSu2Alg (Φ x)) →
    ∀ Ψ, jrEnergy m r g U Φ (pointwise T Ψ) = jrEnergy m r g U Φ Ψ

theorem energy_symmetry_iff {A : ProductRep} (h : ProductAction A) (t : ℝ) :
    EnergySymmetry n m r g (A 1 t) ↔ NormalForm m r g (A 1 t) := by
  rw [← jr_centralizer n]
  constructor
  · intro he
    exact ⟨h.commute t, fun U hU Φ hΦ Ψ x => congrFun
      (energy_to_operator h.real t U Φ (fun y => (hΦ y).1) (he U hU Φ hΦ) Ψ) x⟩
  · rintro ⟨_,hc⟩ U hU Φ hΦ
    exact operator_to_energy h.real t U Φ fun Ψ => funext (hc U hU Φ hΦ Ψ)

end SeedCore.V5.ChargeC
