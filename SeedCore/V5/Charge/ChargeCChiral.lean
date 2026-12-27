import SeedCore.V5.Charge.ChargeCNoGo

/-!
# Realizacja luki chiralnej, m = r = g = 0

Dwa ładunki są ładunkami dwóch składników Weyla. Każdy z nich nadal
działa na pełny dublet izospinu. Podajemy operator kowariantny lokalnie
i jego energię, co zabezpiecza przed interpretacją luki jako wyłącznie
przypadkowego komutowania przy zerowym polu.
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
open SeedCore.V5.B1YM (Color)

def weylRep (l d : ℝ) : ProductRep := fun G t =>
  (chiralAction l d t).comp (colourLinear G)

theorem weyl_formula (l d : ℝ) (G : Mat2) (t : ℝ) (X : IsoSpinor) :
    weylRep l d G t X = chiralAction l d t (isoActSpinor G X) := rfl

theorem weyl_part (l d : ℝ) : weylRep l d 1 = chiralAction l d := by
  funext t
  apply LinearMap.ext
  intro X
  rw [weyl_formula,actSpinor_one]

theorem weyl_product (l d : ℝ) : ProductAction (weylRep l d) := by
  have hr := chiral_action_real l d
  constructor
  · intro G _ X
    rw [weyl_formula, hr.start]
  · intro G H hG _ s t X
    have hc : ColourEquivariant (chiralAction l d t) := chiral_colour _ _
    rw [weyl_formula, actSpinor_mul, hr.add, hc _ hG, weyl_formula, weyl_formula]
  · rw [weyl_part]
    exact hr.unitary
  · rw [weyl_part]
    exact hr.cont

theorem weyl_components (l d : ℝ) (G : Mat2) (t : ℝ) (X : IsoSpinor) (i : Fin 2) :
    (weylRep l d G t X i).1 = (vectorRep l G t X i).1 ∧
    (weylRep l d G t X i).2 = (vectorRep d G t X i).2 := by
  simp only [weyl_formula, chiralAction, chiral_apply, onSpin, weylScale, vector_formula,
    Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, and_self]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def weylH (l d : ℝ) (U : NonAbelianLinks n 2) (a : LinkArray n)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) : IsoSpinor := fun i =>
  ((jrDiracH 0 0 0 (productLinks l U a) Φ Ψ x i).1,
   (jrDiracH 0 0 0 (productLinks d U a) Φ Ψ x i).2)

theorem weyl_at_zero (l d : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) :
    weylH l d U 0 Φ Ψ x = jrDiracH 0 0 0 U Φ Ψ x := by
  funext i
  simp only [weylH, product_zero_field]

/-- Brak mieszania Weyla dla każdego łącza, bez założenia osiowości. -/
theorem massless_components (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) (i : Fin 2) :
    jrDiracH 0 0 0 U Φ Ψ x i =
      (jrWeylKin 1 U (fun y j => (Ψ y j).1) x i,
        jrWeylKin (-1) U (fun y j => (Ψ y j).2) x i) := by
  simp [jrDiracH]

theorem weyl_covariance (l d : ℝ) (G : GaugeField n 2) (hG : ∀ x, IsSU2Mat (G x))
    (χ : Sites n → ℝ) (U : NonAbelianLinks n 2) (a : LinkArray n)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) :
    weylH l d (nonAbelianGaugeTransform G U) (gaugeLinks χ a)
      (fun y => G y * Φ y * (G y)ᴴ) (fun y => weylRep l d (G y) (χ y) (Ψ y)) x =
    weylRep l d (G x) (χ x) (weylH l d U a Φ Ψ x) := by
  funext i
  have hc (q : ℝ) := congrFun (product_jr_covariance 0 0 0 q G hG χ U a Φ Ψ x) i
  apply Prod.ext
  · simpa only [weylH, massless_components, weyl_formula, chiralAction, chiral_apply, onSpin,
      weylScale, vector_formula, actSpinor_apply, Prod.smul_fst, Prod.fst_add, Pi.smul_apply] using
      congrArg Prod.fst (hc l)
  · simpa only [weylH, massless_components, weyl_formula, chiralAction, chiral_apply, onSpin,
      weylScale, vector_formula, actSpinor_apply, Prod.smul_snd, Prod.snd_add, Pi.smul_apply] using
      congrArg Prod.snd (hc d)

def weylEnergy (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (l d : ℝ) : Energy n :=
  fun U a Φ Ψ => ∑ x, (jrInner (Ψ x) (weylH l d U a (fun y => (Φ y).val) Ψ x)).re

theorem weyl_standard (l d : ℝ) :
    StandardEnergy 0 0 0 (weylRep l d) (fun _ V => V) (weylEnergy n l d) := by
  constructor
  · intro U _ Φ
    exact ⟨0,fun Ψ => by simp only [weylEnergy, weyl_at_zero, zero_add, jrEnergy]⟩
  · intro U _ a Φ Ψ χ
    unfold weylEnergy
    refine Finset.sum_congr rfl fun x _ => ?_
    have he := weyl_covariance l d (fun _ => 1) (fun _ => identity_su2) χ U a
      (fun y => (Φ y).val) Ψ x
    have hu : nonAbelianGaugeTransform (fun _ => 1) U = U := by
      funext b y
      simp [nonAbelianGaugeTransform]
    rw [hu] at he
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
    rw [he, (weyl_product l d).unitary]

end SeedCore.V5.ChargeC
