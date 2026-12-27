import SeedCore.V5.Charge.ChargeCJR
import SeedCore.V5.Charge.ChargeCTransport
import SeedCore.V5.Charge.ChargeCGauss
import SeedCore.V5.Unification.UniData

/-!
# Komutant i więzy wspólnego modelu architektury III

Używamy wprost obu trybów operatora Product.op, z parametrami
Model.y i Model.Q. Dla jednego smaku dodatnia normalizacja zmienia
wartość źródła, ale nie warunek konieczny i wystarczający na torusie.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

omit [∀ a, NeZero (n a)] in
/-- Wspólny model ma dokładnie transport użyty w product_jr_covariance. -/
theorem parallel_product (q : ℝ) (U : Links n) (A : LinkArray n) :
    parallelLink q U A = productLinks q U A := rfl

/-- Operator w obu trybach, także z dowolnym niezerowym potencjałem.
Do konieczności wystarczy a = 0. Odwrotność działa dla dowolnych łączy. -/
theorem product_centralizer (b : Mode) (m r y q : ℝ) (T : Internal) :
    (ColourEquivariant T ∧ ∀ U : Links n, (∀ a x, IsSU2Mat (U a x)) →
      ∀ (A : LinkArray n) (Φ : Scalar n) (Ψ : DoubletField n) (x : Sites n),
      T (op b m r y (parallelLink q U A) Φ Ψ x) =
        op b m r y (parallelLink q U A) Φ (fun z => T (Ψ z)) x) ↔
      NormalForm m r y T := by
  have hl : SpinLinear (massOp b) := by
    cases b
    · exact axial_linear
    · exact betaSpin_linear
  have hm : MixesWeyl (massOp b) := by
    cases b
    · exact axial_mixes
    · exact beta_mixes
  rw [← symmetry_iff_normal (n := n) hl hm]
  constructor
  · rintro ⟨hc,he⟩
    refine ⟨hc,fun U hU Φ hΦ Ψ x => ?_⟩
    have e := he U hU 0 (fun z => ⟨Φ z,hΦ z⟩) Ψ x
    rw [parallel_product, product_zero_field] at e
    exact e
  · intro h
    exact ⟨h.1,fun U _ A Φ Ψ x =>
      h.blocks.full (parallelLink q U A) (asMatrices Φ) (fun z => (Φ z).property) Ψ x⟩

/-- Ładunek wspólny dla zespolonych amplitud w obrębie jednego smaku.
Dla Yukawy ważne jest efektywne sprzężenie, a nie samo gY. -/
theorem model_scalar_charge {ι : Type} (d : Model ι) (i : ι) {Q : Internal}
    (hc : ColourEquivariant Q) (hh : HermitianCharge Q)
    (hnd : d.c.m ≠ 0 ∨ d.c.r ≠ 0 ∨ d.y i ≠ 0)
    (he : ∀ U : Links n, (∀ a x, IsSU2Mat (U a x)) →
      ∀ (A : LinkArray n) (Φ : Scalar n) (Ψ : DoubletField n) (x : Sites n),
      Q (op d.mode d.c.m d.c.r (d.y i) (parallelLink (d.Q i) U A) Φ Ψ x) =
        op d.mode d.c.m d.c.r (d.y i) (parallelLink (d.Q i) U A) Φ (fun z => Q (Ψ z)) x) :
    ∃! q : ℝ, ∀ X, Q X = (q : ℂ) • X :=
  real_scalar_generator ((product_centralizer (n := n) d.mode d.c.m d.c.r (d.y i) (d.Q i) Q).mp
    ⟨hc,he⟩) hh hnd

/-- Arytmetyka pojedynczego smaku z wagą z rzeczywistej energii.
Oba kierunki równoważności dotyczą samej części abelowej. -/
theorem model_single_iff (d : Model Unit) (s : World n Unit) :
    (∀ x, gaussR d s x = 0) ↔ divergence s.2.2 = 0 ∧ (d.Q () = 0 ∨ s.1.2.2 () = 0) := by
  let q := d.weight * d.Q ()
  have he : gaussR d s = abelianGauss (chiral (q : ℂ) (q : ℂ)) (s.1.2.2 ()) s.2.2 := by
    funext x
    rw [abelianGauss,scalar_density]
    simp [gaussR,q,mul_assoc]
  have hz : q = 0 ↔ d.Q () = 0 := by
    simp only [q,mul_eq_zero,d.positive.ne',false_or]
  have hc : (∀ x, gaussR d s x = 0) ↔ gaussR d s = 0 :=
    ⟨fun h => funext h,fun h x => congrFun h x⟩
  rw [hc,he,single_gauss_iff,hz]

end SeedCore.V5.ChargeC
