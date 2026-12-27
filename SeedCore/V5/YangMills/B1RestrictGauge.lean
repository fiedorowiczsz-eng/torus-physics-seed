import SeedCore.V5.YangMills.B1RestrictWard
import SeedCore.V5.YangMills.B1RestrictCanonical

/-!
# Kowariancja pełnego więzu z tłem zewnętrznym

Sprawdzamy każdy test algebry, również dla ruchomego Higgsa i dla
nieosiowego pędu. Pole tła podlega tej samej lokalnej zmianie ramy co Φ.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


namespace Gauge

variable {n : Fin 3 → ℕ} {S T : Mat2}

def ad (S K : Mat2) : Mat2 := S * K * Sᴴ

def sites (G : GaugeField n 2) (H : Sites n → Mat2) : Sites n → Mat2 :=
  fun x => ad (G x) (H x)

def edges (G : GaugeField n 2) (F : NonAbelianLinks n 2) : NonAbelianLinks n 2 :=
  fun a x => ad (G x) (F a x)

def spin (G : GaugeField n 2) (Y : DoubletField n) : DoubletField n :=
  fun x => isoActSpinor (G x) (Y x)

theorem adj_unitary (hS : IsUnitaryMat S) : IsUnitaryMat Sᴴ := by
  simpa only [IsUnitaryMat, Matrix.conjTranspose_conjTranspose] using And.intro hS.2 hS.1

theorem ad_inv (hS : IsUnitaryMat S) (K : Mat2) : ad S (ad Sᴴ K) = K := by
  simp only [ad,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hS.2,Matrix.mul_one,← Matrix.mul_assoc,hS.2,Matrix.one_mul]

theorem ad_product (hS : IsUnitaryMat S) (K H : Mat2) : ad S K * ad S H = ad S (K * H) := by
  simp only [ad,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Sᴴ S,hS.1,Matrix.one_mul]

theorem ad_difference (S K H : Mat2) : ad S K - ad S H = ad S (K - H) := by
  rw [ad,ad,ad,Matrix.mul_sub,Matrix.sub_mul]

theorem ad_scale (S K : Mat2) (z : ℂ) : z • ad S K = ad S (z • K) := by
  rw [ad,ad,Matrix.mul_smul,Matrix.smul_mul]

theorem ad_pair (hS : IsUnitaryMat S) (K H : Mat2) :
    colourPair (ad S K) (ad S H) = colourPair K H := by
  rw [colourPair,ad_product hS,ad,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    hS.1,Matrix.one_mul]
  rfl

theorem ad_density (hS : IsUnitaryMat S) (K : Mat2) (Y : IsoSpinor) :
    colourDensity (ad S K) (isoActSpinor S Y) = colourDensity K Y := by
  rw [colourDensity,ad,← actSpinor_mul,Matrix.mul_assoc,hS.1,Matrix.mul_one,
    actSpinor_mul,jrInner_unitary hS]
  rfl

theorem transport (hT : IsUnitaryMat T) (S V K : Mat2) :
    (S * V * Tᴴ) * ad T K * (S * V * Tᴴ)ᴴ = ad S (V * K * Vᴴ) := by
  simp only [ad,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Tᴴ T,hT.1,Matrix.one_mul,← Matrix.mul_assoc Tᴴ T,hT.1,Matrix.one_mul]

variable [∀ a, NeZero (n a)] {G : GaugeField n 2}

theorem divergence_gauge (hG : ∀ x, IsUnitaryMat (G x)) (U F : NonAbelianLinks n 2)
    (x : Sites n) (K : Mat2) :
    colourDivergence (nonAbelianGaugeTransform G U) (edges G F) (ad (G x) K) x =
      colourDivergence U F K x := by
  unfold colourDivergence
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : after a (before a x) = x := (translation a).apply_symm_apply x
  rw [edges,ad_pair (hG x),nonAbelianGaugeTransform,he,transport (hG x),edges,
    ad_pair (hG (before a x))]

def residual (q : ℝ) (B : Sites n → Mat2) (U F : NonAbelianLinks n 2)
    (H P : Sites n → Mat2) (Y : DoubletField n) (x : Sites n) (K : Mat2) : ℝ :=
  colourDivergence U F K x - q * colourPair (P x) (Complex.I • (K * H x - H x * K)) +
    q * (colourDensity K (Y x) + colourPair K (B x))

theorem residual_gauge (hG : ∀ x, IsUnitaryMat (G x)) (q : ℝ) (B : Sites n → Mat2)
    (U F : NonAbelianLinks n 2) (H P : Sites n → Mat2) (Y : DoubletField n)
    (x : Sites n) (K : Mat2) :
    residual q (sites G B) (nonAbelianGaugeTransform G U) (edges G F) (sites G H)
      (sites G P) (spin G Y) x (ad (G x) K) = residual q B U F H P Y x K := by
  simp only [residual,divergence_gauge hG,sites,spin,ad_product (hG x),
    ad_difference,ad_scale,ad_pair (hG x),ad_density (hG x)]

theorem gauss_gauge_iff (hG : ∀ x, IsUnitaryMat (G x)) (q : ℝ) (B : Sites n → Mat2)
    (U F : NonAbelianLinks n 2) (H P : Sites n → Mat2) (Y : DoubletField n) :
    gaussLaw q (sites G B) (nonAbelianGaugeTransform G U) (edges G F)
      (sites G H) (sites G P) (spin G Y) ↔ gaussLaw q B U F H P Y := by
  constructor
  · intro h x K hK
    exact (residual_gauge hG q B U F H P Y x K).symm.trans (h x _ (conjugate_alg (hG x) hK))
  · intro h x K hK
    have hh := residual_gauge hG q B U F H P Y x (ad (G x)ᴴ K)
    rw [ad_inv (hG x)] at hh
    exact hh.trans (h x _ (conjugate_alg (adj_unitary (hG x)) hK))

end Gauge

end SeedCore.V5.B1Restrict
