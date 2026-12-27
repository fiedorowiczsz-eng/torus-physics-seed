import SeedCore.V5.Charge.ChargeCExact

/-!
# Wariacja energii dla transportu rozdzielającego przestrzenie własne

Dla wszystkich łączy, dowolnego potencjału rzeczywistego i obu
macierzy Yukawy sprawdzamy, że operator kowariantny jest rzeczywiście
operatorem materii z pochodnej energii. Waga przy energii i przy
iloczynie spinorów po zróżniczkowaniu jest ta sama.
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
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model Unit}
variable {T : Sites n → Internal}

omit [∀ a, NeZero (n a)] in
theorem spectral_affine (T : Sites n → Internal) (Ψ V : DoubletField n) (s : ℝ) :
    spectralField T (Ψ + s • V) = spectralField T Ψ + s • spectralField T V := by
  funext x
  simp only [spectralField,Pi.add_apply,Pi.smul_apply,map_add,← Complex.coe_smul,map_smul]

theorem graded_spin_pair
    (h : PointwiseCommutant (massOp d.mode) d.c.m d.c.r (d.y ()) T)
    (hg : ∀ x, Grading (T x)) (q : ℝ) (U : Links n) (A : LinkArray n)
    (Φ : Scalar n) (Ψ V : DoubletField n) :
    spinPair V (gradedH (massOp d.mode) d.c.m d.c.r (d.y ()) q T U A (asMatrices Φ) Ψ) =
      spinPair (spectralField T V) (op d.mode d.c.m d.c.r (d.y ()) (productLinks q U A) Φ
        (spectralField T Ψ)) +
      spinPair (spectralField (-T) V) (op d.mode d.c.m d.c.r (d.y ()) (productLinks (-q) U A) Φ
        (spectralField (-T) Ψ)) := by
  unfold spinPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨hp,hn⟩ := graded_output (pointwise_iff.mp h).blocks (mass_linear d.mode) hg
    q U A (asMatrices Φ) (fun y => (Φ y).property) Ψ x
  rw [← (hg x).pair,hp,hn,Complex.add_re]
  rfl

theorem op_variation (d : Model Unit) (U : Links n) (Φ : Scalar n) (Ψ V : DoubletField n) :
    HasDerivAt (fun t : ℝ => spinPair (Ψ + t • V)
      (op d.mode d.c.m d.c.r (d.y ()) U Φ (Ψ + t • V)))
      (2 * spinPair V (op d.mode d.c.m d.c.r (d.y ()) U Φ Ψ)) 0 := by
  have he (W : DoubletField n) :
      spinPair W (op d.mode d.c.m d.c.r (d.y ()) U Φ W) =
        jrEnergy d.c.m d.c.r 0 U (asMatrices Φ) W + onsiteSum d Φ W := by
    simp only [spinPair,op,Pi.add_apply,jrInner_add,Complex.add_re,Finset.sum_add_distrib,
      jrEnergy,onsiteSum]
  simp only [he]
  exact product_rate d U Φ Ψ V

theorem graded_variation
    (h : PointwiseCommutant (massOp d.mode) d.c.m d.c.r (d.y ()) T)
    (hg : ∀ x, Grading (T x)) (q : ℝ) (U : Links n) (A : LinkArray n)
    (Φ : Scalar n) (Ψ V : DoubletField n) :
    HasDerivAt (fun t : ℝ => d.weight *
      gradedEnergy (massOp d.mode) d.c.m d.c.r (d.y ()) q T U A (asMatrices Φ) (Ψ + t • V))
      (d.weight * (2 * spinPair V
        (gradedH (massOp d.mode) d.c.m d.c.r (d.y ()) q T U A (asMatrices Φ) Ψ))) 0 := by
  have hp := op_variation d (productLinks q U A) Φ (spectralField T Ψ) (spectralField T V)
  have hn := op_variation d (productLinks (-q) U A) Φ (spectralField (-T) Ψ) (spectralField (-T) V)
  simp only [gradedEnergy,graded_spin_pair h hg,spectral_affine,mul_add]
  simpa only [mul_add] using (hp.fun_add hn).const_mul d.weight

end SeedCore.V5.ChargeC
