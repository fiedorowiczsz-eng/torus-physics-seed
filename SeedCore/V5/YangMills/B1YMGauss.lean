import SeedCore.V5.YangMills.B1YMGauge
import SeedCore.V5.YangMills.B1YMCoupling

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Rzeczywista macierz więzu w każdym wierzchołku. E_a(x) żyje
w ramie x. Przy współrzędnych wejściowych trzeba najpierw użyć transportu
przez sprzężenie U_a(x−a)ᴴ E_a(x−a) U_a(x−a). -/

theorem bracket_gauge {G : Mat2} (h : IsUnitaryMat G) (A B : Color) :
    bracket (adj h A) (adj h B) = adj h (bracket A B) := by
  apply Subtype.ext
  simp only [bracket, adj, conjugate_product h, conjugate_difference, Matrix.mul_smul, Matrix.smul_mul]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def covDivE (U : Links n) (E : Electric n) (x : Sites n) : Mat2 :=
  ∑ a, ((E a x).val - (U a (before a x))ᴴ * (E a (before a x)).val * U a (before a x))

def gauss (s : Phase n) (x : Sites n) : Mat2 :=
  covDivE s.1.1 s.2.1 x - (bracket (s.1.2.1 x) (s.2.2 x)).val - (charge (s.1.2.2 x)).val

def GaussLaw (s : Phase n) : Prop := ∀ x, gauss s x = 0

theorem gauss_color {s : Phase n} (hs : Physical s) (x : Sites n) :
    IsSu2Alg (gauss s x) := by
  change gauss s x ∈ colorSpace
  refine colorSpace.sub_mem (colorSpace.sub_mem ?_ (bracket _ _).property) (charge _).property
  refine colorSpace.sum_mem fun a _ => colorSpace.sub_mem (s.2.1 a x).property ?_
  have h := (adj (isUnitaryMat_conjTranspose (hs.unitary a (before a x)))
    (s.2.1 a (before a x))).property
  simpa only [adj, conjTranspose_conjTranspose] using h

theorem gauss_gauge (g : Gauge n) (s : Phase n) (x : Sites n) :
    gauss (gauge g s) x = g.val x * gauss s x * (g.val x)ᴴ := by
  have hD : covDivE (gauge g s).1.1 (gauge g s).2.1 x =
      g.val x * covDivE s.1.1 s.2.1 x * (g.val x)ᴴ := by
    unfold covDivE
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [gauge_apply, gaugeFields_apply, gaugeMom_apply, adj,
      nonAbelianGaugeTransform, after_before, conjugate_dagger, conjugate_product (g.unitary _),
      conjugate_difference]
  rw [gauss,hD]
  simp only [gauss, gauge_apply, gaugeFields_apply, gaugeMom_apply, bracket_gauge,
    charge_gauge (g.unitary _)]
  simp only [adj, conjugate_difference]

theorem GaussLaw.gauge_transform {s : Phase n} (h : GaussLaw s) (g : Gauge n) :
    GaussLaw (gauge g s) := by
  intro x
  rw [gauss_gauge,h x, Matrix.mul_zero, Matrix.zero_mul]

end SeedCore.V5.B1YM
