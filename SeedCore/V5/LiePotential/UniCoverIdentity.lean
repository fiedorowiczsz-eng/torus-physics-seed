import SeedCore.V5.LiePotential.LieAFlow
import SeedCore.V5.LiePotential.BchACentral
import SeedCore.V5.LiePotential.BchANoAction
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

end SeedCore.V5.Product

namespace SeedCore.V5.Geometry

open SeedCore.V5.BchA (Lifts)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q : ℝ} {a b : Fin 3}

/-- Identification of the Hermitian potential convention in I(a) and
I(b). The opposite sign is obtained by replacing q by -q. -/
theorem exponential (q : ℝ) (A : Color) : LieA.transport q A = BchA.link q A := by
  rw [LieA.transport,BchA.link,mul_smul,Complex.coe_smul]

omit [∀ a, NeZero (n a)] in
theorem links (q : ℝ) (A : Electric n) : LieA.links q A = BchA.project q A :=
  funext fun _ => funext fun _ => exponential q _

theorem magnetic (A : Electric n) : LieA.magEnergy A = BchA.energy A := rfl

theorem coupling (c : Couplings) (g : Gauge n) (w : Fields n) :
    LieA.couplingEnergy c (gaugeFields g w) = LieA.couplingEnergy c w := by
  have hw : wilson (gaugeFields g w).1 = wilson w.1 := by
    simp only [wilson,gaugeFields_apply,wilsonPlaquetteAction_gauge_invariant g.val g.unitary]
  have h := bosonic_gauge c g w
  rw [bosonic,bosonic,hw,add_assoc,add_assoc] at h
  rw [LieA.couplingEnergy,LieA.couplingEnergy,matter_gauge,add_left_cancel h]

/-- Every nonmagnetic coordinate is transformed in the usual local
representation. The choice of logarithms B may depend on the entire
phase point. This does not assume a continuous selection. -/
def candidate (q : ℝ) (g : Gauge n) (s : LieA.Space n) (B : Electric n) : LieA.Space n :=
  let w := gaugeFields g (LieA.bundled q s.1)
  (((B,w.2.1),w.2.2),gaugeMom g s.2)

theorem bundle (g : Gauge n) (s : LieA.Space n) (B : Electric n)
    (h : Lifts q g s.1.1.1 B) :
    LieA.bundled q (candidate q g s B).1 = gaugeFields g (LieA.bundled q s.1) := by
  refine Prod.ext ?_ rfl
  change LieA.links q B = nonAbelianGaugeTransform g.val (LieA.links q s.1.1.1)
  rw [links,links]
  exact h

theorem difference (c : Couplings) (g : Gauge n) (s : LieA.Space n) (B : Electric n)
    (h : Lifts q g s.1.1.1 B) :
    LieA.energy c q (candidate q g s B) - LieA.energy c q s =
      BchA.energy B - BchA.energy s.1.1.1 := by
  rw [LieA.energy,LieA.energy,LieA.potentialEnergy,LieA.potentialEnergy,
    bundle g s B h,coupling,kinetic,kinetic,magnetic,magnetic]
  change metric (gaugeMom g s.2) (gaugeMom g s.2) / 2 + (BchA.energy B + _) - _ = _
  rw [metric_gauge]
  ring

end SeedCore.V5.Geometry
