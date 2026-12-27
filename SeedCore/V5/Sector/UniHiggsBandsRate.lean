import SeedCore.V5.Sector.UniHiggsBandsData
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

namespace SeedCore.V5.Response

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.V5.Polynomial (Measured measured_iff reading)
open Filter Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q a : ℝ}

namespace Bands

open SeedCore.V5.LightU (Site after_one after_two)

def raw (b : Mode) (s M y : ℝ) (v : SeedPair) : SeedPair :=
  let w : SeedPair := match b with
    | .chiral => (-Complex.I*v.2,Complex.I*v.1)
    | .scalar => (v.2,v.1)
  (-Complex.I) • (((s:ℂ)*v.1+(M:ℂ)*v.2, -(s:ℂ)*v.2+(M:ℂ)*v.1) + (y:ℂ) • w)

theorem one_deriv (hq : q ≠ 0) (c : Couplings) (b : Mode) (v : SeedPair) (x : Site) :
    (-Complex.I) • radialDW b c.m c.r c.gY (-q) (startA q) 1 (one v) x =
      one (raw b 1 (c.m+c.r) c.gY v) x := by
  simp only [radialDW,diracWilsonH,one,kin_plus hq,mass_plus hq]
  cases b <;> simp [raw,plus,massOp,axial,betaSpin]

theorem two_deriv (hq : q ≠ 0) (c : Couplings) (b : Mode) (v : SeedPair) (x : Site) :
    (-Complex.I) • radialDW b c.m c.r (-c.gY) q (startA q) 1 (two v) x =
      two (raw b (-1) (c.m+c.r) (-c.gY) v) x := by
  simp only [radialDW,diracWilsonH,two,kin_minus hq,mass_minus hq]
  cases b <;> simp [raw,minus,massOp,axial,betaSpin] <;> ring_nf <;> simp

def first (M y : ℝ) : Mode → ℝ
  | .chiral => -8*y*M
  | .scalar => 0

def firstField (b : Mode) (M y t : ℝ) := pole + t • raw b 1 M y pole
def otherField (b : Mode) (M y t : ℝ) := lower + t • raw b (-1) M (-y) lower

theorem turn_tangent (hq : q ≠ 0) (c : Couplings) (b : Mode) (t : ℝ) :
    let w := tangent c b q (seed q) t
    w.1.1 = one (firstField b (c.m+c.r) c.gY t) ∧
    w.1.2 = two (otherField b (c.m+c.r) c.gY t) ∧
    w.2.1.1 = startA q ∧ w.2.2.1 = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · funext x
    change one pole x + t • ((-Complex.I) • radialDW b c.m c.r c.gY (-q)
      (startA q) 1 (one pole) x) = _
    rw [one_deriv hq c]
    rfl
  · funext x
    change two lower x + t • ((-Complex.I) • radialDW b c.m c.r (-c.gY) q
      (startA q) 1 (two lower) x) = _
    rw [two_deriv hq c]
    simp [otherField,two,minus,Complex.real_smul]
    ring_nf
    simp
  · change startA q + t • (-(0 : LinkArray twoSites)) = _
    simp
  · change (1 : Site → ℝ) + t • (0 : Site → ℝ) = _
    simp

end Bands

end SeedCore.V5.Response
