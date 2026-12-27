import SeedCore.V5.Sector.UniHiggsBandsRate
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

theorem base_rate (c : Couplings) (b : Mode) (hq : q ≠ 0) (x : Site) :
    rate c b q x (seed q) = first (c.m+c.r) c.gY b := by
  simp only [rate,sourceRate,seed,one_deriv hq c,two_deriv hq c]
  rcases signs x with h|h <;> cases b <;>
    simp [momentRate,one,two,plus,minus,h,pole,lower,raw,first,massOp,axial,betaSpin,
      diracInner,pairInner,Complex.mul_re,Complex.mul_im] <;> ring

def parallelRate (M y t : ℝ) (b : Mode) (x : Site) : ℝ :=
  let v := firstField b M y t
  momentRate b (one v x) (one (raw b 1 M y v) x)
def reverseRate (M y t : ℝ) (b : Mode) (x : Site) : ℝ :=
  let v := otherField b M y t
  momentRate b (two v x) (two (raw b (-1) M (-y) v) x)

theorem flow_parallel (M y t : ℝ) (b : Mode) (x : Site) (h : b = .scalar ∨ M = 0) :
    parallelRate M y t b x = 8*(M+y)*t := by
  rcases h with rfl|hM
  all_goals
    try subst M; cases b
  all_goals
    simp [parallelRate,firstField,momentRate,one,plus,pole,raw,massOp,axial,betaSpin,
      diracInner,pairInner,Complex.mul_re,Complex.mul_im,Complex.real_smul]
    ring

theorem flow_reverse (M y t : ℝ) (b : Mode) (x : Site) (h : b = .scalar ∨ M = 0) :
    reverseRate M y t b x = 8*(M-y)*t := by
  rcases h with rfl|hM
  all_goals
    try subst M; cases b
  all_goals
    rcases signs x with e|e <;>
      simp [reverseRate,otherField,momentRate,two,minus,e,lower,raw,massOp,axial,betaSpin,
        diracInner,pairInner,Complex.mul_re,Complex.mul_im,Complex.real_smul] <;> ring

theorem quadratic_tangent (hq : q ≠ 0) (h : b = .scalar ∨ c.m+c.r = 0) (x : Site) :
    rate c b q x ∘ tangent c b q (seed q) = fun t => (16*c.gY^2)*t := by
  funext t
  obtain ⟨hP,hD,hA,hφ⟩ := turn_tangent hq c b t
  rw [Function.comp_apply,rate,hP,hD,hA,hφ]
  simp only [sourceRate,one_deriv hq c,two_deriv hq c]
  change c.gY * (parallelRate (c.m+c.r) c.gY t b x - reverseRate (c.m+c.r) c.gY t b x) = _
  rw [flow_parallel _ _ _ _ _ h,flow_reverse _ _ _ _ _ h]
  ring

end Bands

end SeedCore.V5.Response
