import SeedCore.V5.EYMH.B4BirkGeometric
import SeedCore.V5.EYMH.B4EYReduction

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Curvature

open SeedCore.V5.B4Birk SeedCore.V5.B4EY
open B4Birk.Axis Set Filter Topology

/-- Radial derivative of minus the determinant of the orbit-space block. -/
def Dr (z : Data) := z.A.dr * z.B.val + z.A.val * z.B.dr + 2*z.X.val*z.X.dr

/-- Curvature only needs the time-time component and the determinant in
a time-independent chart. The shift need not vanish, even on a horizon. -/
structure StationaryJet (z : Data) : Prop where
  a : z.A.dt = 0
  b : z.B.dt = 0
  x : z.X.dt = 0
  tt : z.B.dtt = 0
  tr : z.X.dtr = 0

variable {z : Data}

theorem orbit (h : StationaryJet z) (hd : z.D ≠ 0) :
    z.K = z.A.drr/2 - z.A.dr * Dr z / (4*z.D) := by
  simp [Data.K,Data.R,Data.CC,Data.trace,Data.C,Data.dg,Data.ddg,block,
    h.a,h.b,h.x,h.tt,h.tr,Data.it,Data.ix,Data.F,Dr]
  field_simp
  unfold Data.D
  ring

theorem spheres (h : StationaryJet z) (hd : z.D ≠ 0) :
    z.L = -z.A.dr / z.D + z.A.val * Dr z / (2*z.D^2) := by
  simp [Data.L,Data.H,Data.C,Data.dg,block,h.a,h.b,h.x,Data.it,Data.ix,Data.F,Dr]
  field_simp
  unfold Data.D
  ring

theorem scalar (h : StationaryJet z) (hr : z.Regular) :
    z.scalar = -z.A.drr / z.D + z.A.dr * Dr z / (2*z.D^2) +
      (2*z.A.val * Dr z / z.D^2 - 4*z.A.dr / z.D) / z.rad +
      2 * (1 - z.A.val / z.D) / z.rad^2 := by
  rw [Data.scalar_eq z hr,orbit h hr.lorentz.ne',spheres h hr.lorentz.ne',Data.F]
  field_simp [hr.radius.ne',hr.lorentz.ne']
  ring

theorem identity {A A₁ A₂ N N₁ N₂ : ℝ} (h : StationaryJet z) (hr : z.Regular)
    (ha : A ≠ 0) (hd : z.D = A^2) (hd₁ : Dr z = 2*A*A₁)
    (hg : z.A.val = A^2*N) (hg₁ : z.A.dr = 2*A*A₁*N + A^2*N₁)
    (hg₂ : z.A.drr = 2*(A₁^2 + A*A₂)*N + 4*A*A₁*N₁ + A^2*N₂) :
    z.scalar = scalarR z.rad A A₁ A₂ N N₁ N₂ := by
  rw [scalar h hr,hd,hd₁,hg,hg₁,hg₂,scalarR]
  field_simp [hr.radius.ne']
  ring

end SeedCore.V5.B4Curvature
