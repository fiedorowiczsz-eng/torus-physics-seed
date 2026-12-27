import SeedCore.V5.EYMH.B4StaticCoordinate
import SeedCore.V5.EYMH.B4StaticFactor

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Curvature

open SeedCore.V5.B4Birk SeedCore.V5.B4EY
open B4Birk.Axis Set Filter Topology

/-- The angular coordinates are arbitrary away from the polar axis. -/
def scalarAt (m : Areal) (x : Event) : ℝ := m.contraction x (m.ricciTensor x)

def frame (f : Fields) (x y : ℝ → ℝ) :=
  chart (timeFactor (radialA f) (radialN f)) x y

/-- Admissible radial time shifts. This includes the diagonal chart off the
horizon and the ingoing chart through zeros of N. -/
structure Slicing (a b : ℝ) (f : Fields) (x y : ℝ → ℝ) : Prop where
  shift : ContDiffOn ℝ 2 x (Ioo a b)
  radial : ContDiffOn ℝ 2 y (Ioo a b)
  det : ∀ r ∈ Ioo a b, timeFactor (radialA f) (radialN f) r * y r + x r ^ 2 = radialA f r ^ 2

variable {a b : ℝ} {f : Fields} {x y : ℝ → ℝ}

theorem frame_regular (ha : 0 < a) (hab : a < b) (h : MetricData a b f) (s : Slicing a b f x y) :
    (frame f x y).RegularOn (strip a b) := by
  apply regular ha hab _ s.shift s.radial
  · intro r hr
    rw [s.det _ hr]
    exact pow_pos (radialA_pos f r) 2
  · exact ((on_open h.reg.lapse_c1 h.lapse₂).pow 2).mul
      (on_open (h.reg.metric_c1 ha) h.metric₂)

theorem scalar_from_ricci (ha : 0 < a) (h : MetricData a b f) (s : Slicing a b f x y)
    (e : Event) (he : e.1.2 ∈ Ioo a b) (hθ : Real.sin e.2.1 ≠ 0) :
    scalarAt (frame f x y) e = radialR f e.1.2 := by
  have hr := frame_regular ha (he.1.trans he.2) h s
  have hp : e.1 ∈ strip a b := ⟨mem_univ _,he⟩
  let A := radialA f
  let N := radialN f
  let g := timeFactor A N
  have hA : ContDiffAt ℝ 2 A e.1.2 :=
    (on_open h.reg.lapse_c1 h.lapse₂).contDiffAt (isOpen_Ioo.mem_nhds he)
  have hN : ContDiffAt ℝ 2 N e.1.2 :=
    (on_open (h.reg.metric_c1 ha) h.metric₂).contDiffAt (isOpen_Ioo.mem_nhds he)
  have hg : ContDiffAt ℝ 2 g e.1.2 := (hA.pow 2).mul hN
  have hx := s.shift.contDiffAt (isOpen_Ioo.mem_nhds he)
  have hy := s.radial.contDiffAt (isOpen_Ioo.mem_nhds he)
  rw [scalarAt,Areal.ricci_eq (x := e) hr hp,Areal.contraction_eq,radialR]
  change ((frame f x y).atEvent e).scalar = _
  have jg := vertical_jet (p := e.1) hg
  have jx := vertical_jet (p := e.1) hx
  have jy := vertical_jet (p := e.1) hy
  refine identity ?_ (hr.point hp hθ) (radialA_pos f _).ne' (s.det _ he) ?_ rfl ?_ ?_
  · simp only [Areal.atEvent,Areal.data,frame,chart,show timeFactor (radialA f) (radialN f) = g from rfl,jg,jx,jy]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · simp only [Dr,Areal.atEvent,Areal.data,frame,chart,show timeFactor (radialA f) (radialN f) = g from rfl,jg,jx,jy]
    exact first_determinant (hg.differentiableAt (by simp)) (hx.differentiableAt (by simp))
      (hy.differentiableAt (by simp)) (hA.differentiableAt (by simp))
      (eventually_of_mem (isOpen_Ioo.mem_nhds he) s.det)
  · simp only [Areal.atEvent,Areal.data,frame,chart,show timeFactor (radialA f) (radialN f) = g from rfl,jg]
    exact first_factor (hA.differentiableAt (by simp)) (hN.differentiableAt (by simp))
  · simp only [Areal.atEvent,Areal.data,frame,chart,show timeFactor (radialA f) (radialN f) = g from rfl,jg]
    exact second_factor hA hN

end SeedCore.V5.B4Curvature
