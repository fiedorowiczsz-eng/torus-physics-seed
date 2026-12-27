import SeedCore.V5.EYMH.B4ExteriorChart
import SeedCore.V5.EYMH.B4MetricCoulomb
import SeedCore.V5.EYMH.B4BirkElectrovac

/-!
Match both normal-form tensors, component by component. With the convention
F(t,r)=+Q/r² the measured electric field in the Maxwell module has sign
−Q. The magnetic charge is P in both conventions.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Optics
open SeedCore.V5.B4Metric Set Filter
open scoped Topology

namespace RN
variable {m K q r : ℝ}

open SeedCore.V5.B4Birk

def four (x : Point) : Event := ((x 0,x 1),(x 2,x 3))
def axis : Ix → Axis := ![Axis.t,Axis.r,Axis.u,Axis.v]

def g (m K : ℝ) : Tensor := (areal (exteriorA m K) (exteriorB m K)).metricField

def field (Q P : ℝ) : Tensor :=
  fieldTensor (radialE (fun _ => -Q)) (radialE (fun _ => P))

theorem same_metric (m K : ℝ) (x : Point) (i j : Ix) :
    g m K x i j = (Areal.canonical m K).metric (axis i) (axis j) (four x) := by
  fin_cases i <;> fin_cases j <;>
    simp [g,areal,Profile.metricField,B4Metric.metric,sine,four,axis,Areal.canonical,Areal.metric,
      block,exteriorB,exteriorA,rn,one_div]

theorem same_field (Q P : ℝ) {x : Point} (hx : 0 < x 1) (i j : Ix) :
    field Q P x i j = (EM.standard Q P).field (axis i) (axis j) (four x) := by
  fin_cases i <;> fin_cases j <;>
    simp [field,fieldTensor,radialE,encode,faraday,line,flux,sine,four,axis,EM.standard,
      EM.field,skew,neg_div] <;> field_simp

def dyon (m K Q P : ℝ) : Tensor := pull (exteriorR m K) (field Q P)

theorem radial_pair {x : Point} (hx : Polar x) (Q P : ℝ) :
    let E := radialE (fun _ => -Q)
    let B := radialE (fun _ => P)
    FlatAt E B E B 0 x := by
  intro E B
  have he := radialE_diff hx (differentiableAt_const (-Q))
  have hb := radialE_diff hx (differentiableAt_const P)
  refine ⟨⟨he,hb⟩,⟨he,hb⟩,?_,?_⟩ <;>
    rw [PhysicalAt,radialE_div hx,radialE_curl] <;>
    simp [E,B,radialE,pd,trace_fn]

theorem dyons_solve {x : Point} (hr : x 1 ∈ outside m K) (hs : 0 < sine x) (Q P : ℝ) :
    MaxwellAt (g m K) (field Q P) 0 x := by
  have hx : Polar x := ⟨hr.1,hs⟩
  let p := areal (exteriorA m K) (exteriorB m K)
  have hc : ContinuousAt (exteriorA m K) (x 1) := by
    have hh : x 1 ≠ 0 := hr.1.ne'
    unfold exteriorA
    fun_prop (disch := positivity)
  have ha := continuousAt_const.eventually_lt hc (exterior_pos hr)
  have hc' : p.Chart x := by
    refine ⟨hs, ?_⟩
    filter_upwards [lt_mem_nhds hx.1, ha] with r hp ht using ⟨hp, ht, inv_pos.mpr ht, hp⟩
  let E := radialE (fun _ => -Q)
  let B := radialE (fun _ => P)
  have he : raised p.metricField (fieldTensor E B) =ᶠ[𝓝 x] dualTensor E B := by
    refine (Profile.density_near hc' E B).trans ?_
    filter_upwards [hx.near, (radius_tendsto x).eventually ha] with y hy hp
    have hi : (p.index (y 1)).radial = 1 := by
      rw [show p = areal (exteriorA m K) (exteriorB m K) from rfl,areal_index_eq _ _ hy.1]
      dsimp only [arealIndex,exteriorB]
      rw [Real.sqrt_inv,mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne',div_one]
    simp [dualTensor,displacement,intensity,Medium.act,Medium.invAct,hi,E,B,radialE]
  have hj : p.flatSource 0 x = 0 := by
    rw [four_eq_iff]
    simp [Profile.flatSource]
  change MaxwellAt p.metricField (fieldTensor E B) 0 x
  rw [flat_of_local_density hx he,Profile.source_eq hc',hj]
  exact radial_pair hx Q P

theorem optical_dyon {x : Point} (hq : x 1 ∈ isotropic m K) (hs : 0 < sine x) (Q P : ℝ) :
    PlebanskiAt (exteriorA m K) (exteriorR m K)
      (readE (dyon m K Q P)) (readB (dyon m K Q P)) 0 x := by
  have hm := dyons_solve (x := radialMap (exteriorR m K) x) ((radius_inv hq).1)
    (by simpa only [sine_radialMap] using hs) Q P
  have he := ((transfer m K x hq hs).1 (field Q P) (Eventually.of_forall fun _ => faraday_skew _ _) 0).mp hm
  have hz : pullCurrent (exteriorR m K) 0 = 0 := by
    funext y i
    simp [pullCurrent]
  rwa [hz] at he

end RN
end SeedCore.V5.B4Optics
