import SeedCore.V5.EYMH.B4Dyon

/-!
The two conserved charges can also be measured after the transformation.
They are the flux per unit solid angle of the Euclidean displacement and
magnetic induction, with the displayed electric sign convention.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Optics
open SeedCore.V5.B4Metric Set Filter
open scoped Topology

namespace RN
variable {m K q r : ℝ}

open SeedCore.V5.B4Birk

theorem magnetic_read {x : Point} (hq : x 1 ∈ isotropic m K) (hs : 0 < sine x) (Q P : ℝ) :
    readB (dyon m K Q P) x = ⟨P / x 1^2, 0, 0⟩ := by
  obtain ⟨hp,hr,_⟩ := hq
  simp [readB,dyon,pull,covariant,factor,field,fieldTensor,radialE,encode,faraday,line,
    flux,magnetic]
  field_simp

theorem electric_read {x : Point} (hq : x 1 ∈ isotropic m K) (Q P : ℝ) :
    readE (dyon m K Q P) x =
      ⟨-Q * exteriorSlope m K (x 1) / exteriorR m K (x 1)^2,0,0⟩ := by
  simp [readE,dyon,pull,covariant,factor,field,fieldTensor,radialE,encode,faraday,
    line,flux,electric,(exteriorR_deriv m K hq.1).hasDerivAt.deriv]
  ring

theorem displacement_read {x : Point} (hq : x 1 ∈ isotropic m K) (Q P : ℝ) :
    seedD (exteriorA m K) (exteriorR m K) (readE (dyon m K Q P)) x =
      ⟨-Q / x 1^2,0,0⟩ := by
  obtain ⟨hp,hr,hd⟩ := hq
  have he := (exterior_isotropic hp hr hd).seed_laws.1
  rw [exterior_index_eq hp hr hd] at he
  rw [seedD,← he,electric_read ⟨hp,hr,hd⟩]
  simp [Medium.act,scalar,exteriorIndex]
  field_simp

theorem charges {x : Point} (hq : x 1 ∈ isotropic m K) (hs : 0 < sine x) (Q P : ℝ) :
    let E := readE (dyon m K Q P)
    let B := readB (dyon m K Q P)
    let D := seedD (exteriorA m K) (exteriorR m K) E
    PlebanskiAt (exteriorA m K) (exteriorR m K) E B 0 x ∧
      -(x 1 ^ 2) * (D x).r = Q ∧ x 1 ^ 2 * (B x).r = P := by
  intro E B D
  refine ⟨optical_dyon hq hs Q P,?_⟩
  unfold D E B
  rw [displacement_read hq,magnetic_read hq hs]
  simp only
  constructor <;> field_simp [hq.1.ne']

structure Exterior (m K Q P : ℝ) : Prop where
  gravity : ∀ x : Point, ∀ i j : Ix,
    g m K x i j = (Areal.canonical m K).metric (axis i) (axis j) (four x)
  background : ∀ x : Point, 0 < x 1 → ∀ i j : Ix,
    field Q P x i j = (EM.standard Q P).field (axis i) (axis j) (four x)
  coordinates : Chart (outside m K) (isotropic m K)
      (exteriorA m K) (exteriorB m K) (radius m K) (exteriorR m K)
  equations : Transfer (isotropic m K) (exteriorA m K) (exteriorB m K)
      (radius m K) (exteriorR m K)
  profile : ∀ q ∈ isotropic m K, seedIndex (exteriorA m K) (exteriorR m K) q =
      scalar (exteriorIndex m K q)
  recovery : ∀ x : Point, x 1 ∈ isotropic m K → 0 < sine x →
    let E := readE (dyon m K Q P)
    let B := readB (dyon m K Q P)
    let D := seedD (exteriorA m K) (exteriorR m K) E
    PlebanskiAt (exteriorA m K) (exteriorR m K) E B 0 x ∧
      -(x 1 ^ 2) * (D x).r = Q ∧ x 1 ^ 2 * (B x).r = P

theorem exterior (m K Q P : ℝ) : Exterior m K Q P :=
  ⟨same_metric m K,fun _ hx => same_field Q P hx,chart m K,transfer m K,
    fun _ h => index h,fun _ hx hs => charges hx hs Q P⟩

end RN
end SeedCore.V5.B4Optics
