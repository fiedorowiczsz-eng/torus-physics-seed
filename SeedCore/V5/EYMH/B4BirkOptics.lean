import SeedCore.V5.EYMH.B4OpticalCharge

/-!
The constants determining the exterior optics come from the coupled
tensor equations. The time charts are local. The exterior radial chart
belongs to the resulting normal form, without any implicit assertion
that the spacetime supplied in the hypotheses covers that entire region.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Optics
open SeedCore.V5.B4Metric Set Filter
open scoped Topology

namespace RN
variable {m K q r : ℝ}

open SeedCore.V5.B4Birk
open SeedCore.L5_UnifiedEYMHPlebanski
variable {a : Areal} {w : EM} {U : Set Plane} {α : ℝ}

structure StaticOptics (a : Areal) (w : EM) (U : Set Plane) (m K Q P : ℝ) : Prop where
  classification : a.Classification U m K
  joint : w.RNCharts a U m K Q P
  optics : Exterior m K Q P
  onDomain : ∀ p ∈ U, p.2 ∈ outside m K →
    a.StaticAt U m K p ∧ w.JointAt a (Areal.canonical m K) U p Q P 1 ∧
    ∃! q : ℝ, q ∈ isotropic m K ∧ exteriorR m K q = p.2

theorem from_einstein_maxwell (h : a.RegularOn U) (hw : w.SourceFree a U)
    (he : ∀ x : Event, x.1 ∈ U → Real.sin x.2.1 ≠ 0 → ∀ i j,
      a.einsteinTensor x i j =
        (a.atEvent x).maxwellStress α (fun i₁ i₂ => w.field i₁ i₂ x) i j) :
    ∃! q : ℝ × ℝ, w.CoulombOn a q.1 q.2 U ∧ ∃! m : ℝ,
      StaticOptics a w U m (chargeTerm α q.1 q.2) q.1 q.2 := by
  obtain ⟨q,⟨hc,m,⟨hm,hform⟩,hu⟩,hq⟩ := EM.birkhoff_maxwell_tensor h hw he
  refine ⟨q,⟨hc,m,⟨hm,hform,exterior _ _ _ _,?_⟩,
    fun n hn => hu n ⟨hn.classification,hn.joint⟩⟩,?_⟩
  · intro p hp hx
    have hh : 0 < a.F p := by rw [hm.radial p hp]; exact exterior_pos hx
    exact ⟨(hm.static p hp).mpr hh,(hform.diagonal p hp).mpr hh.ne',
      (chart _ _).unique_radius hx⟩
  rintro r ⟨hr,n,hn,hN⟩
  exact hq r ⟨hr,n,⟨hn.classification,hn.joint⟩,fun k hk =>
    hN k ⟨hk.1,hk.2,exterior _ _ _ _,fun p hp hx => by
      have hh : 0 < a.F p := by rw [hk.1.radial p hp]; exact exterior_pos hx
      exact ⟨(hk.1.static p hp).mpr hh,(hk.2.diagonal p hp).mpr hh.ne',
        (chart _ _).unique_radius hx⟩⟩⟩

theorem ordinary_vacuum (hm : 0 ≤ m) :
    outside m 0 = Ioi (2*m) ∧ isotropic m 0 = Ioi (m/2) ∧
    ∀ q : ℝ, m/2 < q →
      seedIndex (exteriorA m 0) (exteriorR m 0) q = scalar (schwIndex m q) := by
  have he := ordinary hm (sq_nonneg m)
  rw [sub_zero, Real.sqrt_sq hm, ← two_mul] at he
  refine ⟨he.1,he.2,fun q hq => ?_⟩
  rw [index (by rw [he.2]; exact hq),schwarzschild_seed_index hm (by linarith)]

theorem from_vacuum (h : a.RegularOn U) (hv : a.Vacuum U) :
    ∃! m : ℝ, a.Classification U m 0 ∧ Exterior m 0 0 0 ∧
      (∀ p ∈ U, a.StaticAt U m 0 p ↔ 2*m < p.2) ∧
      (0 ≤ m → ∀ q, m/2 < q →
        seedIndex (exteriorA m 0) (exteriorR m 0) q = scalar (schwIndex m q)) := by
  obtain ⟨m,⟨hm,he⟩,_⟩ := Areal.birkhoff_vacuum h hv
  refine ⟨m,⟨hm,exterior _ _ _ _,?_,fun hp => (ordinary_vacuum hp).2.2⟩,?_⟩
  · intro p hp
    rw [hm.static p hp,he p hp,sub_pos,div_lt_iff₀ (h.radius p hp),one_mul]
  intro y hy
  obtain ⟨p,hp⟩ := h.connected.nonempty
  exact (hy.1.constant p hp).symm.trans (hm.constant p hp)

end RN
end SeedCore.V5.B4Optics
