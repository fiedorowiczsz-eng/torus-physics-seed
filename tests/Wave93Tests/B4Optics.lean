import SeedCore.V5.EYMH.B4BirkOptics
import SeedCore.V5.EYMH.B4BirkExamples
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Optics
open SeedCore.V5.B4Metric Set Filter
open scoped Topology

namespace RN.Tests
variable {m K q r : ℝ}

open SeedCore.V5.B4Birk SeedCore.V5.B4Birk.Areal

theorem extreme (hm : 0 < m) :
    outside m (m^2) = Ioi m ∧ isotropic m (m^2) = Ioi 0 ∧
    ∀ q : ℝ, 0 < q →
      seedIndex (exteriorA m (m^2)) (exteriorR m (m^2)) q = scalar ((1+m/q)^2) := by
  have he := ordinary hm.le (le_refl (m^2))
  simp only [sub_self,Real.sqrt_zero,add_zero,zero_div] at he
  refine ⟨he.1,he.2,fun q hq => ?_⟩
  rw [index (by rw [he.2]; exact hq)]
  simp [exteriorIndex,exteriorSlope,exteriorR,add_div,div_self hq.ne']

theorem naked :
    outside 0 4 = Ioi 0 ∧ isotropic 0 4 = Ioi 1 ∧
    exteriorR 0 4 1 = 0 ∧ exteriorR 0 4 2 = 3/2 := by
  have he := superextreme (m := 0) (K := 4) le_rfl (by norm_num)
  rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at he
  norm_num [exteriorR] at he ⊢
  exact he

theorem dyon_solution (m α Q P : ℝ) :
    let K := chargeTerm α Q P
    let a := nullCanonical m K
    let w := EM.coulomb a Q P
    w.SourceFree a halfPlane ∧ w.Coupled a α halfPlane ∧ StaticOptics a w halfPlane m K Q P := by
  intro K a w
  have h := null_regular m K half_open half_connected half_pos
  have cw := EM.coulomb_on a Q P halfPlane
  have hw := EM.coulomb_source_free h Q P
  have hc : w.Coupled a α halfPlane := (cw.coupled_iff h).mpr (null_solves h)
  refine ⟨hw,hc,?_⟩
  obtain ⟨q,⟨cq,n,hn,_⟩,_⟩ :=
    from_einstein_maxwell h hw ((EM.coupled_iff_tensor h).mp hc)
  have he := (EM.birkhoff_maxwell h hw hc).unique
    ⟨cq,birkhoff h ((cq.coupled_iff h).mp hc)⟩
    (show w.CoulombOn a (Q,P).1 (Q,P).2 halfPlane ∧
      ∃! y, a.Classification halfPlane y (chargeTerm α (Q,P).1 (Q,P).2) from
      ⟨cw,birkhoff h (null_solves h)⟩)
  subst q
  have em : n = m := (birkhoff h (null_solves h)).unique hn.classification
    (null_classification m K)
  subst n
  exact hn

theorem nonzero_dyon :
    let a := nullCanonical 5 25
    let w := EM.coulomb a 3 4
    StaticOptics a w halfPlane 5 25 3 4 ∧
    ¬a.DiagonalAt halfPlane 5 25 (0,5) ∧
    a.StaticAt halfPlane 5 25 (0,6) := by
  intro a w
  have hs := (dyon_solution 5 1 3 4).2.2
  norm_num [chargeTerm] at hs
  have hh : ((0,5) : Plane) ∈ halfPlane := ⟨mem_univ _,by norm_num⟩
  have he : ((0,6) : Plane) ∈ halfPlane := ⟨mem_univ _,by norm_num⟩
  have hc := null_classification 5 25
  refine ⟨hs,?_,?_⟩
  · rw [hc.diagonal _ hh,hc.radial _ hh]
    norm_num [rn]
  exact (hs.onDomain _ he (by norm_num [outside])).1

end RN.Tests
end SeedCore.V5.B4Optics
