import SeedCore.V5.EYMH.B4BirkExamples
import SeedCore.V5.EYMH.B4BirkKilling
import SeedCore.V5.EYMH.B4BirkOptics
import SeedCore.V5.EYMH.B4BirkSeed
import SeedCore.V5.EYMH.B4EYBPS
import SeedCore.V5.EYMH.B4EYCounter
import SeedCore.V5.EYMH.B4EYOrigin
import SeedCore.V5.EYMH.B4EYRN
import SeedCore.V5.EYMH.B4MetricSampling
import SeedCore.V5.EYMH.B4StaticAction

/-!
# Static EYMH, Maxwell optics and electrovac geometry

B4Curvature.tensor_BFM varies the action formed from the coordinate Ricci
tensor. B4Optics.global_plebanski gives both directions of the optical
dictionary. B4Optics.RN.from_einstein_maxwell and .from_vacuum classify
arbitrary regular spherical charts in their stated domains.

The statement below checks all three descriptions on the same embedded
magnetic branch. The gravitational variational principle is input.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.EYMHBirkhoff
open B4EY B4Curvature B4Birk B4Birk.Areal B4Optics.RN Set

theorem magnetic_metric (α M : ℝ) :
    let f := abelian α M
    frame f (radialA f) (fun _ => 0) = nullCanonical M α := by
  intro f
  have he : radialA f = fun _ => 1 := by funext r; simp [radialA,f,abelian,profiles]
  have hg : timeFactor (radialA f) (radialN f) = rn M α := by
    funext r
    rw [timeFactor,he,one_pow,one_mul]
    by_cases h : r = 0
    · simp [radialN,metricN,rn,h]
    · exact abelian_metric _ _ h
  unfold frame
  rw [hg,he]
  rfl

theorem magnetic_branch {a b α : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 0) (lam M : ℝ) :
    let f := abelian α M
    let m := frame f (radialA f) (fun _ => 0)
    let w := EM.coulomb m 0 1
    variational α lam a b f ∧ w.SourceFree m halfPlane ∧
      w.Coupled m α halfPlane ∧ StaticOptics m w halfPlane M α 0 1 := by
  dsimp only
  constructor
  · have hg : Geometry a b (abelian α M) := by
      refine ⟨(abelian_classical α M ha).reg,?_,fun _ _ => contDiffAt_const⟩
      intro r hr
      have hh := radial_ne ha hr
      simp only [abelian,profiles]
      fun_prop (disch := exact mul_ne_zero two_ne_zero hh)
    exact (tensor_BFM hα lam ha hab hg).mpr fun r hr => abelian_bfm _ _ _ (ha.trans hr.1).ne'
  rw [magnetic_metric]
  let m := nullCanonical M α
  let w := EM.coulomb m 0 1
  have h := null_regular M α half_open half_connected half_pos
  have hc : chargeTerm α 0 1 = α := by simp [chargeTerm]
  have hw := EM.coulomb_source_free h 0 1
  have hh : w.Coupled m α halfPlane :=
    ((EM.coulomb_on m 0 1 halfPlane).coupled_iff h).mpr (by rw [hc]; exact null_solves h)
  refine ⟨hw,hh,?_⟩
  obtain ⟨q,⟨he,z,hz,_⟩,_⟩ :=
    from_einstein_maxwell h hw ((EM.coupled_iff_tensor h).mp hh)
  have heq : q = (0,1) := by
    apply (EM.birkhoff_maxwell h hw hh).unique
    · exact ⟨he,birkhoff h ((he.coupled_iff h).mp hh)⟩
    · refine ⟨EM.coulomb_on m 0 1 halfPlane,?_⟩
      dsimp only
      rw [hc]
      exact birkhoff h (null_solves h)
  subst q
  dsimp only at hz
  rw [hc] at hz
  have hm := (birkhoff h (null_solves h)).unique hz.classification (null_classification M α)
  rw [hm] at hz
  exact hz

end SeedCore.V5.EYMHBirkhoff
