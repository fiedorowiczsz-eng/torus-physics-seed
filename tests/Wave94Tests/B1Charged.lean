import SeedCore.V5.YangMills.B1ChargedAxis
import SeedCore.V5.YangMills.B1RestrictExamples
import SeedCore.V5.YangMills.B1RestrictBalanced

/-! Initial value tests on both sides of the comparison. -/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Bridge

variable {n : Fin 3 → ℕ}


open B1Restrict (neutralRest axialFamily crossed)
open SeedCore.L4_DiracWilsonWellPosed (State coupledInitPsi coupledInitE)
namespace Tests
variable [∀ b, NeZero (n b)] {q : ℝ} {u : SeedPair}

def model (m r g : ℝ) : Couplings := ⟨m,r,g,1,1,by norm_num⟩

theorem shared_neutral (hq : q ≠ 0) (m r : ℝ) :
    let z := axisPath (n := n) pole q (neutralRest m) 0 0
    motion (model m r 0) q z ∧ (∀ t x, G q (z t) x = 0) ∧
    (∀ t x, jrDensity ((z t).1.2.2 x) = 4) ∧
    ∀ y, y 0 = z 0 → motion (model m r 0) q y → y = z := by
  intro z
  obtain ⟨_,hm,hg,hd⟩ := B1Restrict.neutral_exact (n := n) hq 1 m r
  have he : motion (model m r 0) q z := hm
  exact ⟨he,fun t => (G_iff _ (axis_physical pole_unit _ _ _ _)).mpr (hg t),hd,
    fun y hy hu => (global hq (model m r 0) 0 (z 0) (axis_physical pole_unit _ _ _ _)).unique
      ⟨hy,hu⟩ ⟨rfl,he⟩⟩

theorem shared_chiral (hu : normSq u = 1) (hq : q ≠ 0) (r gY : ℝ) :
    let z := axisPath (n := n) u q (axialFamily u gY pole (0,1)) 0 0
    motion (model 0 r gY) q z ∧ (∀ t x, G q (z t) x = 0) ∧
    (∀ t x, jrDensity ((z t).1.2.2 x) = 4) ∧
    embeddedJRMaxwell (n := n) u 0 r gY q (axialFamily u gY pole (0,1)) 0 0 := by
  intro z
  obtain ⟨hm,hg,hd⟩ := B1Restrict.axial_neutral (n := n) hu hq 1 r gY
  exact ⟨hm,fun t => (G_iff _ (axis_physical hu _ _ _ _)).mpr (hg t),hd,
    B1Restrict.axialFamily_solution hu r gY q pole (0,1)⟩

theorem transverse (hq : q ≠ 0) (m r gY : ℝ) :
    ∃ (s : ℝ → JRState n) (z : ℝ → Phase n),
      B1Restrict.follows pole m r gY q s ∧
      (∀ t, jrGauss pole q 0 (s t) = 0) ∧
      motion (model m r gY) q z ∧ (∀ t x, G q (z t) x = 0) ∧
      z 0 = axisState pole q (s 0).1 (s 0).2.1 (s 0).2.2 ∧
      ∃ t, z t ≠ axisState pole q (s t).1 (s t).2.1 (s t).2.2 := by
  obtain ⟨s,_,hd,hg,hi,hn⟩ := B1Restrict.crossed_global (n := n) hq 1 m r gY
  let Y := axisPath pole q (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2)
  have hp : Physical (Y 0) := axis_physical pole_unit _ _ _ _
  obtain ⟨z,hz,hm,_,_,_,hc,_⟩ := full_charged hq (model m r gY) 0 (Y 0) hp
  refine ⟨s,z,hd,hg,hm,fun t x => (hc t x).trans ((G_iff _ hp).mpr hi x),hz,?_⟩
  by_contra! h
  have he : z = Y := funext h
  exact hn (show motion (model m r gY) q Y by rwa [← he])

theorem common_with_background (hu : normSq u = 1) (m r : ℝ) :
    ∃ s : ℝ → State n,
      B1Restrict.oneFlowFields m r 1 (fun _ => 1) (coupledInitPsi,0,coupledInitE) s ∧
      motion (model m r 0) 1 (plus u 1 s) ∧
      (∀ t, B1Restrict.plusConstraint u 1 (fun _ => 1) (s t)) ∧
      (∀ t, ∃ x, G 1 (plus u 1 s t) x ≠ 0) ∧
      HasDerivAt (fun t => matterEnergy m r 1 (s t).2.1 (s t).1)
        (Fintype.card (Sites n):ℝ) 0 := by
  obtain ⟨s,h,hm,hc,_,_,he,_⟩ := B1Restrict.coupled_common_example hu 1 m r n
  refine ⟨s,h,hm,hc,fun t => ?_,he⟩
  by_contra! hg
  have hh := (match_background (c := model m r 0) hu one_ne_zero h t).mp hg
  exact one_ne_zero (congrFun hh 0)

end Tests
end SeedCore.V5.B1Bridge
