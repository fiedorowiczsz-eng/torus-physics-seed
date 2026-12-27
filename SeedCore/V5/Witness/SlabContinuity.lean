import SeedCore.V5.Witness.SlabOrbit
import SeedCore.V5.YangMills.B1YMHomeomorph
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

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

def evolve (m r q : ℝ) (s : Variables) : ℝ → Variables :=
  (paired_global m r q s).exists.choose

theorem evolve_zero (m r q : ℝ) (s : Variables) : evolve m r q s 0 = s :=
  (paired_global m r q s).exists.choose_spec.1

theorem evolve_dynamics (m r q : ℝ) (s : Variables) : Dynamics m r q (evolve m r q s) :=
  (paired_global m r q s).exists.choose_spec.2

theorem dv_smooth (m r q : ℝ) : ContDiff ℝ 1 (dv m r q) := by
  have he : dv m r q = sample ∘ chiralSpeed m r 0 q ∘ inject := by
    funext w
    change dv m r q w = unpack (chiralSpeed m r 0 q (packet w))
    rw [tangent_packet,unpack_packet]
  rw [he]
  exact sample.contDiff.comp ((chiralSpeed_contDiff m r 0 q).comp inject.contDiff)

theorem evolve_continuous (m r q : ℝ) :
    Continuous (fun p : ℝ × Variables => evolve m r q p.2 p.1) := by
  refine continuous_family (fun t w => evolve m r q w t) (fun w =>
    continuous_iff_continuousAt.mpr fun t => (evolve_dynamics m r q w t).continuousAt) ?_
  intro s T hT
  obtain ⟨C,hC,h⟩ := compare_solution (dv_smooth m r q) (evolve_dynamics m r q s) hT
  refine ⟨C,hC,fun u hu => ?_⟩
  have hh := h _ (evolve_dynamics m r q u)
  rw [evolve_zero,evolve_zero] at hh
  simp only [dist_eq_norm] at hu ⊢
  exact hh hu

theorem evolve_at (m r q t : ℝ) : Continuous (fun w => evolve m r q w t) :=
  (evolve_continuous m r q).comp (show Continuous (fun s : Variables => (t,s)) from
    continuous_const.prodMk continuous_id)

end SeedCore.V5.Slab
