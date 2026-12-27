import SeedCore.V5.Sector.UniPhaseAction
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

namespace Flavour

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem left_scale (a : ℂ) (X Y : IsoSpinor) :
    jrInner (a • X) Y = star a * jrInner X Y := by
  rw [← jrInner_conj,jrInner_smul,star_mul,jrInner_conj,mul_comm]

theorem term_eq (b : Mode) (m r y : ℝ) (U : Links n) (Φ : Scalar n)
    (X : DoubletField n) (a : ℂ) (ha : star a * a = 1) :
    ∑ x, (jrInner (a • X x) (op b m r y U Φ (a • X) x)).re =
      ∑ x, (jrInner (X x) (op b m r y U Φ X x)).re := by
  have hc : ∑ x, jrInner (a • X x) (op b m r y U Φ (a • X) x) =
      ∑ x, jrInner (X x) (op b m r y U Φ X x) := by
    simp only [left_scale,← Finset.mul_sum]
    rw [op_hermitian,op_hermitian b m r y U Φ X X]
    simp only [Pi.smul_apply,jrInner_smul,← Finset.mul_sum,← mul_assoc,ha,one_mul]
  simpa only [Complex.re_sum] using congrArg Complex.re hc

variable {p : ι → ℂ}

theorem invariant (hp : IsPhase p) (d : Model ι) (s : World n ι) :
    energy d (action p s) = energy d s := by
  have he (i : ι) : matterTerm d (action p s).1 i = matterTerm d s.1 i :=
    term_eq d.mode d.c.m d.c.r (d.y i) (linksAt d s.1 i) s.1.1.2 (s.1.2.2 i) (p i) (hp i)
  simp only [energy,vEnergy,he]
  rfl

omit [∀ a, NeZero (n a)] in
theorem preserve (hp : IsPhase p) (d : Model ι) (s : World n ι) (X Y : Dir n ι) :
    form d (action p s) (tangent p X) (tangent p Y) = form d s X Y := by
  have he (i : ι) : spinArea ((tangent p X).2.2 i) ((tangent p Y).2.2 i) =
      spinArea (X.2.2 i) (Y.2.2 i) := by
    simp only [spinArea_apply,tangent,Pi.smul_apply,left_scale,jrInner_smul,
      ← mul_assoc,(mul_comm (p i) (star (p i))).trans (hp i),one_mul]
  simp only [form,he]
  rfl

theorem equivariant (hp : IsPhase p) (d : Model ι) (s : World n ι) :
    speed d (action p s) = action p (speed d s) :=
  hamiltonian_symmetry d (action p) (tangent p) (onto_tangent p hp)
    (invariant hp d) (preserve hp d) (fun _ _ => rfl) s

theorem phase_motion (hp : IsPhase p) {d : Model ι} {z : ℝ → World n ι} (h : Motion d z) :
    Motion d (action p ∘ z) := by
  intro t
  exact ((action p).hasFDerivAt.comp_hasDerivAt t (h t)).congr_deriv
    (equivariant hp d (z t)).symm

end Flavour

end SeedCore.V5.Product
