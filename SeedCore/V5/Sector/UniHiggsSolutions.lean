import SeedCore.V5.Sector.UniHiggsFlat
import SeedCore.V5.Sector.RadialUUniform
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

namespace SeedCore.V5.Response

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.V5.Polynomial (Measured measured_iff reading)
open Filter Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q a : ℝ}

/-- Nonzero Yukawa, both terms in the radial source nonzero, but
exact cancellation everywhere. No mass or Wilson restriction. -/
theorem constant_example (hv : vacuum c) (hy : c.gY ≠ 0) (b : Mode) (q : ℝ) :
    ∃ P D : ℝ → DiracField n,
      Certified (quartet c b q) (frozen (P 0) (D 0) 0 0) 0
        (fun t => frozen (P t) (D t) 0 0) ∧
      (∀ t, Law (quartet c b q) (frozen (P t) (D t) 0 0)) ∧
      (∀ t x, diracInner (P t x) (D t x) = 0 ∧ 0 < diracDensity (P t x) ∧
        diracDensity (P t x) = diracDensity (D t x) ∧ moment b (P t x) ≠ 0 ∧
        moment b (P t x) = moment b (D t x) ∧ source c b (P t x) (D t x) = 0) := by
  cases b with
  | chiral =>
    obtain ⟨P,D,hl,hg,h⟩ := Polar.massive_balanced (n := n) hv hy q
    refine ⟨P,D,certify rfl ((local_equations _ _).mp hl)
      (fun t => lock_valid _ _ _ _ _ _),hg,?_⟩
    intro t x
    obtain ⟨ho,hp,hd,hm,he⟩ := h t x
    exact ⟨ho,hp,hd,hm,he,by rw [source,he,sub_self,mul_zero]⟩
  | scalar =>
    let P := uniformWave (n := n) .scalar 1 pole (phaseP c)
    let D := uniformWave (n := n) .scalar 1 lower (phaseD c)
    obtain ⟨hl,hg,h⟩ := balanced_solution (n := n) (b := .scalar) (Or.inl rfl) hv q
    refine ⟨P,D,certify rfl ((local_equations _ _).mp hl)
      (fun t => lock_valid _ _ _ _ _ _),hg,?_⟩
    intro t x
    obtain ⟨ho,hp,hd,hs⟩ := h t x
    have hm : moment .scalar (P t x) ≠ 0 := by
      change moment .scalar (wave .scalar 1 pole (phaseP c t)) ≠ 0
      rw [wave_moment .scalar (show (1:ℝ)^2 = 1 by norm_num) pole_unit]
      norm_num
    have he := sub_eq_zero.mp ((mul_eq_zero.mp (show c.gY *
        (moment .scalar (P t x) - moment .scalar (D t x)) = 0 from hs)).resolve_left hy)
    exact ⟨ho,hp.symm ▸ (by norm_num : (0:ℝ) < 2),hp.trans hd.symm,hm,he,hs⟩

/-- Homogeneous periodic radial motion, with the same full uniqueness
as any unrestricted solution and an explicit pair of turning radii. -/
theorem oscillatory_example (hm : b = .scalar ∨ c.m = 0)
    (hl : 0 < c.lam) (hy : c.gY ≠ 0) (hv : c.v^2 = 1) (q : ℝ) :
    ∃ (P D : ℝ → DiracField n) (h v : ℝ → ℝ),
      Certified (quartet c b q) (frozen (P 0) (D 0) 0 0) 0
        (fun t => lock (P t) (D t) 0 0 (fun _ => h t) (fun _ => v t)) ∧
      h 0 = 1 ∧ v 0 = 0 ∧ (∀ t, 1 / 2 ≤ h t ∧ h t ≤ 1) ∧
      (∀ t, Law (quartet c b q) (lock (P t) (D t) 0 0 (fun _ => h t) (fun _ => v t))) ∧
      (∀ t x, diracInner (P t x) (D t x) = 0 ∧ 0 < diracDensity (P t x) ∧
        diracDensity (P t x) = diracDensity (D t x) ∧ source c b (P t x) (D t x) = 9*c.lam/8) ∧
      ∃ T : ℝ, 0 < T ∧ (∀ t, h (t + T) = h t ∧ v (t + T) = v t) ∧
        ∃ s, 0 < s ∧ s < T ∧ h s = 1/2 ∧ v s = 0 := by
  obtain ⟨P,D,h,v,hs,h₀,v₀,hr,hg,hw,T,hT,_,_,hp,ht⟩ :=
    Quartic.periodic_solution (n := n) hm hl hy hv q
  refine ⟨P,D,h,v,certify ?_ ((local_equations _ _).mp hs)
    (fun t => lock_valid _ _ _ _ _ _),h₀,v₀,hr,hg,?_,T,hT,hp,ht⟩
  · rw [h₀,v₀]
    rfl
  · intro t x
    obtain ⟨ho,_,he,hp',ha,_⟩ := hw t x
    exact ⟨ho,hp',he.symm,ha⟩

end SeedCore.V5.Response
