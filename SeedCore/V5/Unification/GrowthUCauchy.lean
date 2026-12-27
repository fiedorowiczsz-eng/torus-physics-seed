import SeedCore.V5.Unification.GrowthUEnergy
import SeedCore.V5.Unification.GrowthUValidity

/-!
Continuation for the full system.  The scaled ODE on a finite interval
has its own invariants.  Simultaneous control of (Φ,A) closes the bound
before a solution of the original Cauchy problem has been constructed.
-/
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
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

open Set

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable (d : Model ι)
  (hs : ContDiff ℝ 1 (speed (n := n) d))
  (he : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    HasDerivAt (fun u => energy d (z u)) 0 t)
  (hn : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    ∀ i, HasDerivAt (fun u => number ((z u).1.2.2 i)) 0 t)

omit [∀ a, NeZero (n a)] in
theorem world_norm_le (s : World n ι) {G L M : ℝ} (hu : valid s)
    (hg : ‖position s‖ ≤ G) (hl : ‖s.1.2.2‖ ≤ L) (hm : ‖s.2‖ ≤ M) :
    ‖s‖ ≤ max (max (max 2 G) (max G L)) M := by
  rw [position, Prod.norm_def, max_le_iff] at hg
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le_max (max_le_max (max_le_max (links_bound (unitary_links hu)) hg.1)
    (max_le_max hg.2 hl)) hm

include he hn in
theorem scaled_bound (s₀ : World n ι) (h₀ : valid s₀) (T : ℝ) (hT : 0 < T) :
    ∃ R : ℝ, ∀ (z : ℝ → World n ι) (η : ℝ → ℝ), z 0 = s₀ → (∀ t, |η t| ≤ 1) →
      (∀ t ∈ Icc (-T) T, HasDerivAt z (η t • speed d (z t)) t) →
      ∀ t ∈ Icc (-T) T, ‖z t‖ ≤ R := by
  let L := Real.sqrt (particles d s₀ / d.weight)
  obtain ⟨C,D,hC,hp⟩ := momentum_growth (n := n) d (particles d s₀) (energy d s₀)
  obtain ⟨G,hG⟩ := gronwall_window ‖position s₀‖ C D T
  refine ⟨max (max (max 2 G) (max G L)) (C*G+D),?_⟩
  intro z η h0 hη hd
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  have hu (t : ℝ) (ht : t ∈ Icc (-T) T) : valid (z t) :=
    scaled_valid hd hm ht (h0.symm ▸ h₀)
  have hN (t : ℝ) (ht : t ∈ Icc (-T) T) : particles d (z t) = particles d s₀ := by
    rw [← h0]
    exact particles_eq fun i => fixed_on_interval (f := fun u => number ((z u).1.2.2 i))
      (fun u hv => hn (hd u hv) i) ht hm
  have hH (t : ℝ) (ht : t ∈ Icc (-T) T) : energy d (z t) = energy d s₀ := by
    rw [← h0]
    exact fixed_on_interval (f := fun u => energy d (z u))
      (fun u hv => he (hd u hv)) ht hm
  have hP (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(z t).2‖ ≤ C * ‖position (z t)‖ + D :=
    (hp (z t) (hu t ht) (hN t ht).le (hH t ht).le).trans
      (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (position (z t))) hC) le_rfl)
  have hv (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖η t • velocity (z t)‖ ≤ C * ‖position (z t)‖ + D := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hη t)).trans
      ((velocity_bound (z t)).trans (hP t ht))
  intro t ht
  have hg := symmetric_growth (f := fun u => position (z u))
    (d := fun u => η u • velocity (z u)) (fun u hv => position_rate (hd u hv)) hv t ht
  rw [h0] at hg
  have hx := hg.trans (hG t ht)
  exact world_norm_le _ (hu t ht) hx (spinor_bound d _ (hN t ht).le)
    ((hP t ht).trans (add_le_add (mul_le_mul_of_nonneg_left hx hC) le_rfl))

include hs he hn in
/-- Global existence for every physical initial state.  Uniqueness is
among all complete solutions, with no side condition on the competitors. -/
theorem global_Cauchy (s₀ : World n ι) (h₀ : valid s₀) :
    ∃! z : ℝ → World n ι, z 0 = s₀ ∧ Motion d z :=
  global_by_bound hs s₀ (scaled_bound d he hn s₀ h₀)

theorem shift_motion {z : ℝ → World n ι} (hz : Motion d z) (u : ℝ) :
    Motion d (fun t => z (t + u)) := by
  intro t
  exact ((hz (t+u)).scomp t ((hasDerivAt_id' t).add_const u)).congr_deriv (one_smul ℝ _)

include hs he hn in
theorem global_Cauchy_at (t₀ : ℝ) (s₀ : World n ι) (h₀ : valid s₀) :
    ∃! z : ℝ → World n ι, z t₀ = s₀ ∧ Motion d z := by
  obtain ⟨z,⟨hz,hd⟩,hu⟩ := global_Cauchy d hs he hn s₀ h₀
  refine ⟨fun t => z (t + -t₀),⟨by simpa only [add_neg_cancel] using hz,shift_motion d hd _⟩,?_⟩
  rintro y ⟨hy,hdy⟩
  have hh := hu (fun t => y (t+t₀)) ⟨by simpa only [zero_add] using hy,shift_motion d hdy _⟩
  funext t
  simpa only [neg_add_cancel_right] using congrFun hh (t + -t₀)

end SeedCore.V5.GrowthU
