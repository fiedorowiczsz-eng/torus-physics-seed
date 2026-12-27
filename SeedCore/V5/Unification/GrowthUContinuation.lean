import SeedCore.V5.Unification.GrowthUAmbient
import SeedCore.V5.Unification.GrowthUFlow

/-!
A uniform continuation estimate for a family of initial data. This
also yields a global extension of the physical flow to the whole
ambient vector space. Its restriction agrees with the SU(2) flow.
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

include he hn in
/-- Uniform in the initial state, in the scalar cut-off, and in the
choice of solution on the window.  The bounds K, P, N, H apply at time 0. -/
theorem ambient_window (K P N H T : ℝ) (hT : 0 ≤ T) :
    ∃ R : ℝ, ∀ (z : ℝ → World n ι) (η : ℝ → ℝ),
      ‖(z 0).1.1.1‖ ≤ K → ‖position (z 0)‖ ≤ P →
      particles d (z 0) ≤ N → energy d (z 0) ≤ H → (∀ t, |η t| ≤ 1) →
      (∀ t ∈ Icc (-T) T, HasDerivAt z (η t • speed d (z t)) t) →
      ∀ t ∈ Icc (-T) T, ‖z t‖ ≤ R := by
  obtain ⟨C,D,hC,hp⟩ := bounded_links_momentum (n := n) d K N H
  obtain ⟨G,hG⟩ := gronwall_window 0 C (C*P+D) T
  let L := Real.sqrt (N/d.weight)
  refine ⟨max (max (max K (G+P)) (max (G+P) L)) (C*G+(C*P+D)),?_⟩
  intro z η hK hP hN hH hη hd
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT,hT⟩
  let f := fun t => position (z t) - position (z 0)
  have hu (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(z t).1.1.1‖ ≤ K :=
    (scaled_links hd hm ht).trans hK
  have hψ (t : ℝ) (ht : t ∈ Icc (-T) T) : particles d (z t) ≤ N := by
    refine le_trans (le_of_eq (particles_eq ?_)) hN
    exact fun i => fixed_on_interval (f := fun u => number ((z u).1.2.2 i))
      (fun u hv => hn (hd u hv) i) ht hm
  have hx (t : ℝ) : ‖position (z t)‖ ≤ ‖f t‖ + P := by
    have hh := norm_add_le (f t) (position (z 0))
    rw [show f t + position (z 0) = position (z t) from sub_add_cancel _ _] at hh
    exact hh.trans (add_le_add le_rfl hP)
  have hv (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(z t).2‖ ≤ C * ‖f t‖ + (C*P+D) := by
    have hE := fixed_on_interval (f := fun u => energy d (z u))
      (fun u hv => he (hd u hv)) ht hm
    have hw := hp (z t) (hu t ht) (hψ t ht) (hE.le.trans hH)
    have hΦ := (norm_fst_le (position (z t))).trans (hx t)
    exact (hw.trans (add_le_add (mul_le_mul_of_nonneg_left hΦ hC) le_rfl)).trans_eq (by ring)
  have hv' (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖η t • velocity (z t)‖ ≤ C * ‖f t‖ + (C*P+D) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hη t)).trans
      ((velocity_bound (z t)).trans (hv t ht))
  intro t ht
  have hg := symmetric_growth (f := f) (d := fun u => η u • velocity (z u))
    (fun u hv => (position_rate (hd u hv)).sub_const (position (z 0))) hv' t ht
  rw [show f 0 = 0 from sub_self _,norm_zero] at hg
  have h0 := hg.trans (hG t ht)
  have h1 := (hx t).trans (add_le_add h0 le_rfl)
  rw [position,Prod.norm_def,max_le_iff] at h1
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  exact max_le_max (max_le_max (max_le_max (hu t ht) h1.1)
    (max_le_max h1.2 (spinor_bound d _ (hψ t ht))))
    ((hv t ht).trans (add_le_add (mul_le_mul_of_nonneg_left h0 hC) le_rfl))

include hs he hn in
/-- No condition on the initial matrices, even singular links. -/
theorem ambient_Cauchy (s₀ : World n ι) :
    ∃! z : ℝ → World n ι, z 0 = s₀ ∧ Motion d z := by
  refine global_by_bound hs s₀ ?_
  intro T hT
  obtain ⟨R,h⟩ := ambient_window d he hn ‖s₀.1.1.1‖ ‖position s₀‖
    (particles d s₀) (energy d s₀) T hT.le
  refine ⟨R,?_⟩
  intro z η h0 hη hd
  subst s₀
  exact h z η le_rfl le_rfl le_rfl le_rfl hη hd

include hs he hn in
theorem ambient_Cauchy_at (t₀ : ℝ) (s₀ : World n ι) :
    ∃! z : ℝ → World n ι, z t₀ = s₀ ∧ Motion d z := by
  obtain ⟨z,⟨hz,hd⟩,hu⟩ := ambient_Cauchy d hs he hn s₀
  refine ⟨fun t => z (t + -t₀),⟨by simpa only [add_neg_cancel] using hz,shift_motion d hd _⟩,?_⟩
  rintro y ⟨hy,hdy⟩
  have hh := hu (fun t => y (t+t₀)) ⟨by simpa only [zero_add] using hy,shift_motion d hdy _⟩
  funext t
  simpa only [neg_add_cancel_right] using congrFun hh (t + -t₀)

def ambientFlow (t : ℝ) (s : World n ι) : World n ι :=
  (ambient_Cauchy d hs he hn s).exists.choose t

theorem ambient_spec (s : World n ι) :
    ambientFlow d hs he hn 0 s = s ∧ Motion d (fun t => ambientFlow d hs he hn t s) :=
  (ambient_Cauchy d hs he hn s).exists.choose_spec

theorem ambient_restrict (s : ValidData n ι) (t : ℝ) :
    ambientFlow d hs he hn t s.val = (flow d hs he hn t s).val :=
  congrFun ((ambient_Cauchy d hs he hn s.val).unique
    (ambient_spec d hs he hn s.val) (trajectory_spec d hs he hn s)) t

theorem ambient_valid_iff (s : World n ι) (t : ℝ) :
    valid (ambientFlow d hs he hn t s) ↔ valid s := by
  have h := motion_valid_iff (ambient_spec d hs he hn s).2 t 0
  rw [(ambient_spec d hs he hn s).1] at h
  exact h

theorem ambient_add (s : World n ι) (t u : ℝ) :
    ambientFlow d hs he hn (t+u) s = ambientFlow d hs he hn t (ambientFlow d hs he hn u s) := by
  let z := fun r => ambientFlow d hs he hn r s
  have hh : (fun r => z (r+u)) = fun r => ambientFlow d hs he hn r (z u) :=
    (ambient_Cauchy d hs he hn (z u)).unique
      ⟨by rw [zero_add],shift_motion d (ambient_spec d hs he hn s).2 u⟩
      (ambient_spec d hs he hn (z u))
  exact congrFun hh t

theorem ambient_continuous :
    Continuous (fun p : ℝ × World n ι => ambientFlow d hs he hn p.1 p.2) := by
  apply continuous_family (ambientFlow d hs he hn)
  · exact fun s => continuous_iff_continuousAt.mpr fun t =>
      ((ambient_spec d hs he hn s).2 t).continuousAt
  intro s T hT
  obtain ⟨C,hC,h⟩ := compare_solution (X := World n ι) (F := speed d) hs
    (z := fun r => ambientFlow d hs he hn r s) (ambient_spec d hs he hn s).2 hT
  refine ⟨C,hC,?_⟩
  intro w hw t ht
  have hh := h (fun r => ambientFlow d hs he hn r w) (ambient_spec d hs he hn w).2
  rw [(ambient_spec d hs he hn w).1,(ambient_spec d hs he hn s).1,← dist_eq_norm] at hh
  rw [dist_eq_norm]
  exact hh hw t ht

theorem ambient_map_continuous (t : ℝ) : Continuous (ambientFlow d hs he hn t) :=
  (ambient_continuous d hs he hn).comp
    (show Continuous (fun s : World n ι => (t,s)) from continuous_const.prodMk continuous_id)

def ambientHomeomorph (t : ℝ) : World n ι ≃ₜ World n ι where
  toFun := ambientFlow d hs he hn t
  invFun := ambientFlow d hs he hn (-t)
  left_inv := fun s => by rw [← ambient_add,neg_add_cancel,(ambient_spec d hs he hn s).1]
  right_inv := fun s => by rw [← ambient_add,add_neg_cancel,(ambient_spec d hs he hn s).1]
  continuous_toFun := ambient_map_continuous d hs he hn t
  continuous_invFun := ambient_map_continuous d hs he hn (-t)

end SeedCore.V5.GrowthU
