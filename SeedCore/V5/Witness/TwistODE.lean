import SeedCore.V5.YangMills.B1YMPicard
import SeedCore.V5.Unification.UniFlavour
import SeedCore.V5.Witness.PullGridPeriod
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Twist

open SeedCore.V5.Product SeedCore.V5.PullGrid
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

/-- Opposite momenta on the two parity classes, with a period-three phase.
The same initial state is used for the zero-field and strong-field tests. -/
def pitch := 2 * pi / 3

def push (K u : ℝ) := -4*u - K * Real.cos (pitch + u)

def vector (K : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.2.1, push K s.1, -Real.sin (pitch + s.1))

theorem vector_smooth (K : ℝ) : ContDiff ℝ 1 (vector K) := by
  unfold vector push
  fun_prop

theorem vector_bound (K : ℝ) (s : ℝ × ℝ × ℝ) :
    ‖vector K s‖ ≤ 4 * ‖s‖ + (1 + |K|) := by
  have hx : |s.1| ≤ ‖s‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le s
  have hv : |s.2.1| ≤ ‖s‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le s.2).trans (norm_snd_le s)
  have hk := abs_nonneg K
  have hs := norm_nonneg s
  rw [vector,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  refine max_le (by linarith) (max_le ?_ ?_)
  · unfold push
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    linarith [mul_le_of_le_one_right hk (Real.abs_cos_le_one (pitch + s.1))]
  · rw [abs_neg]
    linarith [Real.abs_sin_le_one (pitch + s.1)]

structure Orbit (K : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  clock : ℝ → ℝ
  flat : u 0 = 0
  rest : v 0 = 0
  phase : clock 0 = 0
  speed : ∀ t, HasDerivAt u (v t) t
  force : ∀ t, HasDerivAt v (push K (u t)) t
  rotation : ∀ t, HasDerivAt clock (-Real.sin (pitch + u t)) t

theorem global (K : ℝ) : Nonempty (Orbit K) := by
  have bound (T : ℝ) (_ : 0 < T) :
      ∃ R : ℝ, ∀ (s : ℝ → ℝ × ℝ × ℝ) (η : ℝ → ℝ), s 0 = 0 → (∀ t, |η t| ≤ 1) →
        (∀ t ∈ Set.Icc (-T) T, HasDerivAt s (η t • vector K (s t)) t) →
        ∀ t ∈ Set.Icc (-T) T, ‖s t‖ ≤ R := by
    obtain ⟨R,hR⟩ := gronwall_window 0 4 (1+|K|) T
    refine ⟨R, fun s η hs hη hd t ht => ?_⟩
    have hg (w : ℝ) (_ : w ∈ Set.Icc (-T) T) :
        ‖η w • vector K (s w)‖ ≤ 4 * ‖s w‖ + (1 + |K|) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hη w)).trans (vector_bound K _)
    have h := symmetric_growth hd hg t ht
    rw [hs,norm_zero] at h
    exact h.trans (hR t ht)
  obtain ⟨s,⟨hs,hd⟩,_⟩ := global_by_bound (vector_smooth K) 0 bound
  have h (t : ℝ) := (derivative_prod_iff _ _ _).mp (hd t)
  exact ⟨⟨fun t => (s t).1,fun t => (s t).2.1,fun t => (s t).2.2,
    congrArg Prod.fst hs,congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) hs,
    congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) hs,fun t => (h t).1,
    fun t => ((derivative_prod_iff _ _ _).mp (h t).2).1,
    fun t => ((derivative_prod_iff _ _ _).mp (h t).2).2⟩⟩

end SeedCore.V5.Twist
