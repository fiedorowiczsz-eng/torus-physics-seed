import SeedCore.V5.Unification.UniVelocity
import SeedCore.V5.Unification.UniPointwise
import SeedCore.V5.Unification.UniHamilton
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

open scoped ENat

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model ι}

theorem Motion.translate {z : ℝ → World n ι} (hz : Motion d z) (u : ℝ) :
    Motion d (fun t => z (t + u)) := shift_velocity (F := speed d) hz u

/-- Neither competitor is assumed to preserve SU(2), Gauss, energy, or a
sector constraint. The equality at one time suffices. -/
theorem Motion.equality {z y : ℝ → World n ι} {t₀ : ℝ}
    (hz : Motion d z) (hy : Motion d y) (he : z t₀ = y t₀) : z = y := by
  funext t
  let T := |t - t₀| + 1
  have ht : 0 < T := by unfold T; positivity
  have hp : (fun r => z (r+t₀)) 0 = (fun r => y (r+t₀)) 0 := by simpa using he
  have h := unique_on_window (speed_smooth d) ht hp
    (fun s _ => hz.translate t₀ s) (fun s _ => hy.translate t₀ s)
  have heq := h (show t - t₀ ∈ Set.Icc (-T) T from abs_le.mp (by unfold T; linarith))
  simpa only [sub_add_cancel] using heq

theorem LocalSystem.equality {z y : ℝ → World n ι} {t₀ : ℝ}
    (hz : LocalSystem d z) (hy : LocalSystem d y) (he : z t₀ = y t₀) : z = y :=
  ((local_equations d z).mp hz).equality ((local_equations d y).mp hy) he

theorem initial_fixed {z : ℝ → World n ι} (hz : Motion d z) {S : World n ι → World n ι}
    (hS : ∀ w, Motion d w → Motion d (S ∘ w)) (t₀ : ℝ) :
    S (z t₀) = z t₀ ↔ ∀ t, S (z t) = z t :=
  ⟨fun h => congrFun ((hS _ hz).equality hz (t₀ := t₀) h),fun h => h _⟩

theorem identity_single_field (d : Model ι) (z : ℝ → World n ι) :
    HamiltonPath d z ↔ (∀ t, valid (z t)) ∧ LocalSystem d z := by
  rw [canonical_path,local_equations]

theorem initial_stability {z : ℝ → World n ι} (hz : Motion d z) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y, Motion d y → ‖y 0 - z 0‖ * C < 1 →
      ∀ t ∈ Set.Icc (-T) T, ‖y t - z t‖ ≤ ‖y 0 - z 0‖ * C :=
  compare_solution (X := World n ι) (F := speed d) (speed_smooth d) (z := z) hz hT

theorem Motion.regular {z : ℝ → World n ι} (hz : Motion d z) : ContDiff ℝ 2 z := by
  have h (t : ℝ) : HasDerivAt z (speed d (z t)) t := hz t
  have h1 : ContDiff ℝ 1 z := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (h t).differentiableAt,?_⟩
    erw [show deriv z = (speed d) ∘ z from funext fun t => (h t).deriv]
    exact (speed_smooth d).continuous.comp
      (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl,contDiff_succ_iff_deriv]
  refine ⟨fun t => (h t).differentiableAt,?_,?_⟩
  · simp
  · erw [show deriv z = (speed d) ∘ z from funext fun t => (h t).deriv]
    exact (speed_smooth d).comp h1

end SeedCore.V5.Product
