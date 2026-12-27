import SeedCore.V5.LiePotential.LieAWitness
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Współczynnik kwadratowy rzeczywistego strumienia

Przy zerowym polu i zerowym pędzie drugą pochodną strumienia
wyznacza sama rotacja prądu początkowego. Kontrola reszty działa
po obu stronach zera i daje znak na całym przebitym otoczeniu.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM (Couplings)
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict (flux_derivative flux_neg magnetic_eq_zero_iff)
open scoped Topology

/-- Oszacowanie Peana wyprowadzone ze zwykłego twierdzenia o wartości
średniej. Wystarcza druga pochodna w jednym punkcie. -/
theorem quadratic_estimate {f g : ℝ → ℝ} {a : ℝ} (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g a 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ → |f t - a / 2 * t ^ 2| < ε * t ^ 2 := by
  let F : ℝ → ℝ := fun t => f t - a / 2 * t ^ 2
  let G : ℝ → ℝ := fun t => g t - a * t
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    refine ((hf t).sub (((hasDerivAt_id' t).pow 2).const_mul (a / 2))).congr_deriv ?_
    dsimp [G]
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h₀ : F 0 = 0 := by simp [F, hf₀]
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhdsWithin_iff.mp
    (hg.tendsto_slope (Metric.ball_mem_nhds _ hε))
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ
  have hM : ∃ s : ℝ, 0 < |s| ∧ |s| < |t| ∧ G s = F t / t := by
    rcases (abs_pos.mp ht).lt_or_gt with hn | hp
    · obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope F G hn hc.continuousOn (fun s _ => hd s)
      rw [h₀,zero_sub,zero_sub,neg_div_neg_eq] at hm
      exact ⟨s,abs_pos.mpr hs.2.ne,by rw [abs_of_neg hs.2,abs_of_neg hn]; exact neg_lt_neg hs.1,hm⟩
    · obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope F G hp hc.continuousOn (fun s _ => hd s)
      rw [h₀,sub_zero,sub_zero] at hm
      exact ⟨s,abs_pos.mpr hs.1.ne',by rw [abs_of_pos hs.1,abs_of_pos hp]; exact hs.2,hm⟩
  obtain ⟨s,hs,hst,hm⟩ := hM
  have hs₀ := abs_pos.mp hs
  have h₁ : dist (slope g 0 s) a < ε := hi
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hst.trans htδ, hs₀⟩
  rw [Real.dist_eq, slope_def_field, hg₀, sub_zero, sub_zero,
    div_sub' hs₀, mul_comm s a, abs_div, div_lt_iff₀ hs] at h₁
  have h₂ : |G s| < ε * |t| := lt_trans h₁ (mul_lt_mul_of_pos_left hst hε)
  rw [hm,abs_div,div_lt_iff₀ ht,mul_assoc,← abs_mul,← sq,abs_of_nonneg (sq_nonneg t)] at h₂
  exact h₂

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {q : ℝ} {D P : DiracField n} {z : ℝ → State2 n}

def faceSignal (z : ℝ → State2 n) (a b : Fin 3) (x : Sites n) (t : ℝ) : ℝ :=
  flux (z t).2.1 a b x

/-- Znak przy prądzie zależy od konwencji A′ = −E. -/
theorem ExactPair.acceleration (h : ExactPair c u q ((D,P),0,0) z)
    (a b : Fin 3) (x : Sites n) :
    faceSignal z a b x 0 = 0 ∧ HasDerivAt (faceSignal z a b x) 0 0 ∧
      HasDerivAt (deriv (faceSignal z a b x))
        (flux (q • twoSpeciesCurrent c.r q 0 D P) a b x) 0 := by
  let J := fun t => q • twoSpeciesCurrent c.r q (z t).2.1 (z t).1.1 (z t).1.2
  have hd (t : ℝ) : HasDerivAt (faceSignal z a b x) (-flux (z t).2.2 a b x) t := by
    have hh := flux_derivative (A := fun s => (z s).2.1) (D := -(z t).2.2) (h.two.2.2.1 t) a b x
    rw [flux_neg] at hh
    exact hh
  have h₀ : flux (z 0).2.1 = 0 := by
    rw [h.start]
    funext a b x
    exact flux_zero a b x
  refine ⟨congrFun (congrFun (congrFun h₀ a) b) x, (hd 0).congr_deriv ?_,?_⟩
  · rw [h.start]
    exact (congrArg Neg.neg (flux_zero a b x)).trans neg_zero
  have he : deriv (faceSignal z a b x) = fun t => -flux (z t).2.2 a b x :=
    funext fun t => (hd t).deriv
  rw [he]
  refine (flux_derivative (A := fun t => (z t).2.2) (D := magnetic (z 0).2.1 - J 0)
    (h.two.2.2.2 0) a b x).neg.congr_deriv ?_
  rw [(magnetic_eq_zero_iff _).mpr h₀,zero_sub,flux_neg]
  simp only [Pi.neg_apply,neg_neg]
  dsimp only [J]
  rw [h.start]

theorem ExactPair.quadratic (h : ExactPair c u q ((D,P),0,0) z)
    (a b : Fin 3) (x : Sites n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ →
      |faceSignal z a b x t - flux (q • twoSpeciesCurrent c.r q 0 D P) a b x / 2 * t ^ 2| <
        ε * t ^ 2 := by
  obtain ⟨h₀,h₁,h₂⟩ := h.acceleration a b x
  refine quadratic_estimate h₀ h₁.deriv (fun t => ?_) h₂ hε
  exact (flux_derivative (A := fun s => (z s).2.1) (D := -(z t).2.2)
    (h.two.2.2.1 t) a b x).differentiableAt.hasDerivAt

end SeedCore.V5.LieA
