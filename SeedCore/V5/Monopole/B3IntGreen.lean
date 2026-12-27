import SeedCore.V5.Monopole.B3IntDifferential
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Abel

/-!
# Twierdzenie Greena dla pojedynczej łaty

Współrzędne prostokąta to θ (pozioma) i φ (pionowa). Dodatni obieg
prowadzi w prawo na dolnym boku i do góry na prawym boku.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Set MeasureTheory

def line (s : ℝ) (f : ℝ → Space) (a b : ℝ) : ℝ :=
  ∫ t in a..b, potential s (f t) (deriv f t)

variable {n : Plane → Space}

theorem theta_smooth (h : ContDiff ℝ 2 n) (y : ℝ) :
    ContDiff ℝ 2 (fun t => n (t, y)) :=
  h.comp (contDiff_id.prodMk contDiff_const)

theorem phi_smooth (h : ContDiff ℝ 2 n) (x : ℝ) :
    ContDiff ℝ 2 (fun t => n (x, t)) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem line_theta (h : ContDiff ℝ 2 n) (s y a b : ℝ) :
    line s (fun t => n (t, y)) a b = ∫ t in a..b, pull s n (1, 0) (t, y) := by
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (potential s (n (t, y))) (theta_deriv h t y).deriv

theorem line_phi (h : ContDiff ℝ 2 n) (s x c d : ℝ) :
    line s (fun t => n (x, t)) c d = ∫ t in c..d, pull s n (0, 1) (x, t) := by
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (potential s (n (x, t))) (phi_deriv h x t).deriv

/-- Rzeczywista całka na prostokącie w dziedzinie jednego potencjału Diraca.
Założenie o mianowniku dotyczy całej domkniętej komórki. -/
theorem area_eq_lines {s a b c d : ℝ} (h : ContDiff ℝ 2 n) (hn : ∀ p, ‖n p‖ = 1)
    (hs : s ^ 2 = 1) (hz : ∀ p ∈ uIcc a b ×ˢ uIcc c d, n p 2 + s ≠ 0) :
    area n a b c d =
      line s (fun t => n (t, c)) a b - line s (fun t => n (t, d)) a b +
      (line s (fun t => n (b, t)) c d - line s (fun t => n (a, t)) c d) := by
  let F := pull s n (0, 1)
  let G := pull s n (1, 0)
  let S := uIcc a b ×ˢ uIcc c d
  let D := fun p => fderiv ℝ F p (1, 0) + (-fderiv ℝ G p) (0, 1)
  have hf (p) (hp : p ∈ S) : DifferentiableAt ℝ F p := pull_diff h (hz p hp) _
  have hg (p) (hp : p ∈ S) : DifferentiableAt ℝ G p := pull_diff h (hz p hp) _
  have he : EqOn D (density n) S := by
    intro p hp
    change fderiv ℝ F p (1, 0) + -(fderiv ℝ G p (0, 1)) = density n p
    rw [← sub_eq_add_neg]
    exact curl_pull h hn hs (hz p hp)
  have hi : IntegrableOn D S :=
    ((density_continuous h).continuousOn.congr he).integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)
  have hsub : Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d) ⊆ S :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have green := integral2_divergence_prod_of_hasFDerivAt F (-G) (fderiv ℝ F)
    (fun p => -fderiv ℝ G p) a c b d
    (fun p hp => (hf p hp).continuousAt.continuousWithinAt)
    (fun p hp => (hg p hp).neg.continuousAt.continuousWithinAt)
    (fun p hp => (hf p (hsub hp)).hasFDerivAt)
    (fun p hp => (hg p (hsub hp)).hasFDerivAt.neg) hi
  have heq : area n a b c d = ∫ x in a..b, ∫ y in c..d, D (x, y) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    exact intervalIntegral.integral_congr fun y hy => (he (x := (x, y)) ⟨hx, hy⟩).symm
  rw [heq, line_theta h, line_theta h, line_phi h, line_phi h]
  refine green.trans ?_
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, F, G]
  abel

end SeedCore.V5.B3Int
