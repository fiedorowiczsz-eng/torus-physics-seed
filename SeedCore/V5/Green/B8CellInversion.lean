import SeedCore.V5.Green.B8Translations

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open InnerProductSpace Laplacian

/-- The weak identity can be supplied independently by continuum regularization
or by the neutralized SEED solve in the expanding-box limit. -/
def Fundamental := ∀ f : X → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    (∫ x, coulomb x * (-Δ f x)) = f 0

theorem fundamental_inverse (h : Fundamental) {f : X → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) : potential coulomb (fun x => -Δ f x) = f := by
  funext x
  have he := h (fun z => f (x-z)) (hf.comp (contDiff_const.sub contDiff_id)) (shift_compact hs x)
  simp only [shift_lap hf,sub_zero] at he
  exact he

theorem recover_grid (fund : Fundamental) {N : ℕ → ℕ} {h : ℕ → ℝ} (H : Refinement N h)
    {f : X → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : Site, ‖position (h j) z‖ ≤ R →
      |solve (N j) (h j) (fun x => -Δ f x) z - f (position (h j) z)| < ε := by
  simpa only [fundamental_inverse fund hf hs] using
    grid_limit H (lap_continuous hf) (lap_compact hs) R hε

end SeedCore.V5.B8PhysicalGreen
