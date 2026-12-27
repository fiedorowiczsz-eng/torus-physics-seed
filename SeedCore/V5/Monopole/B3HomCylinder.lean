import SeedCore.V5.Monopole.B3HomClosure
import SeedCore.V5.Monopole.B3HomIntegrals
import Mathlib.Analysis.Calculus.MeanValue

/-!
# B3.1. Niezmienniczość w parametrach sferycznych

Osie przestrzeni parametrów to kolejno `s, θ, φ`. Stosujemy tylko warunki
na wartości mapy na biegunach i szwie. Równości odpowiednich pochodnych
wynikają z równości krzywych i reguły łańcuchowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open SeedCore.L5_BPSHedgehog Real

abbrev Params := ℝ × ℝ × ℝ

def eTime : Params := (1, 0, 0)
def eTheta : Params := (0, 1, 0)
def ePhi : Params := (0, 0, 1)

/-- Przekrój rodziny przez chwilę `s`. -/
def slice (F : Params → Space) (s θ φ : ℝ) : Space := F (s, θ, φ)

theorem timeLine_hasDerivAt (s θ φ : ℝ) :
    HasDerivAt (fun t => (t, θ, φ)) eTime s :=
  (hasDerivAt_id' s).prodMk (hasDerivAt_const s (θ, φ))

theorem thetaLine_hasDerivAt (s θ φ : ℝ) :
    HasDerivAt (fun t => (s, t, φ)) eTheta θ :=
  (hasDerivAt_const θ s).prodMk ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ φ))

theorem phiLine_hasDerivAt (s θ φ : ℝ) :
    HasDerivAt (fun p => (s, θ, p)) ePhi φ :=
  (hasDerivAt_const φ s).prodMk ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id' φ))

variable {F : Params → Space}

theorem slice_hasDerivAt_time (hF : Differentiable ℝ F) (s θ φ : ℝ) :
    HasDerivAt (fun t => F (t, θ, φ)) (fderiv ℝ F (s, θ, φ) eTime) s :=
  (hF (s, θ, φ)).hasFDerivAt.comp_hasDerivAt s (timeLine_hasDerivAt s θ φ)

theorem slice_hasDerivAt_theta (hF : Differentiable ℝ F) (s θ φ : ℝ) :
    HasDerivAt (fun t => F (s, t, φ)) (fderiv ℝ F (s, θ, φ) eTheta) θ :=
  (hF (s, θ, φ)).hasFDerivAt.comp_hasDerivAt θ (thetaLine_hasDerivAt s θ φ)

theorem slice_hasDerivAt_phi (hF : Differentiable ℝ F) (s θ φ : ℝ) :
    HasDerivAt (fun p => F (s, θ, p)) (fderiv ℝ F (s, θ, φ) ePhi) φ :=
  (hF (s, θ, φ)).hasFDerivAt.comp_hasDerivAt φ (phiLine_hasDerivAt s θ φ)

theorem density_slice (hF : Differentiable ℝ F) (s θ φ : ℝ) :
    density (slice F s) θ φ = component F eTheta ePhi (s, θ, φ) := by
  unfold density slice component
  rw [(slice_hasDerivAt_theta hF s θ φ).deriv, (slice_hasDerivAt_phi hF s θ φ).deriv]

/-- Na biegunie krzywa azymutalna jest stała, więc znika cały składnik brzegowy. -/
theorem component_at_pole (hF : Differentiable ℝ F) {k : ℝ}
    (hpole : ∀ s φ, F (s, k, φ) = F (s, k, 0)) (s φ : ℝ) :
    component F eTime ePhi (s, k, φ) = 0 := by
  have he : (fun p => F (s, k, p)) = (fun _ : ℝ => F (s, k, 0)) := funext (hpole s)
  rw [component, ← (slice_hasDerivAt_phi hF s k φ).deriv, he, deriv_const, det3_zero_right]

/-- Na szwie pokrywają się krzywe czasu i kolatytudy, a więc również
pochodne styczne do obu brzegów. -/
theorem component_at_seam (hF : Differentiable ℝ F)
    (hseam : ∀ s θ, F (s, θ, 2 * π) = F (s, θ, 0)) (s θ : ℝ) :
    component F eTime eTheta (s, θ, 2 * π) = component F eTime eTheta (s, θ, 0) := by
  have hs : (fun t => F (t, θ, 2 * π)) = (fun t => F (t, θ, 0)) :=
    funext (fun t => hseam t θ)
  have ht : (fun t => F (s, t, 2 * π)) = (fun t => F (s, t, 0)) := funext (hseam s)
  unfold component
  rw [hseam s θ, ← (slice_hasDerivAt_time hF s θ (2 * π)).deriv,
    ← (slice_hasDerivAt_theta hF s θ (2 * π)).deriv, hs, ht,
    (slice_hasDerivAt_time hF s θ 0).deriv, (slice_hasDerivAt_theta hF s θ 0).deriv]

/-- Całka z pochodnej gęstości w czasie jest zerowa. -/
theorem integral_variation_zero (hF : ContDiff ℝ 2 F) (hunit : ∀ x, ‖F x‖ = 1)
    (hnorth : ∀ s φ, F (s, 0, φ) = F (s, 0, 0))
    (hsouth : ∀ s φ, F (s, π, φ) = F (s, π, 0))
    (hseam : ∀ s θ, F (s, θ, 2 * π) = F (s, θ, 0)) (s : ℝ) :
    (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, variation F eTime eTheta ePhi (s, θ, φ)) = 0 := by
  have hd := hF.differentiable (by norm_num)
  have hj : Continuous (fun x : ℝ × ℝ => (s, x.1, x.2)) := by fun_prop
  simp_rw [variation_closed hF hunit eTime eTheta ePhi]
  apply integral_rectangle_boundary_cancel
    (B := fun θ φ => component F eTime ePhi (s, θ, φ))
    (C := fun θ φ => component F eTime eTheta (s, θ, φ))
    (U := fun θ φ => variation F eTheta eTime ePhi (s, θ, φ))
    (V := fun θ φ => variation F ePhi eTime eTheta (s, θ, φ))
  · exact (continuous_variation hF _ _ _).comp hj
  · exact (continuous_variation hF _ _ _).comp hj
  · exact fun θ φ => component_hasDerivAt hF (thetaLine_hasDerivAt s θ φ) _ _
  · exact fun θ φ => component_hasDerivAt hF (phiLine_hasDerivAt s θ φ) _ _
  · intro φ
    rw [component_at_pole hd hsouth, component_at_pole hd hnorth]
  · exact component_at_seam hd hseam s

/-- Rzeczywista pochodna znormalizowanej całki stopnia. -/
theorem degree_slice_hasDerivAt_zero (hF : ContDiff ℝ 2 F) (hunit : ∀ x, ‖F x‖ = 1)
    (hnorth : ∀ s φ, F (s, 0, φ) = F (s, 0, 0))
    (hsouth : ∀ s φ, F (s, π, φ) = F (s, π, 0))
    (hseam : ∀ s θ, F (s, θ, 2 * π) = F (s, θ, 0)) (s : ℝ) :
    HasDerivAt (fun t => degree (slice F t)) 0 s := by
  have hd := hasDerivAt_rectangle (continuous_component hF eTheta ePhi)
    (continuous_variation hF eTime eTheta ePhi)
    (fun t θ φ => component_hasDerivAt hF (timeLine_hasDerivAt t θ φ) eTheta ePhi)
    0 π 0 (2 * π) s
  rw [integral_variation_zero hF hunit hnorth hsouth hseam s] at hd
  simp only [degree, density_slice (hF.differentiable (by norm_num))]
  simpa only [mul_zero] using hd.const_mul (1 / (4 * π))

/-- Niezmienniczość dla dowolnej rodziny kątowej klasy `C²` z wartościami
na sferze i zgodnymi wartościami na szwie i biegunach. -/
theorem degree_slice_eq (hF : ContDiff ℝ 2 F) (hunit : ∀ x, ‖F x‖ = 1)
    (hnorth : ∀ s φ, F (s, 0, φ) = F (s, 0, 0))
    (hsouth : ∀ s φ, F (s, π, φ) = F (s, π, 0))
    (hseam : ∀ s θ, F (s, θ, 2 * π) = F (s, θ, 0)) (s t : ℝ) :
    degree (slice F s) = degree (slice F t) := by
  have hd := degree_slice_hasDerivAt_zero hF hunit hnorth hsouth hseam
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t

end SeedCore.V5.B3Hom
end
