import SeedCore.V5.EYMH.B4EYEuler
import SeedCore.L5_UnifiedEYMHPlebanski

/-!
# Identyfikacja z normalizacją BFM w SEED v4

Dwie prawe strony geometryczne są dokładnie funkcjami z v4. Dwa równania
materii są podane w postaci strumieniowej, bez dzielenia przez N.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Coord SeedCore.L5_UnifiedEYMHPlebanski

def radialA (f : Fields) (r : ℝ) : ℝ := Real.exp (f logA r)
def radialN (f : Fields) (r : ℝ) : ℝ := metricN r (f mass r)

def fluxW (f : Fields) (r : ℝ) : ℝ :=
  radialA f r * radialN f r * deriv (f yangMills) r

def fluxH (f : Fields) (r : ℝ) : ℝ :=
  radialA f r * radialN f r * r ^ 2 * deriv (f higgs) r

/-- Obie prawe strony BFM istniejące w module v4. -/
def GravityAt (αG lam : ℝ) (f : Fields) (r : ℝ) : Prop :=
  HasDerivAt (f mass)
    (bfmMassDeriv αG lam r (radialN f r) (f yangMills r) (deriv (f yangMills) r)
      (f higgs r) (deriv (f higgs) r)) r ∧
  HasDerivAt (f logA)
    (bfmLogADeriv αG r (deriv (f yangMills) r) (deriv (f higgs) r)) r

/-- Pełne równania materii dla `W,H` w tej samej normalizacji. -/
def MatterAt (lam : ℝ) (f : Fields) (r : ℝ) : Prop :=
  HasDerivAt (fluxW f) (radialA f r *
    (f yangMills r * (((f yangMills r) ^ 2 - 1) / r ^ 2 + (f higgs r) ^ 2))) r ∧
  HasDerivAt (fluxH f) (radialA f r *
    (2 * (f yangMills r) ^ 2 * f higgs r +
      lam * r ^ 2 * f higgs r * ((f higgs r) ^ 2 - 1))) r

def BFMAt (αG lam : ℝ) (f : Fields) (r : ℝ) : Prop :=
  GravityAt αG lam f r ∧ MatterAt lam f r

theorem radialA_pos (f : Fields) (r : ℝ) : 0 < radialA f r := Real.exp_pos _

theorem radialA_log (f : Fields) (r : ℝ) : Real.log (radialA f r) = f logA r :=
  Real.log_exp _

theorem mass_density_eq_v4 (αG lam r : ℝ) (z : Jet) :
    αG * energy lam r z =
      bfmMassDeriv αG lam r (metricN r (z.q mass)) (z.q yangMills) (z.p yangMills)
        (z.q higgs) (z.p higgs) := by
  unfold energy potential kinetic bfmMassDeriv
  simp only [add_assoc]

theorem lapse_source_eq_v4 (αG : ℝ) {r : ℝ} (hr : r ≠ 0) (wp hp : ℝ) :
    αG * (2 / r * kinetic r wp hp) = bfmLogADeriv αG r wp hp := by
  unfold kinetic bfmLogADeriv
  field_simp [hr]

/-- Wariacja δ daje równanie masy. -/
theorem vary_logA_iff_mass (αG lam : ℝ) (f : Fields) {r : ℝ} (hr : r ≠ 0)
    (hm : DifferentiableAt ℝ (f mass) r) :
    EulerComponent αG lam f r logA ↔
      HasDerivAt (f mass)
        (bfmMassDeriv αG lam r (radialN f r) (f yangMills r) (deriv (f yangMills) r)
          (f higgs r) (deriv (f higgs) r)) r := by
  rw [euler_component_iff αG lam f hr]
  change HasDerivAt (fun _ : ℝ => (0 : ℝ))
    (radialA f r * (deriv (f mass) r - αG * energy lam r (jet f r))) r ↔ _
  rw [mass_density_eq_v4]
  have hz := hasDerivAt_const r (0 : ℝ)
  constructor
  · intro h
    have he := (mul_eq_zero.mp (h.unique hz)).resolve_left (radialA_pos f r).ne'
    exact hm.hasDerivAt.congr_deriv (sub_eq_zero.mp he)
  · intro h
    apply hz.congr_deriv
    rw [h.deriv]
    simp only [radialN, jet, sub_self, mul_zero]

/-- Wariacja μ daje równanie logarytmu A. -/
theorem vary_mass_iff_logA (αG lam : ℝ) (f : Fields) {r : ℝ} (hr : r ≠ 0)
    (hd : DifferentiableAt ℝ (f logA) r) :
    EulerComponent αG lam f r mass ↔
      HasDerivAt (f logA)
        (bfmLogADeriv αG r (deriv (f yangMills) r) (deriv (f higgs) r)) r := by
  rw [euler_component_iff αG lam f hr]
  change HasDerivAt (fun x => Real.exp (f logA x))
    (Real.exp (f logA r) * (αG * (2 / r * kinetic r
      (deriv (f yangMills) r) (deriv (f higgs) r)))) r ↔ _
  rw [lapse_source_eq_v4 αG hr]
  constructor
  · intro h
    exact hd.hasDerivAt.congr_deriv
      (mul_left_cancel₀ (Real.exp_pos _).ne' (hd.hasDerivAt.exp.unique h))
  · exact fun h => h.exp

theorem gravity_iff_v4 (αG lam : ℝ) (f : Fields) {r : ℝ} (hr : r ≠ 0)
    (hm : DifferentiableAt ℝ (f mass) r) (hd : DifferentiableAt ℝ (f logA) r) :
    (EulerComponent αG lam f r mass ∧ EulerComponent αG lam f r logA) ↔
      GravityAt αG lam f r := by
  rw [vary_mass_iff_logA αG lam f hr hd, vary_logA_iff_mass αG lam f hr hm]
  exact and_comm

theorem scaled_derivative_iff {c : ℝ} (hc : c ≠ 0) (g : ℝ → ℝ) (y r : ℝ) :
    HasDerivAt (fun x => c * g x) (c * y) r ↔ HasDerivAt g y r := by
  constructor
  · intro h
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h.const_mul c⁻¹
  · exact fun h => h.const_mul c

theorem matter_components_iff {αG : ℝ} (hα : αG ≠ 0) (lam : ℝ) (f : Fields)
    {r : ℝ} (hr : r ≠ 0) :
    (EulerComponent αG lam f r yangMills ∧ EulerComponent αG lam f r higgs) ↔
      MatterAt lam f r := by
  rw [euler_component_iff αG lam f hr, euler_component_iff αG lam f hr]
  exact and_congr
    (scaled_derivative_iff (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hα) (fluxW f)
      (radialA f r * sourceW r (f yangMills r) (f higgs r)) r)
    (scaled_derivative_iff (neg_ne_zero.mpr hα) (fluxH f)
      (radialA f r * sourceH lam r (f yangMills r) (f higgs r)) r)

/-- Równoważność punktowa dla obu znaków sprzężenia oraz dowolnego λ.
Warunku `N ≠ 0` nie trzeba dodawać w postaci strumieniowej. -/
theorem euler_iff_bfm {αG : ℝ} (hα : αG ≠ 0) (lam : ℝ) (f : Fields)
    {r : ℝ} (hr : r ≠ 0) (hm : DifferentiableAt ℝ (f mass) r)
    (hd : DifferentiableAt ℝ (f logA) r) :
    EulerLagrangeAt αG lam f r ↔ BFMAt αG lam f r := by
  rw [euler_components, gravity_iff_v4 αG lam f hr hm hd, matter_components_iff hα lam f hr]
  rfl

theorem euler_zero_iff_gravity (lam : ℝ) (f : Fields) {r : ℝ} (hr : r ≠ 0)
    (hm : DifferentiableAt ℝ (f mass) r) (hd : DifferentiableAt ℝ (f logA) r) :
    EulerLagrangeAt 0 lam f r ↔ GravityAt 0 lam f r := by
  rw [euler_components, gravity_iff_v4 0 lam f hr hm hd, euler_component_iff 0 lam f hr,
    euler_component_iff 0 lam f hr]
  refine and_iff_left ⟨?_, ?_⟩ <;>
    unfold radialMomentum radialForce <;>
    simpa only [momentum, force, neg_zero, mul_zero, zero_mul] using
      hasDerivAt_const r (0 : ℝ)

end SeedCore.V5.B4EY
