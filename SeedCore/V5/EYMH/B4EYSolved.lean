import SeedCore.V5.EYMH.B4EYBFM
import SeedCore.V5.EYMH.B4EYFlux

/-!
# Postać normalna równań ODE i warunek zgodności przy N = 0

Po wykorzystaniu obu równań Einsteina składniki kinetyczne w pochodnej
`(AN)'/A` kasują się. Postać normalną wolno stosować wyłącznie przy `N ≠ 0`.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Coord SeedCore.L5_UnifiedEYMHPlebanski

def drift (αG lam r N w h : ℝ) : ℝ :=
  (1 - N - 2 * αG * potential lam r w h) / r

def driftW (αG lam : ℝ) (f : Fields) (r : ℝ) : ℝ :=
  drift αG lam r (radialN f r) (f yangMills r) (f higgs r)

def driftH (αG lam : ℝ) (f : Fields) (r : ℝ) : ℝ :=
  driftW αG lam f r * r ^ 2 + 2 * r * radialN f r

def weightW (f : Fields) (r : ℝ) : ℝ := radialA f r * radialN f r
def weightH (f : Fields) (r : ℝ) : ℝ := weightW f r * r ^ 2

def accelW (αG lam : ℝ) (f : Fields) (r : ℝ) : ℝ :=
  (sourceW r (f yangMills r) (f higgs r) - driftW αG lam f r * deriv (f yangMills) r) /
    radialN f r

def accelH (αG lam : ℝ) (f : Fields) (r : ℝ) : ℝ :=
  (sourceH lam r (f yangMills r) (f higgs r) - driftH αG lam f r * deriv (f higgs) r) /
    (radialN f r * r ^ 2)

def NormalAt (αG lam : ℝ) (f : Fields) (r : ℝ) : Prop :=
  GravityAt αG lam f r ∧ HasDerivAt (deriv (f yangMills)) (accelW αG lam f r) r ∧
    HasDerivAt (deriv (f higgs)) (accelH αG lam f r) r

theorem drift_identity (αG lam : ℝ) {r : ℝ} (hr : r ≠ 0) (N w wp h hp : ℝ) :
    bfmLogADeriv αG r wp hp * N + (1 - N - 2 * bfmMassDeriv αG lam r N w wp h hp) / r =
      drift αG lam r N w h := by
  rw [← lapse_source_eq_v4 αG hr]
  have hmass : bfmMassDeriv αG lam r N w wp h hp =
      αG * (N * kinetic r wp hp + potential lam r w h) := by
    unfold bfmMassDeriv kinetic potential
    simp only [add_assoc]
  rw [hmass, drift]
  ring

variable {αG lam r : ℝ} {f : Fields}

theorem GravityAt.weightW_derivative (hg : GravityAt αG lam f r) (hr : r ≠ 0) :
    HasDerivAt (weightW f) (radialA f r * driftW αG lam f r) r := by
  have hn := metric_derivative hr hg.1
  refine (hg.2.exp.mul hn).congr_deriv ?_
  unfold driftW
  rw [← drift_identity αG lam hr (radialN f r) (f yangMills r) (deriv (f yangMills) r)
    (f higgs r) (deriv (f higgs) r)]
  unfold radialA radialN
  ring

theorem GravityAt.weightH_derivative (hg : GravityAt αG lam f r) (hr : r ≠ 0) :
    HasDerivAt (weightH f) (radialA f r * driftH αG lam f r) r := by
  refine ((hg.weightW_derivative hr).mul ((hasDerivAt_id' r).fun_pow 2)).congr_deriv ?_
  unfold driftH weightW
  ring

theorem bfm_iff_normal (αG lam : ℝ) (f : Fields) {r : ℝ} (hr : r ≠ 0) (hn : radialN f r ≠ 0) :
    BFMAt αG lam f r ↔ NormalAt αG lam f r := by
  have ha := (radialA_pos f r).ne'
  apply and_congr_right
  intro hg
  have hwk : weightW f r = radialA f r * radialN f r := rfl
  have hw := flux_derivative_iff (deriv (f yangMills))
    (sourceW r (f yangMills r) (f higgs r)) hwk (hg.weightW_derivative hr) ha hn
  have hk : weightH f r = radialA f r * (radialN f r * r ^ 2) := mul_assoc _ _ _
  have hh := flux_derivative_iff (deriv (f higgs))
    (sourceH lam r (f yangMills r) (f higgs r)) hk (hg.weightH_derivative hr) ha
    (mul_ne_zero hn (pow_ne_zero 2 hr))
  exact and_congr hw hh

/-- Przy horyzoncie i istniejących drugich pochodnych strumienie dają
warunki pierwszego rzędu. -/
theorem matter_at_horizon (hg : GravityAt αG lam f r) (hr : r ≠ 0) (hn : radialN f r = 0)
    (hw : DifferentiableAt ℝ (deriv (f yangMills)) r)
    (hh : DifferentiableAt ℝ (deriv (f higgs)) r) :
    MatterAt lam f r ↔
      driftW αG lam f r * deriv (f yangMills) r = sourceW r (f yangMills r) (f higgs r) ∧
      driftH αG lam f r * deriv (f higgs) r = sourceH lam r (f yangMills r) (f higgs r) := by
  have ha := (radialA_pos f r).ne'
  have hz : weightW f r = 0 := by rw [weightW, hn, mul_zero]
  have hz' : weightH f r = 0 := by rw [weightH, hz, zero_mul]
  exact and_congr
    (flux_at_zero_iff _ hz (hg.weightW_derivative hr) ha hw.hasDerivAt)
    (flux_at_zero_iff _ hz' (hg.weightH_derivative hr) ha hh.hasDerivAt)

end SeedCore.V5.B4EY
