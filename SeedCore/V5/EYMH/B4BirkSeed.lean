import SeedCore.V5.EYMH.B4BirkMass
import SeedCore.L5_BPSIntegralAndRNAsymptotics

/-!
Comparison with the charge and mass conventions of the existing SEED results.
Here M denotes geometrized mass (the argument called m in rnPsi and rnChi).
There is no scalar charge in the electrovacuum equations.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

namespace Areal

variable {m : Areal} {U : Set Plane} {k : ℝ} {p : Plane}

theorem Solves.enclosed_derivative (he : m.Solves k U) (h : m.RegularOn U) (hp : p ∈ U) :
    fderiv ℝ m.enclosed p er = k / (2 * p.2 ^ 2) := by
  have hd := (h.smooth hp).dF (h.lorentz p hp).ne'
  have hr := (h.radius p hp).ne'
  have hg : DifferentiableAt ℝ m.enclosed p :=
    quotient_at (differentiableAt_snd.mul ((differentiableAt_const (1 : ℝ)).sub hd))
      (differentiableAt_const (2 : ℝ)) two_ne_zero
  have hs := ((along_radius p er).mul
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (along hd er))).div_const 2
  rw [(along hg er).unique hs, (he.constraints h hp).F_radius (h.smooth hp) (h.lorentz p hp).ne']
  simp only [er, S, zero_smul, add_zero]
  field_simp
  ring

/-- At unit magnetic charge the radial mass equation agrees exactly with
the embedded Abelian `w = 0, h = 1` sector of the SEED BFM equation. -/
theorem Solves.seed_mass (αG lam : ℝ) (he : m.Solves (chargeTerm αG 0 1) U)
    (h : m.RegularOn U) (hp : p ∈ U) :
    fderiv ℝ m.enclosed p er = bfmMassDeriv αG lam p.2 (m.F p) 0 0 1 0 ∧
    bfmLogADeriv αG p.2 0 0 = 0 := by
  rw [he.enclosed_derivative h hp]
  simp [chargeTerm, bfmMassDeriv, bfmLogADeriv, div_eq_mul_inv]

end Areal

/-- Exact isotropic ratio r/x, equal to the square of the conformal factor. -/
def isoRatio (M k x : ℝ) : ℝ := 1 + M / x + (M ^ 2 - k) / (4 * x ^ 2)

def isoRad (M k x : ℝ) : ℝ := x * isoRatio M k x

def isoJac (M k x : ℝ) : ℝ := 1 - (M ^ 2 - k) / (4 * x ^ 2)

theorem isoRad_deriv (M k : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (isoRad M k) (isoJac M k x) x := by
  have hi := hasDerivAt_id' x
  have hd := ((hi.pow 2).const_mul 4)
  have he := (hasDerivAt_const x (M ^ 2 - k)).div hd
    (by simpa using mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) (pow_ne_zero 2 hx))
  have hm := (hasDerivAt_const x M).div hi hx
  convert! hi.mul (((hasDerivAt_const x (1 : ℝ)).add hm).add he) using 1
  unfold isoJac
  norm_num
  field_simp
  ring

theorem iso_lapse (M k : ℝ) {x : ℝ} (hx : x ≠ 0) (hp : isoRatio M k x ≠ 0) :
    rn M k (isoRad M k x) = (isoJac M k x / isoRatio M k x) ^ 2 := by
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hp)]
  calc
    _ = isoRatio M k x ^ 2 - 2 * M / x * isoRatio M k x + k / x ^ 2 := by
      unfold rn isoRad
      field_simp
    _ = _ := by
      unfold isoRatio isoJac
      field_simp
      ring

theorem iso_radial_metric (M k : ℝ) {x : ℝ} (hx : x ≠ 0)
    (hp : isoRatio M k x ≠ 0) (hj : isoJac M k x ≠ 0) :
    (1 / rn M k (isoRad M k x)) * deriv (isoRad M k) x ^ 2 = isoRatio M k x ^ 2 := by
  rw [iso_lapse M k hx hp, (isoRad_deriv M k hx).deriv]
  field_simp

theorem seed_schwarzschild (M : ℝ) {x : ℝ} (hx : x ≠ 0) (hp : schwPsi M x ≠ 0) :
    isoRatio M 0 x = schwPsi M x ^ 2 ∧
    isoJac M 0 x / isoRatio M 0 x = schwAlpha M x := by
  have h₁ : isoRatio M 0 x = schwPsi M x ^ 2 := by
    unfold isoRatio schwPsi
    field_simp
    ring
  have h₂ : isoJac M 0 x = (1 - M / (2 * x)) * schwPsi M x := by
    unfold isoJac schwPsi
    field_simp
    ring
  refine ⟨h₁, ?_⟩
  rw [h₁, h₂]
  change _ = (1 - M / (2 * x)) / schwPsi M x
  field_simp

/-- Exact polynomial residuals of the order-two SEED expressions for pure magnetic charge.
Both residuals start at order three in inverse isotropic radius. -/
theorem seed_RN_residuals (M αG Q : ℝ) {x : ℝ} (hx : x ≠ 0) :
    let k := chargeTerm αG 0 Q
    rnPsi M αG Q 0 x ^ 2 - isoRatio M k x = -M * k / (8 * x ^ 3) + k ^ 2 / (64 * x ^ 4) ∧
    rnPsi M αG Q 0 x * rnChi M αG Q 0 x - isoJac M k x =
      M * k / (4 * x ^ 3) - 3 * k ^ 2 / (64 * x ^ 4) := by
  dsimp only [chargeTerm, rnPsi, rnChi, isoRatio, isoJac]
  constructor <;> field_simp <;> ring

end SeedCore.V5.B4Birk
