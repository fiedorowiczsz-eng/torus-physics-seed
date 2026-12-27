import SeedCore.V5.EYMH.B4BirkConstraints
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Closed differential forms for Schwarzschild time and for a regular null
coordinate. Closure is deduced from the three projected Einstein equations.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.Areal

variable (m : Areal)

/-- A signed square root of the negative determinant, with sign chosen locally. -/
def root (ε : ℝ) (p : Plane) : ℝ := ε * Real.sqrt (m.D p)

def shift (p : Plane) : ℝ := -(m.root 1 p * m.X p) / m.A p

def nullShift (ε : ℝ) (p : Plane) : ℝ := m.root ε p * m.B p / (m.root ε p + m.X p)

variable {m} {p : Plane} {U : Set Plane} {ε k : ℝ}

theorem root_sq (hd : 0 < m.D p) (hε : ε ^ 2 = 1) :
    m.root ε p ^ 2 = m.D p := by
  rw [root, mul_pow, hε, one_mul, Real.sq_sqrt hd.le]

theorem root_ne (hd : 0 < m.D p) (hε : ε ^ 2 = 1) : m.root ε p ≠ 0 :=
  ne_of_apply_ne (fun x : ℝ => x ^ 2) (by simpa [root_sq hd hε] using hd.ne')

theorem root_pos (hd : 0 < m.D p) : 0 < m.root 1 p := by
  simp [root, hd]

theorem RegularOn.smooth_D (h : m.RegularOn U) : ContDiffOn ℝ 2 m.D U :=
  (h.a.mul h.b).add (h.x.pow 2)

theorem RegularOn.smooth_root (h : m.RegularOn U) (ε : ℝ) :
    ContDiffOn ℝ 2 (m.root ε) U :=
  contDiffOn_const.mul (h.smooth_D.sqrt fun q hq => (h.lorentz q hq).ne')

theorem RegularOn.smooth_shift (h : m.RegularOn U) (ha : ∀ q ∈ U, m.A q ≠ 0) :
    ContDiffOn ℝ 2 m.shift U :=
  ((h.smooth_root 1).mul h.x).neg.div h.a ha

theorem RegularOn.smooth_null (h : m.RegularOn U) (ε : ℝ)
    (hn : ∀ q ∈ U, m.root ε q + m.X q ≠ 0) : ContDiffOn ℝ 2 (m.nullShift ε) U :=
  ((h.smooth_root ε).mul h.b).div ((h.smooth_root ε).add h.x) hn

theorem SmoothAt.droot (h : m.SmoothAt p) (hd : 0 < m.D p) (ε : ℝ) :
    DifferentiableAt ℝ (m.root ε) p := (differentiableAt_const ε).mul (h.dD.sqrt hd.ne')

theorem SmoothAt.root_deriv (h : m.SmoothAt p) (hd : 0 < m.D p) (hε : ε ^ 2 = 1)
    (v : Plane) : fderiv ℝ (m.root ε) p v = fderiv ℝ m.D p v / (2 * m.root ε p) := by
  have he := (along (h.droot hd ε) v).unique
    (((along h.dD v).sqrt (by simpa using hd.ne')).const_mul ε)
  simp only [zero_smul, add_zero] at he
  rw [he, eq_div_iff (mul_ne_zero two_ne_zero (root_ne hd hε))]
  have hs := (Real.sqrt_pos.mpr hd).ne'
  unfold root
  field_simp
  linear_combination fderiv ℝ m.D p v * hε

theorem Constraints.shift_closed (hc : m.Constraints k p) (h : m.SmoothAt p)
    (hd : 0 < m.D p) (ha : m.A p ≠ 0) :
    fderiv ℝ (m.root 1) p er = fderiv ℝ m.shift p et := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow _
  have hy := root_ne hd hε
  have hd' : DifferentiableAt ℝ m.shift p :=
    quotient_at ((h.droot hd 1).mul h.dx).neg h.da ha
  have hu := along (h.droot hd 1) et
  have he := (along hd' et).unique
    ((hu.fun_mul (along h.dx et)).fun_neg.div (along h.da et) (by simpa using ha))
  simp only [zero_smul, add_zero] at he
  rw [he, h.root_deriv hd hε, h.root_deriv hd hε]
  have hn := hc.closed_numerator h
  rw [← root_sq hd hε] at hn
  field_simp
  linear_combination hn

theorem Constraints.null_closed (hc : m.Constraints k p) (h : m.SmoothAt p)
    (hd : 0 < m.D p) (hε : ε ^ 2 = 1) (hu : m.root ε p + m.X p ≠ 0) :
    fderiv ℝ (m.root ε) p er = fderiv ℝ (m.nullShift ε) p et := by
  have hy := root_ne hd hε
  have hd' : DifferentiableAt ℝ (m.nullShift ε) p :=
    quotient_at ((h.droot hd ε).mul h.db) ((h.droot hd ε).add h.dx) hu
  have hv := along (h.droot hd ε) et
  have he := (along hd' et).unique
    ((hv.fun_mul (along h.db et)).div (hv.fun_add (along h.dx et)) (by simpa using hu))
  simp only [zero_smul, add_zero] at he
  rw [he, h.root_deriv hd hε, h.root_deriv hd hε]
  have hn := hc.null_numerator h (root_sq hd hε)
  rw [← root_sq hd hε] at hn
  field_simp
  linear_combination hn

theorem exists_sign (hd : 0 < m.D p) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧ m.root ε p + m.X p ≠ 0 := by
  by_cases hn : m.root 1 p + m.X p ≠ 0
  · exact ⟨1, one_pow _, hn⟩
  · refine ⟨-1, by norm_num, ?_⟩
    have hp := root_pos hd
    have he := not_ne_iff.mp hn
    unfold root at he hp ⊢
    linarith only [he, hp]

end SeedCore.V5.B4Birk.Areal
