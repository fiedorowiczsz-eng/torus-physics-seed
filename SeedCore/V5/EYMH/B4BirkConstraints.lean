import SeedCore.V5.EYMH.B4BirkEinstein
import SeedCore.V5.EYMH.B4BirkDerivatives
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Orbit-space differential identities derived from the tensor equation.
All three polynomial identities are valid even at a zero of the radial
inverse metric. They will be used to integrate two different time forms.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open Axis

namespace Data

variable (z : Data)

theorem H_tt (h : z.Regular) :
    2 * z.D * z.H t t =
      -z.X.val * z.A.dt + z.A.val * (2 * z.X.dt + z.A.dr) := by
  simp only [H, C, dg, block, ix, F]
  field_simp [h.lorentz.ne']
  ring

theorem H_tr (h : z.Regular) :
    2 * z.D * z.H t r = -z.X.val * z.A.dr + z.A.val * z.B.dt := by
  simp only [H, C, dg, block, ix, F]
  field_simp [h.lorentz.ne']
  ring

theorem H_rr (h : z.Regular) :
    2 * z.D * z.H r r = z.X.val * (2 * z.X.dr - z.B.dt) + z.A.val * z.B.dr := by
  simp only [H, C, dg, block, ix, F]
  field_simp [h.lorentz.ne']
  ring

end Data

namespace Areal

variable (m : Areal)

/-- Equations for all entries of the Einstein tensor at every nonpolar point. -/
def Solves (k : ℝ) (U : Set Plane) : Prop :=
  ∀ p ∈ U, ∀ θ : ℝ, Real.sin θ ≠ 0 → (m.data p θ).Equation k

def Vacuum (U : Set Plane) : Prop :=
  ∀ p ∈ U, ∀ θ : ℝ, Real.sin θ ≠ 0 → ∀ i j, (m.data p θ).einstein i j = 0

theorem vacuum_iff (U : Set Plane) : m.Vacuum U ↔ m.Solves 0 U := by
  simp only [Vacuum, Solves, Data.vacuum_iff]

def S (k : ℝ) (p : Plane) : ℝ := (m.F p - 1 + k / p.2 ^ 2) / (2 * p.2)

/-- A derived system, used only after applying the four-dimensional equation. -/
structure Constraints (k : ℝ) (p : Plane) : Prop where
  tt : -m.X p * fderiv ℝ m.A p et +
       m.A p * (2 * fderiv ℝ m.X p et + fderiv ℝ m.A p er) =
       2 * m.D p * (m.S k p * -m.A p)
  tr : -m.X p * fderiv ℝ m.A p er + m.A p * fderiv ℝ m.B p et =
       2 * m.D p * (m.S k p * m.X p)
  rr : m.X p * (2 * fderiv ℝ m.X p er - fderiv ℝ m.B p et) +
       m.A p * fderiv ℝ m.B p er = 2 * m.D p * (m.S k p * m.B p)

variable {m} {U : Set Plane} {p : Plane} {k : ℝ}

theorem Solves.constraints (he : m.Solves k U) (h : m.RegularOn U) (hp : p ∈ U) :
    m.Constraints k p := by
  have hs : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have hz := h.point hp hs
  have hm := (((m.data p (Real.pi / 2)).equation_iff hz k).mp
    (he p hp _ hs)).1
  have h₁ := (m.data p (Real.pi / 2)).H_tt hz
  have h₂ := (m.data p (Real.pi / 2)).H_tr hz
  have h₃ := (m.data p (Real.pi / 2)).H_rr hz
  rw [hm.tt] at h₁
  rw [hm.tr] at h₂
  rw [hm.rr] at h₃
  exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

theorem SmoothAt.dD (h : m.SmoothAt p) : DifferentiableAt ℝ m.D p :=
  (h.da.mul h.db).add (h.dx.pow 2)

theorem quotient_at {f g : Plane → ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (hn : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

theorem SmoothAt.dF (h : m.SmoothAt p) (hd : m.D p ≠ 0) : DifferentiableAt ℝ m.F p :=
  quotient_at h.da h.dD hd

theorem along {f : Plane → ℝ} (hf : DifferentiableAt ℝ f p) (v : Plane) :
    HasDerivAt (fun s : ℝ => f (p + s • v)) (fderiv ℝ f p v) 0 :=
  hf.hasFDerivAt.hasLineDerivAt v

theorem along_radius (p v : Plane) :
    HasDerivAt (fun s : ℝ => (p + s • v).2) v.2 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v.2).const_add p.2

theorem SmoothAt.det_deriv (h : m.SmoothAt p) (v : Plane) :
    fderiv ℝ m.D p v = fderiv ℝ m.A p v * m.B p + m.A p * fderiv ℝ m.B p v +
      2 * m.X p * fderiv ℝ m.X p v := by
  have hd := ((along h.da v).mul (along h.db v)).add ((along h.dx v).pow 2)
  simpa using! (along h.dD v).unique hd

theorem SmoothAt.inv_deriv (h : m.SmoothAt p) (hd : m.D p ≠ 0) (v : Plane) :
    fderiv ℝ m.F p v =
      (fderiv ℝ m.A p v * m.D p - m.A p * fderiv ℝ m.D p v) / m.D p ^ 2 := by
  have hf := (along h.da v).div (along h.dD v) (by simpa using hd)
  simpa using! (along (h.dF hd) v).unique hf

/-- Absence of time evolution of the radial invariant follows from the `tt,tr` equations. -/
theorem Constraints.F_time (hc : m.Constraints k p) (h : m.SmoothAt p) (hd : m.D p ≠ 0) :
    fderiv ℝ m.F p et = 0 := by
  rw [h.inv_deriv hd, h.det_deriv, div_eq_iff (pow_ne_zero 2 hd)]
  have h₁ := hc.tt
  have h₂ := hc.tr
  unfold D at h₁ h₂ ⊢
  linear_combination -m.X p * h₁ - m.A p * h₂

theorem Constraints.F_radius (hc : m.Constraints k p) (h : m.SmoothAt p) (hd : m.D p ≠ 0) :
    fderiv ℝ m.F p er = -2 * m.S k p := by
  rw [h.inv_deriv hd, h.det_deriv, div_eq_iff (pow_ne_zero 2 hd)]
  have h₁ := hc.tr
  have h₂ := hc.rr
  unfold D at h₁ h₂ ⊢
  linear_combination -m.X p * h₁ - m.A p * h₂

/-- Numerator of the curl of the diagonalizing time form. -/
theorem Constraints.closed_numerator (hc : m.Constraints k p) (h : m.SmoothAt p) :
    m.A p ^ 2 * fderiv ℝ m.D p er + m.A p * m.X p * fderiv ℝ m.D p et +
      2 * m.A p * m.D p * fderiv ℝ m.X p et -
      2 * m.D p * m.X p * fderiv ℝ m.A p et = 0 := by
  rw [h.det_deriv, h.det_deriv]
  have h₁ := hc.tt
  have h₂ := hc.tr
  have h₃ := hc.rr
  unfold D at h₁ h₂ h₃ ⊢
  linear_combination (m.A p * m.B p + 2 * m.X p ^ 2) * h₁ +
    2 * m.A p * m.X p * h₂ + m.A p ^ 2 * h₃

set_option maxHeartbeats 500000 in
/-- The alternative time form is regular in a suitable null chart, also on a horizon. -/
theorem Constraints.null_numerator (hc : m.Constraints k p) (h : m.SmoothAt p)
    {y : ℝ} (hy : y ^ 2 = m.D p) :
    (y + m.X p) ^ 2 * fderiv ℝ m.D p er - m.B p * m.X p * fderiv ℝ m.D p et -
      2 * m.D p * (y + m.X p) * fderiv ℝ m.B p et +
      2 * m.D p * m.B p * fderiv ℝ m.X p et = 0 := by
  rw [h.det_deriv, h.det_deriv]
  have h₁ := hc.tt
  have h₂ := hc.tr
  have h₃ := hc.rr
  unfold D at h₁ h₂ h₃ hy ⊢
  linear_combination m.B p ^ 2 * h₁ - 2 * m.B p * (y + m.X p) * h₂ +
    (y + m.X p) ^ 2 * h₃ + (m.B p * fderiv ℝ m.A p er +
    m.X p * fderiv ℝ m.B p et + 2 * (m.A p * m.B p + m.X p ^ 2) * m.S k p * m.B p) * hy

end Areal
end SeedCore.V5.B4Birk
