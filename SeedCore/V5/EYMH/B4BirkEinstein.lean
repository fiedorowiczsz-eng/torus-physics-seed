import SeedCore.V5.EYMH.B4BirkCurvature

/-!
The four-dimensional Einstein equation, with the traceless spherical Maxwell
stress. The simplification to radial Christoffel symbols is a theorem in both
directions. The converse includes the angular equation.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.Data

open Axis

variable (z : Data)

/-- Covariant stress including the coupling, `k = αG (Qe² + Qm²)`. -/
def source (k : ℝ) : Axis → Axis → ℝ :=
  block (-(k / z.rad ^ 4) * z.g t t) (-(k / z.rad ^ 4) * z.g t r)
    (-(k / z.rad ^ 4) * z.g r r) (k / z.rad ^ 2) (z.s ^ 2 * (k / z.rad ^ 2))

def Equation (k : ℝ) : Prop := ∀ i j, z.einstein i j = z.source k i j

theorem vacuum_iff : z.Equation 0 ↔ ∀ i j, z.einstein i j = 0 := by
  have hz (i j : Axis) : z.source 0 i j = 0 := by
    cases i <;> cases j <;> simp [source, block]
  simp only [Equation, hz]

def baseG (i j : Axis) : ℝ :=
  2 / z.rad * (z.H i j - z.L * z.g i j) + (z.F - 1) / z.rad ^ 2 * z.g i j

def angleG : ℝ := z.rad ^ 2 * (z.K / z.D - z.L / z.rad)

theorem einstein_tt (h : z.Regular) : z.einstein t t = z.baseG t t := by
  unfold einstein baseG
  rw [z.ric_tt h, z.scalar_eq h]
  simp only [g, block, F]
  ring

theorem einstein_tr (h : z.Regular) : z.einstein t r = z.baseG t r := by
  unfold einstein baseG
  rw [z.ric_tr h, z.scalar_eq h]
  simp only [g, block, ix]
  ring

theorem einstein_rr (h : z.Regular) : z.einstein r r = z.baseG r r := by
  unfold einstein baseG
  rw [z.ric_rr h, z.scalar_eq h]
  simp only [g, block, it]
  ring

theorem einstein_uu (h : z.Regular) : z.einstein u u = z.angleG := by
  unfold einstein angleG
  rw [z.ric_uu h, z.scalar_eq h]
  simp only [g, block]
  field_simp [h.radius.ne', h.lorentz.ne']
  ring

theorem einstein_vv (h : z.Regular) : z.einstein v v = z.s ^ 2 * z.angleG := by
  unfold einstein angleG
  rw [z.ric_vv h, z.scalar_eq h]
  simp only [g, block]
  field_simp [h.radius.ne', h.lorentz.ne']
  ring

theorem einstein_swap (i j : Axis) : z.einstein i j = z.einstein j i := by
  unfold einstein
  rw [z.ric_swap i j, z.g_swap i j]

/-- Every entry of the covariant tensor, including the mixed entries. -/
theorem einstein_eq (h : z.Regular) :
    z.einstein = block (z.baseG t t) (z.baseG t r) (z.baseG r r)
      z.angleG (z.s ^ 2 * z.angleG) := by
  funext i j
  cases i <;> cases j
  · exact z.einstein_tt h
  · exact z.einstein_tr h
  · simp [einstein, ric_tu, g, block]
  · simp [einstein, ric_tv, g, block]
  · rw [z.einstein_swap]
    exact z.einstein_tr h
  · exact z.einstein_rr h
  · simp [einstein, z.ric_ru h, g, block]
  · simp [einstein, ric_rv, g, block]
  · rw [z.einstein_swap]
    simp [einstein, ric_tu, g, block]
  · rw [z.einstein_swap]
    simp [einstein, z.ric_ru h, g, block]
  · exact z.einstein_uu h
  · simp [einstein, ric_uv, g, block]
  · rw [z.einstein_swap]
    simp [einstein, ric_tv, g, block]
  · rw [z.einstein_swap]
    simp [einstein, ric_rv, g, block]
  · rw [z.einstein_swap]
    simp [einstein, ric_uv, g, block]
  · exact z.einstein_vv h

def S (k : ℝ) : ℝ := (z.F - 1 + k / z.rad ^ 2) / (2 * z.rad)

structure Multiple (m : ℝ) : Prop where
  tt : z.H t t = m * z.g t t
  tr : z.H t r = m * z.g t r
  rr : z.H r r = m * z.g r r

theorem trace_multiple (h : z.Regular) {m : ℝ} (hm : z.Multiple m) : z.L = 2 * m := by
  unfold L
  rw [hm.tt, hm.tr, hm.rr]
  simp only [it, ix, F, g, block]
  field_simp [h.lorentz.ne']
  unfold D
  ring

theorem base_iff (h : z.Regular) (k : ℝ) (i j : Axis) :
    z.baseG i j = -(k / z.rad ^ 4) * z.g i j ↔
      z.H i j = (z.L - z.S k) * z.g i j := by
  have e : z.baseG i j - -(k / z.rad ^ 4) * z.g i j =
      (2 / z.rad) * (z.H i j - (z.L - z.S k) * z.g i j) := by
    unfold baseG S
    field_simp [h.radius.ne']
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right (div_ne_zero two_ne_zero h.radius.ne'),
    sub_eq_zero]

theorem angle_iff (h : z.Regular) (k : ℝ) :
    z.angleG = k / z.rad ^ 2 ↔ z.K / z.D = z.L / z.rad + k / z.rad ^ 4 := by
  have e : z.angleG - k / z.rad ^ 2 =
      z.rad ^ 2 * (z.K / z.D - (z.L / z.rad + k / z.rad ^ 4)) := by
    unfold angleG
    field_simp [h.radius.ne', h.lorentz.ne']
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right (pow_ne_zero 2 h.radius.ne'), sub_eq_zero]

/-- The angular equation retains the second derivatives of the metric. -/
theorem equation_iff (h : z.Regular) (k : ℝ) :
    z.Equation k ↔ z.Multiple (z.S k) ∧ z.K / z.D = z.L / z.rad + k / z.rad ^ 4 := by
  constructor
  · intro he
    have hm : z.Multiple (z.L - z.S k) := by
      constructor
      · apply (z.base_iff h k t t).mp
        rw [← z.einstein_tt h]
        exact he t t
      · apply (z.base_iff h k t r).mp
        rw [← z.einstein_tr h]
        exact he t r
      · apply (z.base_iff h k r r).mp
        rw [← z.einstein_rr h]
        exact he r r
    have hs : z.L - z.S k = z.S k := by linarith only [z.trace_multiple h hm]
    rw [hs] at hm
    refine ⟨hm, (z.angle_iff h k).mp ?_⟩
    rw [← z.einstein_uu h]
    exact he u u
  · rintro ⟨hm, ha⟩
    have hs : z.L - z.S k = z.S k := by linarith only [z.trace_multiple h hm]
    have h₁ := (z.base_iff h k t t).mpr (hs.symm ▸ hm.tt)
    have h₂ := (z.base_iff h k t r).mpr (hs.symm ▸ hm.tr)
    have h₃ := (z.base_iff h k r r).mpr (hs.symm ▸ hm.rr)
    intro i j
    rw [z.einstein_eq h, h₁, h₂, h₃, (z.angle_iff h k).mpr ha]
    rfl

end SeedCore.V5.B4Birk.Data
