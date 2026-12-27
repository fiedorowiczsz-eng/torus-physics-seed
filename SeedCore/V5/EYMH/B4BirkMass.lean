import SeedCore.V5.EYMH.B4BirkConstraints
import Mathlib.Analysis.Calculus.MeanValue

/-! Conservation and uniqueness of the total mass on the whole connected domain. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

/-- Exact lapse squared, with the charge term already multiplied by the coupling. -/
def rn (M k r : ℝ) : ℝ := 1 - 2 * M / r + k / r ^ 2

def schwarzschild (M r : ℝ) : ℝ := 1 - 2 * M / r

@[simp] theorem rn_zero (M r : ℝ) : rn M 0 r = schwarzschild M r := by
  simp [rn, schwarzschild]

def chargeTerm (αG Qe Qm : ℝ) : ℝ := αG * (Qe ^ 2 + Qm ^ 2)

namespace Areal

variable (m : Areal)

/-- Misner–Sharp mass. In electrovacuum it omits the energy outside the sphere. -/
def enclosed (p : Plane) : ℝ := p.2 * (1 - m.F p) / 2

/-- Corrected mass; the second term is essential for a nonzero Maxwell field. -/
def mass (k : ℝ) (p : Plane) : ℝ := (p.2 * (1 - m.F p) + k / p.2) / 2

theorem mass_split (k : ℝ) (p : Plane) : m.mass k p = m.enclosed p + k / (2 * p.2) := by
  unfold mass enclosed
  rw [div_mul_eq_div_div_swap]
  ring

variable {m} {k : ℝ} {p : Plane} {U : Set Plane}

theorem mass_iff {M : ℝ} (hr : p.2 ≠ 0) : m.mass k p = M ↔ m.F p = rn M k p.2 := by
  have e : m.F p - rn M k p.2 = -2 / p.2 * (m.mass k p - M) := by
    unfold rn mass
    field_simp
    ring
  rw [← sub_eq_zero (a := m.F p), e, mul_eq_zero,
    or_iff_right (div_ne_zero (neg_ne_zero.mpr two_ne_zero) hr), sub_eq_zero]

theorem SmoothAt.dmass (h : m.SmoothAt p) (hr : p.2 ≠ 0) (hd : m.D p ≠ 0) (k : ℝ) :
    DifferentiableAt ℝ (m.mass k) p :=
  quotient_at ((differentiableAt_snd.mul ((differentiableAt_const (1 : ℝ)).sub (h.dF hd))).add
    (quotient_at (differentiableAt_const k) differentiableAt_snd hr))
    (differentiableAt_const (2 : ℝ)) two_ne_zero

/-- Both derivatives vanish, before choosing a preferred time coordinate. -/
theorem Constraints.mass_deriv (hc : m.Constraints k p) (h : m.SmoothAt p)
    (hr : p.2 ≠ 0) (hd : m.D p ≠ 0) : fderiv ℝ (m.mass k) p = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hf : fderiv ℝ m.F p v = v.2 * (-2 * m.S k p) := by
    rw [dual_apply, hc.F_time h hd, hc.F_radius h hd, mul_zero, zero_add]
  have hs := along_radius p v
  have h₁ := hs.mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (along (h.dF hd) v))
  have h₂ := (hasDerivAt_const (0 : ℝ) k).div hs (by simpa using hr)
  have he := (along (h.dmass hr hd k) v).unique ((h₁.add h₂).div_const 2)
  rw [he, hf]
  simp only [zero_smul, add_zero, zero_apply, S]
  field_simp
  ring

theorem Solves.mass_constant (he : m.Solves k U) (h : m.RegularOn U) :
    ∃ M, ∀ p ∈ U, m.mass k p = M := by
  apply h.isOpen.exists_is_const_of_fderiv_eq_zero h.connected.isPreconnected (𝕜 := ℝ)
  · intro p hp
    exact ((h.smooth hp).dmass (h.radius p hp).ne' (h.lorentz p hp).ne' k).differentiableWithinAt
  · intro p hp
    exact (he.constraints h hp).mass_deriv (h.smooth hp) (h.radius p hp).ne' (h.lorentz p hp).ne'

/-- Global on the base, including any regular non-diagonal horizon points. -/
theorem Solves.unique_mass (he : m.Solves k U) (h : m.RegularOn U) :
    ∃! M, ∀ p ∈ U, m.mass k p = M ∧ m.F p = rn M k p.2 := by
  obtain ⟨M, hM⟩ := he.mass_constant h
  refine ⟨M, fun p hp => ⟨hM p hp, (mass_iff (h.radius p hp).ne').mp (hM p hp)⟩, ?_⟩
  intro N hN
  obtain ⟨p, hp⟩ := h.connected.nonempty
  exact (hN p hp).1.symm.trans (hM p hp)

/-- The uncorrected mass has precisely the Coulomb tail. -/
theorem Solves.enclosed_exact (he : m.Solves k U) (h : m.RegularOn U) :
    ∃ M, ∀ p ∈ U, m.enclosed p = M - k / (2 * p.2) := by
  obtain ⟨M, hM⟩ := he.mass_constant h
  refine ⟨M, fun p hp => ?_⟩
  rw [eq_sub_iff_add_eq, ← m.mass_split, hM p hp]

end Areal
end SeedCore.V5.B4Birk
