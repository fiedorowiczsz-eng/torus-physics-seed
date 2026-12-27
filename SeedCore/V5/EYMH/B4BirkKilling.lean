import SeedCore.V5.EYMH.B4BirkTheorem
import SeedCore.V5.EYMH.B4BirkGeometric

/-!
Direct Killing equation on the original chart. This also supplies a globally
defined Killing vector on the given domain when a primitive of the time form
has only been constructed locally.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.Areal

open Axis

variable (m : Areal)

/-- Kodama vector in areal coordinates: K = (-det h)^(-1/2) ∂t. -/
def weight (p : Plane) : ℝ := 1 / m.root 1 p

def kodama (p : Plane) : Event := ((m.weight p, 0), 0)

/-- Coordinate Lie derivative for a vector whose only nonzero component is `Kᵗ`. -/
def lie (x : Event) (i j : Axis) : ℝ :=
  m.weight x.1 * m.gradientEntry t i j x +
  fderiv ℝ m.weight x.1 i.dir.1 * m.metric t j x +
  fderiv ℝ m.weight x.1 j.dir.1 * m.metric i t x

/-- The three terms of the Lie derivative, summed over all four coordinates,
for a vector field with coefficients depending on the orbit plane. -/
def lieAlong (Y : Plane → Event) (x : Event) (i j : Axis) : ℝ :=
  sum4 fun a => component (Y x.1) a * m.gradientEntry a i j x +
    fderiv ℝ (fun p => component (Y p) a) x.1 i.dir.1 * m.metric a j x +
    fderiv ℝ (fun p => component (Y p) a) x.1 j.dir.1 * m.metric i a x

theorem lieAlong_kodama (x : Event) (i j : Axis) :
    m.lieAlong m.kodama x i j = m.lie x i j := by
  simp [lieAlong, sum4, component, kodama, lie]

variable {m} {x : Event} {p : Plane} {U : Set Plane} {k : ℝ}

theorem RegularOn.kodama_smooth (h : m.RegularOn U) : ContDiffOn ℝ 2 m.kodama U := by
  have hw : ContDiffOn ℝ 2 m.weight U :=
    contDiffOn_const.div (h.smooth_root 1) fun _ hp => (root_pos (h.lorentz _ hp)).ne'
  exact (hw.prodMk contDiffOn_const).prodMk contDiffOn_const

theorem kodama_norm (hd : 0 < m.D p) (a : Plane) :
    m.pair (p, a) (m.kodama p) (m.kodama p) = -m.F p := by
  have hy : m.root 1 p ^ 2 = m.D p := root_sq hd (one_pow _)
  have hn := (root_pos hd).ne'
  simp [pair, kodama, weight, F]
  rw [← hy]
  field_simp

theorem kodama_dual {T : Plane → ℝ} (hd : 0 < m.D p) (ha : m.A p ≠ 0)
    (ht : HasFDerivAt T (form (m.root 1 p) (m.shift p)) p) (a : Plane) (w : Event) :
    m.pair (p, a) (m.kodama p) w = -m.F p * fderiv ℝ T p w.1 := by
  have hy : m.root 1 p ^ 2 = m.D p := root_sq hd (one_pow _)
  have hn := (root_pos hd).ne'
  rw [ht.fderiv, form_apply]
  simp [pair, kodama, weight, F, shift]
  rw [← hy]
  field_simp
  ring

theorem SmoothAt.weight_deriv (h : m.SmoothAt p) (hd : 0 < m.D p) (w : Plane) :
    fderiv ℝ m.weight p w = -fderiv ℝ m.D p w / (2 * m.root 1 p ^ 3) := by
  have hn := (root_pos hd).ne'
  have hw : DifferentiableAt ℝ m.weight p :=
    quotient_at (differentiableAt_const (1 : ℝ)) (h.droot hd 1) hn
  have hu := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div (along (h.droot hd 1) w)
    (by simpa using hn)
  have he := (along hw w).unique hu
  simp only [zero_smul, add_zero, zero_mul, one_mul, zero_sub] at he
  rw [he, h.root_deriv hd (show (1 : ℝ) ^ 2 = 1 from one_pow _)]
  field_simp

theorem lie_eq (h : m.SmoothAt x.1) :
    m.lie x = block
      (-m.weight x.1 * fderiv ℝ m.A x.1 et - 2 * m.A x.1 * fderiv ℝ m.weight x.1 et)
      (m.weight x.1 * fderiv ℝ m.X x.1 et + m.X x.1 * fderiv ℝ m.weight x.1 et -
        m.A x.1 * fderiv ℝ m.weight x.1 er)
      (m.weight x.1 * fderiv ℝ m.B x.1 et + 2 * m.X x.1 * fderiv ℝ m.weight x.1 er) 0 0 := by
  funext i j
  rw [lie, gradientEntry, (metric_deriv (x := x) h t i j).lineDeriv]
  cases i <;> cases j <;> simp [atEvent, data, Data.dg, jetAt, dir, metric, block] <;> ring

theorem Constraints.lie_zero (hc : m.Constraints k x.1) (h : m.SmoothAt x.1)
    (hd : 0 < m.D x.1) : ∀ i j, m.lie x i j = 0 := by
  have h₁ := hc.tt
  have h₂ := hc.tr
  have h₃ := hc.rr
  have htx : -m.D x.1 * fderiv ℝ m.A x.1 et + m.A x.1 * fderiv ℝ m.D x.1 et = 0 := by
    rw [h.det_deriv]
    unfold D at h₁ h₂ ⊢
    linear_combination m.X x.1 * h₁ + m.A x.1 * h₂
  have htr : 2 * m.D x.1 * fderiv ℝ m.X x.1 et - m.X x.1 * fderiv ℝ m.D x.1 et +
      m.A x.1 * fderiv ℝ m.D x.1 er = 0 := by
    rw [h.det_deriv, h.det_deriv]
    unfold D at h₁ h₃ ⊢
    linear_combination m.B x.1 * h₁ + m.A x.1 * h₃
  have hrr : m.D x.1 * fderiv ℝ m.B x.1 et - m.X x.1 * fderiv ℝ m.D x.1 er = 0 := by
    rw [h.det_deriv]
    unfold D at h₂ h₃ ⊢
    linear_combination m.B x.1 * h₂ - m.X x.1 * h₃
  have hy : m.root 1 x.1 ^ 2 = m.D x.1 := root_sq hd (one_pow _)
  have hn := (root_pos hd).ne'
  rw [← hy] at htx htr hrr
  rw [lie_eq (x := x) h, h.weight_deriv hd, h.weight_deriv hd]
  intro i j
  cases i <;> cases j <;> simp only [block, weight]
  all_goals field_simp
  all_goals linarith only [htx, htr, hrr]

/-- Global Killing field and its causal character, directly in the original coordinates. -/
theorem Solves.killing (he : m.Solves k U) (h : m.RegularOn U) :
    ContDiffOn ℝ 2 m.kodama U ∧ ∀ x : Event, x.1 ∈ U →
      (∀ i j, m.lie x i j = 0) ∧ m.pair x (m.kodama x.1) (m.kodama x.1) = -m.F x.1 := by
  refine ⟨h.kodama_smooth, fun x hx => ?_⟩
  have hd := h.lorentz _ hx
  exact ⟨Constraints.lie_zero (x := x) (he.constraints h hx) (h.smooth hx) hd, kodama_norm hd x.2⟩

/-- Formulation directly in terms of the metric and derivatives of Christoffel symbols. -/
theorem birkhoff_tensor (h : m.RegularOn U)
    (he : ∀ x : Event, x.1 ∈ U → Real.sin x.2.1 ≠ 0 → ∀ i j,
      m.einsteinTensor x i j = (m.atEvent x).source k i j) :
    (∃! M, m.Classification U M k) ∧ ContDiffOn ℝ 2 m.kodama U ∧
    ∀ x : Event, x.1 ∈ U → (∀ i j, m.lie x i j = 0) ∧
      m.pair x (m.kodama x.1) (m.kodama x.1) = -m.F x.1 := by
  have hs := (solves_iff_tensor h k).mpr he
  exact ⟨birkhoff h hs, hs.killing h⟩

end SeedCore.V5.B4Birk.Areal
