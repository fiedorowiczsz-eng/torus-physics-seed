import SeedCore.V5.EYMH.B4BirkStress
import SeedCore.V5.EYMH.B4BirkMass

/-!
The source-free spherical Maxwell equations in the same chart. Neither charge
is fixed in advance. The electric field and the coefficient of spherical area
are differentiable functions of time and areal radius.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open Axis Filter Topology

structure EM where
  E : Plane → ℝ
  P : Plane → ℝ

namespace EM

variable (w : EM) (m : Areal)

/-- Coordinate entries of the covariant electromagnetic two-form. -/
def field (i j : Axis) (x : Event) : ℝ :=
  skew (w.E x.1) (w.P x.1 * Real.sin x.2.1) i j

/-- Oriented volume times the doubly raised field, before simplification. -/
def density (i j : Axis) (x : Event) : ℝ :=
  (m.atEvent x).volume * (m.atEvent x).raiseTwo (fun a b => w.field a b x) i j

def charge (p : Plane) : ℝ := p.2 ^ 2 * w.E p / Real.sqrt (m.D p)

def densityEntries (i j : Axis) (x : Event) : ℝ :=
  skew (-(w.charge m x.1 * Real.sin x.2.1))
    (Real.sqrt (m.D x.1) * w.P x.1 / x.1.2 ^ 2) i j

/-- The unreduced equations `dF = 0` and `∂ᵢ(√(-g) Fⁱʲ) = 0` in spherical symmetry. -/
structure SourceFree (U : Set Plane) : Prop where
  electric : DifferentiableOn ℝ w.E U
  magnetic : DifferentiableOn ℝ w.P U
  closed : ∀ x : Event, x.1 ∈ U → Real.sin x.2.1 ≠ 0 → ∀ i j k : Axis,
    lineDeriv ℝ (w.field j k) x i.dir + lineDeriv ℝ (w.field k i) x j.dir +
      lineDeriv ℝ (w.field i j) x k.dir = 0
  divergence : ∀ x : Event, x.1 ∈ U → Real.sin x.2.1 ≠ 0 → ∀ j : Axis,
    sum4 (fun i => lineDeriv ℝ (w.density m i j) x i.dir) = 0

def Coupled (αG : ℝ) (U : Set Plane) : Prop :=
  ∀ x : Event, x.1 ∈ U → Real.sin x.2.1 ≠ 0 → ∀ i j,
    (m.atEvent x).einstein i j =
      (m.atEvent x).maxwellStress αG (fun a b => w.field a b x) i j

def CoulombOn (Q P : ℝ) (U : Set Plane) : Prop :=
  ∀ p ∈ U, w.E p = Q * Real.sqrt (m.D p) / p.2 ^ 2 ∧ w.P p = P

variable {m} {x : Event} {p : Plane} {U : Set Plane} {αG Q P : ℝ}

theorem density_eq (h : m.RegularOn U) (hp : x.1 ∈ U) (hu : Real.sin x.2.1 ≠ 0)
    (i j : Axis) : w.density m i j x = w.densityEntries m i j x := by
  let z := m.atEvent x
  have hz : z.Regular := h.point hp hu
  have ht : z.volume * (-w.E x.1 / z.D) = -(w.charge m x.1 * Real.sin x.2.1) := by
    change Real.sqrt z.D * z.rad ^ 2 * z.s * (-w.E x.1 / z.D) =
      -(z.rad ^ 2 * w.E x.1 / Real.sqrt z.D * z.s)
    have hd := hz.lorentz
    have hs := (Real.sqrt_pos.mpr hd).ne'
    field_simp
    rw [Real.sq_sqrt hd.le]
    ring
  have hv : z.volume * (w.P x.1 * z.s / (z.rad ^ 4 * z.s ^ 2)) =
      Real.sqrt (m.D x.1) * w.P x.1 / x.1.2 ^ 2 := by
    change Real.sqrt z.D * z.rad ^ 2 * z.s * _ = Real.sqrt z.D * w.P x.1 / z.rad ^ 2
    field_simp [hz.radius.ne', hz.polar]
  change z.volume * z.raiseTwo (skew (w.E x.1) (w.P x.1 * z.s)) i j = _
  rw [z.raised hz]
  unfold densityEntries
  rw [← ht, ← hv]
  cases i <;> cases j <;> simp [skew]

theorem density_line (h : m.RegularOn U) (hp : x.1 ∈ U) (hu : Real.sin x.2.1 ≠ 0)
    (i j : Axis) : lineDeriv ℝ (w.density m i j) x i.dir =
      lineDeriv ℝ (w.densityEntries m i j) x i.dir := by
  apply Filter.EventuallyEq.lineDeriv_eq
  have hp' : ∀ᶠ y : Event in 𝓝 x, y.1 ∈ U :=
    continuousAt_fst.eventually (h.isOpen.mem_nhds hp)
  have hc : ContinuousAt (fun y : Event => Real.sin y.2.1) x := by fun_prop
  filter_upwards [hp', hc.eventually_ne hu] with y hy hs
  exact w.density_eq h hy hs i j

variable {w}

theorem SourceFree.charge_diff (hw : w.SourceFree m U) (h : m.RegularOn U) (hp : p ∈ U) :
    DifferentiableAt ℝ (w.charge m) p := by
  have hd := h.lorentz p hp
  have he := hw.electric.differentiableAt (h.isOpen.mem_nhds hp)
  exact Areal.quotient_at ((differentiableAt_snd.pow 2).mul he)
    ((h.smooth hp).dD.sqrt hd.ne') (Real.sqrt_pos.mpr hd).ne'

theorem SourceFree.magnetic_deriv (hw : w.SourceFree m U) (h : m.RegularOn U) (hp : p ∈ U) :
    fderiv ℝ w.P p = 0 := by
  have hs : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have hc := hw.closed (p, Real.pi / 2, 0) hp hs
  have hd := hw.magnetic.differentiableAt (h.isOpen.mem_nhds hp)
  apply dual_zero
  · rw [← hd.lineDeriv_eq_fderiv]
    simpa [field, lineDeriv, dir, skew] using hc t u v
  · rw [← hd.lineDeriv_eq_fderiv]
    simpa [field, lineDeriv, dir, skew] using hc r u v

theorem SourceFree.electric_deriv (hw : w.SourceFree m U) (h : m.RegularOn U) (hp : p ∈ U) :
    fderiv ℝ (w.charge m) p = 0 := by
  let x : Event := (p, Real.pi / 2, 0)
  have hs : Real.sin x.2.1 ≠ 0 := by simp [x]
  have he (j : Axis) : sum4 (fun i => lineDeriv ℝ (w.densityEntries m i j) x i.dir) = 0 := by
    simp only [← w.density_line (x := x) h hp hs]
    exact hw.divergence x hp hs j
  have hd := hw.charge_diff h hp
  apply dual_zero
  · rw [← hd.lineDeriv_eq_fderiv]
    simpa [sum4, densityEntries, lineDeriv, dir, skew, x] using he r
  · rw [← hd.lineDeriv_eq_fderiv]
    simpa [sum4, densityEntries, lineDeriv, dir, skew, x] using he t

theorem SourceFree.constant_charges (hw : w.SourceFree m U) (h : m.RegularOn U) :
    ∃ Q P, w.CoulombOn m Q P U := by
  obtain ⟨Q, hQ⟩ := h.isOpen.exists_is_const_of_fderiv_eq_zero h.connected.isPreconnected
    (f := w.charge m) (𝕜 := ℝ) (fun _ hp => (hw.charge_diff h hp).differentiableWithinAt)
    (fun _ hp => hw.electric_deriv h hp)
  obtain ⟨P, hP⟩ := h.isOpen.exists_is_const_of_fderiv_eq_zero h.connected.isPreconnected
    hw.magnetic (fun _ hp => hw.magnetic_deriv h hp)
  refine ⟨Q, P, fun p hp => ⟨?_, hP p hp⟩⟩
  rw [← hQ p hp, charge, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (h.lorentz p hp)).ne']
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 (h.radius p hp).ne')).symm

theorem CoulombOn.stress (hw : w.CoulombOn m Q P U) (h : m.RegularOn U)
    (hp : x.1 ∈ U) (hu : Real.sin x.2.1 ≠ 0) (αG : ℝ) :
    (m.atEvent x).maxwellStress αG (fun a b => w.field a b x) =
      (m.atEvent x).source (chargeTerm αG Q P) := by
  have hz : (m.atEvent x).Regular := h.point hp hu
  have hE : w.E x.1 ^ 2 / (m.atEvent x).D = Q ^ 2 / (m.atEvent x).rad ^ 4 := by
    change w.E x.1 ^ 2 / m.D x.1 = Q ^ 2 / x.1.2 ^ 4
    rw [(hw x.1 hp).1, div_pow, mul_pow, Real.sq_sqrt (h.lorentz x.1 hp).le]
    field_simp [(h.lorentz x.1 hp).ne', (h.radius x.1 hp).ne']
  change (m.atEvent x).maxwellStress αG
    (skew (w.E x.1) (w.P x.1 * (m.atEvent x).s)) = _
  rw [(hw x.1 hp).2]
  exact (m.atEvent x).stress_eq_source hz αG P hE

theorem CoulombOn.coupled_iff (hw : w.CoulombOn m Q P U) (h : m.RegularOn U) :
    w.Coupled m αG U ↔ m.Solves (chargeTerm αG Q P) U := by
  constructor
  · intro hc p hp θ hθ i j
    have he := hc (p, θ, 0) hp hθ i j
    rw [hw.stress (x := (p, θ, 0)) h hp hθ αG] at he
    exact he
  · intro he x hp hu i j
    rw [hw.stress (x := x) h hp hu αG]
    exact he _ hp _ hu i j

end EM
end SeedCore.V5.B4Birk
