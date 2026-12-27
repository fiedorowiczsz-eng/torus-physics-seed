import SeedCore.V5.EYMH.B4BirkMass
import SeedCore.V5.EYMH.B4BirkCoordinates

/-! Exact four-dimensional metric pullbacks in diagonal and null areal coordinates. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open Axis

def component (v : Event) : Axis → ℝ
  | t => v.1.1
  | r => v.1.2
  | u => v.2.1
  | Axis.v => v.2.2

def liftTime (T : Plane → ℝ) : Event → Event := Prod.map (timeMap T) id

theorem liftTime_deriv {T : Plane → ℝ} {p : Plane} (ht : DifferentiableAt ℝ T p)
    (a : Plane) (v : Event) :
    fderiv ℝ (liftTime T) (p, a) v = ((fderiv ℝ T p v.1, v.1.2), v.2) := by
  have hd := HasFDerivAt.prodMap (p, a) (ht.hasFDerivAt.prodMk hasFDerivAt_snd)
    (hasFDerivAt_id (𝕜 := ℝ) a)
  change fderiv ℝ (Prod.map (fun q : Plane => (T q, q.2)) id) (p, a) v = _
  rw [hd.fderiv]
  rfl

namespace Areal

def canonical (M k : ℝ) : Areal :=
  ⟨fun p => rn M k p.2, fun _ => 0, fun p => 1 / rn M k p.2⟩

def nullCanonical (M k : ℝ) : Areal :=
  ⟨fun p => rn M k p.2, fun _ => 1, fun _ => 0⟩

/-- Bilinear form on arbitrary four-vectors, including the angular block. -/
def pair (m : Areal) (x v w : Event) : ℝ :=
  -m.A x.1 * v.1.1 * w.1.1 + m.X x.1 * (v.1.1 * w.1.2 + v.1.2 * w.1.1) +
  m.B x.1 * v.1.2 * w.1.2 + x.1.2 ^ 2 *
    (v.2.1 * w.2.1 + Real.sin x.2.1 ^ 2 * v.2.2 * w.2.2)

theorem pair_eq (m : Areal) (x v w : Event) :
    m.pair x v w = sum4 (fun i => sum4 (fun j => m.metric i j x * component v i * component w j)) := by
  simp [pair, sum4, metric, block, component]
  ring

/-- Pullback in the literal sense: the differential acts on both tangent vectors. -/
def PullbackAt (m n : Areal) (T : Plane → ℝ) (p : Plane) : Prop :=
  ∀ (a : Plane) (v w : Event), m.pair (p, a) v w =
    n.pair (liftTime T (p, a)) (fderiv ℝ (liftTime T) (p, a) v)
      (fderiv ℝ (liftTime T) (p, a) w)

variable {m n : Areal} {T : Plane → ℝ} {p : Plane} {M k a b ε : ℝ}

theorem pullback_of_entries (ht : HasFDerivAt T (form a b) p)
    (ha : m.A p = n.A (timeMap T p) * a ^ 2)
    (hx : m.X p = a * (n.X (timeMap T p) - n.A (timeMap T p) * b))
    (hb : m.B p = n.B (timeMap T p) + 2 * n.X (timeMap T p) * b - n.A (timeMap T p) * b ^ 2) :
    m.PullbackAt n T p := by
  intro u v w
  rw [liftTime_deriv ht.differentiableAt u v, liftTime_deriv ht.differentiableAt u w,
    ht.fderiv, form_apply, form_apply]
  change m.pair (p, u) v w = n.pair (timeMap T p, u) _ _
  simp only [pair, ha, hx, hb, show (timeMap T p).2 = p.2 from rfl]
  ring

theorem pullback_diagonal (hd : 0 < m.D p) (ha : m.A p ≠ 0) (hf : m.F p = rn M k p.2)
    (ht : HasFDerivAt T (form (m.root 1 p) (m.shift p)) p) :
    m.PullbackAt (canonical M k) T p := by
  have hy : m.root 1 p ^ 2 = m.D p := root_sq hd (one_pow _)
  have hn := (root_pos hd).ne'
  have hf' : rn M k p.2 = m.A p / m.root 1 p ^ 2 := by rw [← hf, hy]; rfl
  unfold D at hy
  apply pullback_of_entries ht
  · change m.A p = rn M k p.2 * _
    rw [hf', div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  · change m.X p = _ * (0 - rn M k p.2 * _)
    rw [hf', shift]
    field_simp
    ring
  · change m.B p = 1 / rn M k p.2 + 2 * 0 * _ - rn M k p.2 * _
    rw [hf', shift]
    field_simp
    linear_combination -hy

theorem pullback_null (hd : 0 < m.D p) (hε : ε ^ 2 = 1) (hu : m.root ε p + m.X p ≠ 0)
    (hf : m.F p = rn M k p.2)
    (ht : HasFDerivAt T (form (m.root ε p) (m.nullShift ε p)) p) :
    m.PullbackAt (nullCanonical M k) T p := by
  have hy := root_sq hd hε
  have hn := root_ne hd hε
  have hf' : rn M k p.2 = m.A p / m.root ε p ^ 2 := by rw [← hf, hy]; rfl
  unfold D at hy
  apply pullback_of_entries ht
  · change m.A p = rn M k p.2 * _
    rw [hf', div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  · change m.X p = _ * (1 - rn M k p.2 * _)
    rw [hf', nullShift]
    field_simp
    linear_combination -hy
  · change m.B p = 0 + 2 * 1 * _ - rn M k p.2 * _
    rw [hf', nullShift]
    field_simp
    linear_combination -m.B p * hy

/-- The diagonal chart is timelike in its first coordinate exactly when `rn > 0`. -/
theorem canonical_time (M k : ℝ) (x : Event) :
    (canonical M k).pair x t.dir t.dir = -rn M k x.1.2 := by
  simp [pair, canonical, dir, et]

theorem canonical_radial (M k : ℝ) (x : Event) :
    (canonical M k).pair x r.dir r.dir = 1 / rn M k x.1.2 := by
  simp [pair, canonical, dir, er]

theorem null_time (M k : ℝ) (x : Event) :
    (nullCanonical M k).pair x t.dir t.dir = -rn M k x.1.2 := by
  simp [pair, nullCanonical, dir, et]

theorem canonical_stationary (M k t₁ t₂ ρ : ℝ) (a : Plane) (v w : Event) :
    (canonical M k).pair ((t₁, ρ), a) v w = (canonical M k).pair ((t₂, ρ), a) v w := rfl

theorem null_stationary (M k t₁ t₂ ρ : ℝ) (a : Plane) (v w : Event) :
    (nullCanonical M k).pair ((t₁, ρ), a) v w = (nullCanonical M k).pair ((t₂, ρ), a) v w := rfl

end Areal
end SeedCore.V5.B4Birk
