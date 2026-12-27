import SeedCore.V5.EYMH.B4BirkMaxwell
import SeedCore.V5.EYMH.B4BirkTheorem

/-!
The same local coordinates put the metric and the electromagnetic field
in standard form. Reversing the orientation of the orbit plane changes the
coefficient of dT ∧ dr, leaving the coefficient of spherical area unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.EM

open Areal

/-- Evaluation of the electromagnetic two-form on arbitrary tangent vectors. -/
def pair (w : EM) (x v z : Event) : ℝ :=
  w.E x.1 * (v.1.1 * z.1.2 - v.1.2 * z.1.1) +
  w.P x.1 * Real.sin x.2.1 * (v.2.1 * z.2.2 - v.2.2 * z.2.1)

theorem pair_eq (w : EM) (x v z : Event) :
    w.pair x v z = sum4 (fun i => sum4 (fun j => w.field i j x * component v i * component z j)) := by
  simp [pair, field, skew, sum4, component]
  ring

def PullbackAt (w y : EM) (T : Plane → ℝ) (p : Plane) : Prop :=
  ∀ (a : Plane) (v z : Event), w.pair (p, a) v z =
    y.pair (liftTime T (p, a)) (fderiv ℝ (liftTime T) (p, a) v)
      (fderiv ℝ (liftTime T) (p, a) z)

/-- The electric and magnetic terms in a chart with unit orbit determinant in modulus. -/
def standard (Q P : ℝ) : EM := ⟨fun p => Q / p.2 ^ 2, fun _ => P⟩

theorem standard_stationary (Q P t₁ t₂ ρ : ℝ) (a : Plane) (v z : Event) :
    (standard Q P).pair ((t₁, ρ), a) v z = (standard Q P).pair ((t₂, ρ), a) v z := rfl

variable {m : Areal} {w y : EM} {U : Set Plane} {T : Plane → ℝ} {p : Plane}
  {a b ε M k Q P : ℝ}

theorem pullback_of_entries (ht : HasFDerivAt T (form a b) p)
    (he : w.E p = y.E (timeMap T p) * a) (hp : w.P p = y.P (timeMap T p)) :
    w.PullbackAt y T p := by
  intro u v z
  rw [liftTime_deriv ht.differentiableAt u v, liftTime_deriv ht.differentiableAt u z,
    ht.fderiv, form_apply, form_apply]
  change w.pair (p, u) v z = y.pair (timeMap T p, u) _ _
  simp only [pair, he, hp]
  ring

theorem CoulombOn.pullback (hc : w.CoulombOn m Q P U) (hp : p ∈ U) (hε : ε ^ 2 = 1)
    (ht : HasFDerivAt T (form (m.root ε p) b) p) :
    w.PullbackAt (standard (ε * Q) P) T p := by
  apply pullback_of_entries ht
  · rw [(hc p hp).1]
    change Q * Real.sqrt (m.D p) / p.2 ^ 2 =
      (ε * Q / p.2 ^ 2) * (ε * Real.sqrt (m.D p))
    calc
      _ = Q * Real.sqrt (m.D p) / p.2 ^ 2 * ε ^ 2 := by rw [hε, mul_one]
      _ = _ := by ring
  · exact (hc p hp).2

/-- One chart and one differential for both tensors. The normalized target
determinant excludes a degenerate diagonal tuple at a zero of the lapse. -/
def JointAt (w : EM) (m n : Areal) (U : Set Plane) (p : Plane) (Q P ε : ℝ) : Prop :=
  ∃ T e, IsTimeChart T e p U ∧ ∀ q ∈ e.source,
    n.D (e q) = 1 ∧ fderiv ℝ T q et = m.root ε q ∧ m.PullbackAt n T q ∧
      w.PullbackAt (standard (ε * Q) P) T q

structure RNCharts (w : EM) (m : Areal) (U : Set Plane) (M k Q P : ℝ) : Prop where
  null : ∀ p ∈ U, ∃ ε : ℝ, ε ^ 2 = 1 ∧ w.JointAt m (nullCanonical M k) U p Q P ε
  diagonal : ∀ p ∈ U, w.JointAt m (canonical M k) U p Q P 1 ↔ m.F p ≠ 0

theorem CoulombOn.rn_charts (hc : w.CoulombOn m Q P U) (h : m.RegularOn U)
    (he : m.Solves k U) (hf : ∀ q ∈ U, m.F q = rn M k q.2) : w.RNCharts m U M k Q P := by
  constructor
  · intro p hp
    obtain ⟨ε, T, e, hε, ht, hd⟩ := he.null_chart h hp
    refine ⟨ε, hε, T, e, ht, fun q hq => ?_⟩
    have hu := ht.subset hq
    have hdq := hd q hq
    exact ⟨by simp [D, nullCanonical], by rw [hdq.2.fderiv, form_et],
      pullback_null (h.lorentz q hu) hε hdq.1 (hf q hu) hdq.2, hc.pullback hu hε hdq.2⟩
  · intro p hp
    constructor
    · rintro ⟨T, e, ht, hd⟩ hz
      have hn := (hd p ht.center).1
      rw [hf p hp] at hz
      simp [ht.map_eq, D, canonical, timeMap, hz] at hn
    · intro hn
      have ha : m.A p ≠ 0 := fun h₀ => hn (by rw [F, h₀, zero_div])
      obtain ⟨T, e, ht, hd⟩ := he.diagonal_chart h hp ha
      refine ⟨T, e, ht, fun q hq => ?_⟩
      have hu := ht.subset hq
      have hdq := hd q hq
      have hr : rn M k q.2 ≠ 0 := (hf q hu) ▸ (show m.F q ≠ 0 from
        div_ne_zero hdq.1 (h.lorentz q hu).ne')
      refine ⟨?_, by rw [hdq.2.fderiv, form_et],
        pullback_diagonal (h.lorentz q hu) hdq.1 (hf q hu) hdq.2,
        hc.pullback hu (one_pow _) hdq.2⟩
      simp [ht.map_eq, D, canonical, timeMap, hr]

end SeedCore.V5.B4Birk.EM
