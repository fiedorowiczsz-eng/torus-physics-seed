import SeedCore.V5.EYMH.B4BirkNormal
import SeedCore.V5.EYMH.B4BirkDerivatives

/-!
Birkhoff's theorem on connected regular spherical charts in areal radius.
The mass is global. Coordinate changes are local. A diagonal time coordinate
is timelike precisely on the static part of the domain.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open Filter Metric Topology Axis

theorem IsTimeChart.restrict {p : Plane} {U V : Set Plane}
    {T : Plane → ℝ} {e : OpenPartialHomeomorph Plane Plane} (he : IsTimeChart T e p U)
    (ho : IsOpen V) (hp : p ∈ V) : IsTimeChart T (e.restrOpen V ho) p U := by
  refine ⟨he.map_eq, ⟨he.center, hp⟩, fun _ h => he.subset h.1, ?_, ?_⟩
  · exact he.smooth.mono fun _ h => h.1
  · exact he.smooth_inv.mono fun _ h => h.1

namespace Areal

variable (m : Areal)

/-- A time-independent null form; there is no division by the radial invariant. -/
def NullAt (U : Set Plane) (M k : ℝ) (p : Plane) : Prop :=
  ∃ T e, IsTimeChart T e p U ∧ ∀ q ∈ e.source,
    m.PullbackAt (nullCanonical M k) T q

/-- Exact Schwarzschild or RN form in a radius-preserving chart. -/
def DiagonalAt (U : Set Plane) (M k : ℝ) (p : Plane) : Prop :=
  ∃ T e, IsTimeChart T e p U ∧ ∀ q ∈ e.source,
    0 < fderiv ℝ T q et ∧ rn M k q.2 ≠ 0 ∧ m.PullbackAt (canonical M k) T q

/-- The diagonal, time-independent form with timelike coordinate vector. -/
def StaticAt (U : Set Plane) (M k : ℝ) (p : Plane) : Prop :=
  ∃ T e, IsTimeChart T e p U ∧ ∀ q ∈ e.source,
    0 < fderiv ℝ T q et ∧ 0 < rn M k q.2 ∧ m.PullbackAt (canonical M k) T q ∧
    ∀ a : Plane, (canonical M k).pair (e q, a) t.dir t.dir < 0

/-- A single mass controls both coordinate descriptions on the connected chart. -/
structure Classification (U : Set Plane) (M k : ℝ) : Prop where
  constant : ∀ p ∈ U, m.mass k p = M
  radial : ∀ p ∈ U, m.F p = rn M k p.2
  null : ∀ p ∈ U, m.NullAt U M k p
  diagonal : ∀ p ∈ U, m.DiagonalAt U M k p ↔ m.F p ≠ 0
  static : ∀ p ∈ U, m.StaticAt U M k p ↔ 0 < m.F p

variable {m} {M k : ℝ} {p : Plane} {U : Set Plane}

theorem Solves.null_at (he : m.Solves k U) (h : m.RegularOn U)
    (hf : ∀ q ∈ U, m.F q = rn M k q.2) (hp : p ∈ U) : m.NullAt U M k p := by
  obtain ⟨ε, T, e, hε, ht, hd⟩ := he.null_chart h hp
  refine ⟨T, e, ht, fun q hq => ?_⟩
  have hs := ht.subset hq
  exact pullback_null (h.lorentz q hs) hε (hd q hq).1 (hf q hs) (hd q hq).2

theorem Solves.diagonal_at_iff (he : m.Solves k U) (h : m.RegularOn U)
    (hf : ∀ q ∈ U, m.F q = rn M k q.2) (hp : p ∈ U) :
    m.DiagonalAt U M k p ↔ m.F p ≠ 0 := by
  constructor
  · rintro ⟨T, e, ht, hd⟩
    rw [hf p hp]
    exact (hd p ht.center).2.1
  · intro hn
    have ha : m.A p ≠ 0 := fun heq => hn (by rw [F, heq, zero_div])
    obtain ⟨T, e, ht, hd⟩ := he.diagonal_chart h hp ha
    refine ⟨T, e, ht, fun q hq => ?_⟩
    have hs := ht.subset hq
    have hl := h.lorentz q hs
    have hq' := hd q hq
    refine ⟨?_, ?_, pullback_diagonal hl hq'.1 (hf q hs) hq'.2⟩
    · rw [hq'.2.fderiv, form_et]
      exact root_pos hl
    · rw [← hf q hs]
      exact div_ne_zero hq'.1 hl.ne'

theorem Solves.static_at_iff (he : m.Solves k U) (h : m.RegularOn U)
    (hf : ∀ q ∈ U, m.F q = rn M k q.2) (hp : p ∈ U) :
    m.StaticAt U M k p ↔ 0 < m.F p := by
  constructor
  · rintro ⟨T, e, ht, hd⟩
    rw [hf p hp]
    exact (hd p ht.center).2.1
  · intro hn
    obtain ⟨T, e, ht, hd⟩ := (he.diagonal_at_iff h hf hp).mpr hn.ne'
    have hcont := ((h.smooth hp).dF (h.lorentz p hp).ne').continuousAt
    have hev : {q | 0 < m.F q} ∈ 𝓝 p := hcont.eventually (lt_mem_nhds hn)
    obtain ⟨δ, hδ, hv⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨T, e.restrOpen (ball p δ) isOpen_ball,
      ht.restrict isOpen_ball (mem_ball_self hδ), fun q hq => ?_⟩
    have hq' : q ∈ e.source ∩ ball p δ := hq
    have hpos : 0 < rn M k q.2 := (hf q (ht.subset hq'.1)) ▸ (show 0 < m.F q from hv hq'.2)
    refine ⟨(hd q hq'.1).1, hpos, (hd q hq'.1).2.2, fun a => ?_⟩
    rw [canonical_time, OpenPartialHomeomorph.coe_restrOpen, ht.map_eq]
    exact neg_neg_of_pos hpos

/-- The discriminant criterion covers both the inner and outer static regions. -/
theorem Classification.regions (hc : m.Classification U M k) (h : m.RegularOn U) (hp : p ∈ U) :
    (m.StaticAt U M k p ↔ M ^ 2 - k < (p.2 - M) ^ 2) ∧
    (¬ m.DiagonalAt U M k p ↔ (p.2 - M) ^ 2 = M ^ 2 - k) := by
  have hr := h.radius p hp
  have hsq := sq_pos_of_pos hr
  have hi : p.2 ^ 2 * m.F p = (p.2 - M) ^ 2 - (M ^ 2 - k) := by
    rw [hc.radial p hp, rn]
    field_simp
    ring
  rw [hc.static p hp, hc.diagonal p hp, not_ne_iff]
  constructor
  · rw [← mul_pos_iff_of_pos_left hsq, hi, sub_pos]
  · rw [← mul_eq_zero_iff_left hsq.ne', hi, sub_eq_zero]

/-- At nonpositive F no timelike vector can be tangent to a tube of fixed radius. -/
theorem no_timelike_at_fixed_radius (hd : 0 < m.D p) (hf : m.F p ≤ 0)
    (a : Plane) (v : Event) (hv : v.1.2 = 0) : 0 ≤ m.pair (p, a) v v := by
  have ha : m.A p ≤ 0 := le_of_not_gt fun hpos => hf.not_gt (div_pos hpos hd)
  have he : m.pair (p, a) v v =
      (-m.A p) * v.1.1 ^ 2 + p.2 ^ 2 * (v.2.1 ^ 2 + Real.sin a.1 ^ 2 * v.2.2 ^ 2) := by
    simp only [pair, hv]
    ring
  rw [he]
  have hna := neg_nonneg.mpr ha
  positivity

/-- An open areal chart cannot represent a constant-radius branch. -/
theorem RegularOn.radius_not_constant (h : m.RegularOn U) (c : ℝ) :
    ¬ ∀ p ∈ U, p.2 = c := by
  intro hc
  obtain ⟨q, hq⟩ := h.connected.nonempty
  have hev : (Prod.snd : Plane → ℝ) =ᶠ[𝓝 q] fun _ => c := by
    filter_upwards [h.isOpen.mem_nhds hq] with y hy
    exact hc y hy
  have hd := congrArg (fun l : Plane →L[ℝ] ℝ => l er) (hev.fderiv_eq (𝕜 := ℝ))
  simp [er, fderiv_snd] at hd

/-- Birkhoff classification for the entire connected chart. -/
theorem birkhoff (h : m.RegularOn U) (he : m.Solves k U) : ∃! M, m.Classification U M k := by
  obtain ⟨M, hm, _⟩ := he.unique_mass h
  have hf (p : Plane) (hp : p ∈ U) := (hm p hp).2
  refine ⟨M, ⟨fun p hp => (hm p hp).1, hf, fun _ hp => he.null_at h hf hp,
    fun _ hp => he.diagonal_at_iff h hf hp, fun _ hp => he.static_at_iff h hf hp⟩, ?_⟩
  intro N hn
  obtain ⟨p, hp⟩ := h.connected.nonempty
  exact (hn.constant p hp).symm.trans (hm p hp).1

theorem birkhoff_vacuum (h : m.RegularOn U) (he : m.Vacuum U) :
    ∃! M, m.Classification U M 0 ∧ ∀ p ∈ U, m.F p = 1 - 2 * M / p.2 := by
  obtain ⟨M, hm, hu⟩ := birkhoff h ((m.vacuum_iff U).mp he)
  refine ⟨M, ⟨hm, fun p hp => ?_⟩, fun _ hn => hu _ hn.1⟩
  simpa [schwarzschild] using hm.radial p hp

theorem birkhoff_electrovacuum (αG Qe Qm : ℝ) (h : m.RegularOn U)
    (he : m.Solves (chargeTerm αG Qe Qm) U) :
    ∃! M, m.Classification U M (chargeTerm αG Qe Qm) ∧ ∀ p ∈ U,
      m.F p = 1 - 2 * M / p.2 + αG * (Qe ^ 2 + Qm ^ 2) / p.2 ^ 2 := by
  obtain ⟨M, hm, hu⟩ := birkhoff h he
  exact ⟨M, ⟨hm, hm.radial⟩, fun _ hn => hu _ hn.1⟩

end Areal
end SeedCore.V5.B4Birk
