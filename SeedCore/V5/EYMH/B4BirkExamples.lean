import SeedCore.V5.EYMH.B4BirkExact
import SeedCore.V5.EYMH.B4BirkDiagonal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Counterexamples to literal coordinate stationarity and to a timelike conclusion
outside the static region. All examples satisfy the full tensor equation. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.Areal

open Set Metric

def halfPlane : Set Plane := univ ×ˢ Ioi 0

theorem half_open : IsOpen halfPlane := isOpen_univ.prod isOpen_Ioi

theorem half_connected : IsConnected halfPlane :=
  ⟨⟨(0, 1), mem_univ _, by norm_num⟩, (convex_univ.prod (convex_Ioi (0 : ℝ))).isPreconnected⟩

theorem half_pos (p : Plane) (hp : p ∈ halfPlane) : 0 < p.2 := hp.2

/-- Flat spacetime written with physical time `τ = exp t`. -/
def warped : Areal := scaled (fun t => Real.exp (2 * t)) 0 0

theorem warped_entries (p : Plane) :
    warped.A p = Real.exp (2 * p.1) ∧ warped.X p = 0 ∧ warped.B p = 1 := by
  simp [warped, scaled, schwarzschild]

theorem warped_regular : warped.RegularOn halfPlane := by
  unfold warped
  refine scaled_regular ?_ (fun _ _ => Real.exp_pos _) half_open half_connected half_pos ?_
  · fun_prop
  · intro p _
    simp [schwarzschild]

theorem warped_vacuum : warped.Vacuum halfPlane :=
  (warped.vacuum_iff halfPlane).mpr (scaled_solves warped_regular)

theorem warped_time_change (p : Plane) :
    warped.PullbackAt (canonical 0 0) (fun q => Real.exp q.1) p := by
  have hd : HasFDerivAt (fun q : Plane => Real.exp q.1) (form (Real.exp p.1) 0) p := by
    have hf : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
    simpa [form] using hf.exp
  apply pullback_of_entries hd
  · rw [(warped_entries p).1, two_mul, Real.exp_add]
    simp [canonical, schwarzschild, sq]
  · simp [canonical, (warped_entries p).2.1]
  · simp [canonical, schwarzschild, (warped_entries p).2.2]

/-- At every point and on every neighborhood there is a later time at the
same radius with a strictly larger lapse coefficient. -/
theorem warped_changes (p : Plane) {V : Set Plane} (ho : IsOpen V) (hp : p ∈ V) :
    ∃ q ∈ V, q.2 = p.2 ∧ warped.A p < warped.A q := by
  obtain ⟨δ, hδ, hv⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  refine ⟨(p.1 + δ / 2, p.2), hv (plane_ball.mpr ⟨?_, mem_ball_self hδ⟩), rfl, ?_⟩
  · change p.1 + δ / 2 ∈ ball p.1 δ
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (div_pos hδ zero_lt_two)]
    exact half_lt_self hδ
  · rw [(warped_entries p).1, (warped_entries _).1, Real.exp_lt_exp]
    change 2 * p.1 < 2 * (p.1 + δ / 2)
    linarith

/-- The unreparametrized statement fails even for orthogonal vacuum charts
with positive `A,B`, and even when stationarity is demanded only locally. -/
theorem literal_stationarity_false :
    ¬ ∀ (m : Areal) (U : Set Plane), m.RegularOn U → m.Vacuum U →
      (∀ q ∈ U, 0 < m.A q ∧ m.X q = 0 ∧ 0 < m.B q) →
      ∀ p ∈ U, ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        ∀ q ∈ V, q.2 = p.2 → m.A q = m.A p := by
  intro hall
  have hpos (q : Plane) (_ : q ∈ halfPlane) :
      0 < warped.A q ∧ warped.X q = 0 ∧ 0 < warped.B q := by
    rw [(warped_entries q).1, (warped_entries q).2.1, (warped_entries q).2.2]
    exact ⟨Real.exp_pos _, rfl, one_pos⟩
  obtain ⟨p, hp⟩ := half_connected.nonempty
  obtain ⟨V, ho, hv, _, hc⟩ := hall warped halfPlane warped_regular warped_vacuum hpos p hp
  obtain ⟨q, hq, hr, hlt⟩ := warped_changes p ho hv
  exact hlt.ne (hc q hq hr).symm

theorem null_classification (M k : ℝ) :
    (nullCanonical M k).Classification halfPlane M k := by
  have h := null_regular M k half_open half_connected half_pos
  obtain ⟨N, hn, _⟩ := birkhoff h (null_solves h)
  obtain ⟨p, hp⟩ := half_connected.nonempty
  have hF : (nullCanonical M k).F p = rn M k p.2 := by rw [F, null_D, div_one]; rfl
  have he := (mass_iff (half_pos p hp).ne').mpr hF
  have hnM : N = M := (hn.constant p hp).symm.trans he
  subst N
  exact hn

/-- One regular chart covers a static exterior, the horizon and the trapped interior. -/
theorem schwarzschild_regions :
    (nullCanonical 1 0).Vacuum halfPlane ∧
    (nullCanonical 1 0).StaticAt halfPlane 1 0 (0, 3) ∧
    (nullCanonical 1 0).NullAt halfPlane 1 0 (0, 2) ∧
    ¬ (nullCanonical 1 0).DiagonalAt halfPlane 1 0 (0, 2) ∧
    (nullCanonical 1 0).DiagonalAt halfPlane 1 0 (0, 1) ∧
    ¬ (nullCanonical 1 0).StaticAt halfPlane 1 0 (0, 1) := by
  have h := null_regular 1 0 half_open half_connected half_pos
  have hc := null_classification 1 0
  have h₃ : ((0, 3) : Plane) ∈ halfPlane := ⟨mem_univ _, by norm_num⟩
  have h₂ : ((0, 2) : Plane) ∈ halfPlane := ⟨mem_univ _, by norm_num⟩
  have h₁ : ((0, 1) : Plane) ∈ halfPlane := ⟨mem_univ _, by norm_num⟩
  refine ⟨((nullCanonical 1 0).vacuum_iff _).mpr (null_solves h), ?_, hc.null _ h₂, ?_, ?_, ?_⟩
  · rw [hc.static _ h₃, hc.radial _ h₃]
    norm_num [schwarzschild]
  · rw [hc.diagonal _ h₂, hc.radial _ h₂]
    norm_num [schwarzschild]
  · rw [hc.diagonal _ h₁, hc.radial _ h₁]
    norm_num [schwarzschild]
  · rw [hc.static _ h₁, hc.radial _ h₁]
    norm_num [schwarzschild]

end SeedCore.V5.B4Birk.Areal
