import SeedCore.V5.YangMills.B1YMPicard
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace SeedCore.V5.B1YM

open Set Metric

/-! Zależność od danych początkowych na dowolnym ustalonym skończonym
przedziale. Stałą Lipschitza pola wybieramy na kuli zawierającej pas
szerokości jeden wokół trajektorii odniesienia. -/

theorem stay_below_one {g : ℝ → ℝ} {T : ℝ} (hg : Continuous g) (h0 : g 0 < 1)
    (hstep : ∀ U, 0 ≤ U → U ≤ T → (∀ t ∈ Icc (-U) U, g t ≤ 1) →
      ∀ t ∈ Icc (-U) U, g t < 1) : ∀ t ∈ Icc (-T) T, g t < 1 := by
  intro t ht
  by_contra hn
  let S := Icc (-T) T ∩ {s | 1 ≤ g s}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hg)
  obtain ⟨s,hs,hm⟩ := hc.exists_isMinOn ⟨t,ht,not_lt.mp hn⟩ continuous_abs.continuousOn
  have hsT : |s| ≤ T := abs_le.mpr hs.1
  have hb (u : ℝ) (hu : u ∈ Icc (-|s|) |s|) : g u ≤ 1 := by
    by_contra! h
    let f := fun r : ℝ => g (r*u)
    have hf : Continuous f := hg.comp (continuous_id.mul continuous_const)
    have hi : (1 : ℝ) ∈ Icc (f 0) (f 1) := by simpa [f] using And.intro h0.le h.le
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hi
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 (by
      intro h1
      subst r
      simp only [f,one_mul] at he
      exact h.ne he.symm)
    have hu0 : 0 < |u| := abs_pos.mpr fun he => by rw [he] at h; exact h0.not_ge h.le
    have hlt : |r*u| < |s| := by
      rw [abs_mul,abs_of_nonneg hr.1]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_left hu0 hr1) (abs_le.mpr hu)
    have hk : r*u ∈ S := ⟨abs_le.mp (hlt.le.trans hsT),le_of_eq he.symm⟩
    exact hlt.not_ge (hm hk)
  exact (hstep |s| (abs_nonneg _) hsT hb s (abs_le.mp le_rfl)).not_ge hs.2

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem compare_solution {F : X → X} (hF : ContDiff ℝ 1 F)
    {z : ℝ → X} (hz : ∀ t, HasDerivAt z (F (z t)) t) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ℝ → X, (∀ t, HasDerivAt y (F (y t)) t) →
      ‖y 0 - z 0‖ * C < 1 → ∀ t ∈ Icc (-T) T, ‖y t - z t‖ ≤ ‖y 0 - z 0‖ * C := by
  have hcz : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hcz.continuousOn
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : X) (1+R)) (isCompact_closedBall _ _)
  let C := Real.exp ((K : ℝ)*T)
  have hc : 1 ≤ C := Real.one_le_exp_iff.mpr (mul_nonneg K.coe_nonneg hT)
  refine ⟨C,hc,?_⟩
  intro y hy h0
  have hcy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have hstep (U : ℝ) (hU : U ≤ T) (hb : ∀ t ∈ Icc (-U) U, ‖y t - z t‖ ≤ 1) :
      ∀ t ∈ Icc (-U) U, ‖y t - z t‖ ≤ ‖y 0 - z 0‖ * C := by
    have hL (s : ℝ) (hs : s ∈ Icc (-U) U) :
        ‖F (y s) - F (z s)‖ ≤ (K : ℝ) * ‖y s - z s‖ + 0 := by
      have hh := hR s (Icc_subset_Icc (neg_le_neg hU) hU hs)
      have hY : y s ∈ closedBall (0 : X) (1+R) := by
        apply mem_closedBall_zero_iff.mpr
        exact (by rw [sub_add_cancel] : ‖y s‖ = ‖y s - z s + z s‖).trans_le
          ((norm_add_le _ _).trans (add_le_add (hb s hs) hh))
      have hZ : z s ∈ closedBall (0 : X) (1+R) :=
        mem_closedBall_zero_iff.mpr (hh.trans (le_add_of_nonneg_left zero_le_one))
      rw [add_zero,← dist_eq_norm,← dist_eq_norm]
      exact hK.dist_le_mul _ hY _ hZ
    intro t ht
    have he := symmetric_growth (f := fun s => y s - z s) (d := fun s => F (y s) - F (z s))
      (fun s _ => (hy s).sub (hz s)) hL t ht
    rw [gronwallBound_ε0] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((abs_le.mpr ht).trans hU) K.coe_nonneg)) (norm_nonneg _))
  have hi : ‖y 0 - z 0‖ < 1 :=
    lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) hc) h0
  have hstay := stay_below_one (g := fun t => ‖y t - z t‖) (T := T)
    (hcy.sub hcz).norm hi (fun U _ hU hb t ht => lt_of_le_of_lt (hstep U hU hb t ht) h0)
  exact hstep T le_rfl (fun t ht => (hstay t ht).le)

end SeedCore.V5.B1YM
