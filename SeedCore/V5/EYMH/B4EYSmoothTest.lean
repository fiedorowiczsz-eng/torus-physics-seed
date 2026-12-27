import SeedCore.V5.EYMH.B4EYWeak

/-!
# Lemat du Bois-Reymonda przy testach C∞ o zwartym nośniku

Testowi odejmujemy odpowiednią wielokrotność ustalonej funkcji testowej,
aby całka była zerowa. Wtedy również funkcja pierwotna ma zwarty nośnik
we wnętrzu. Pozwala to odtworzyć równania bez założenia C².
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b : ℝ} {φ ψ : ℝ → ℝ}

theorem Test.c1 (h : Test a b φ) : C1 a b φ := by
  obtain ⟨hd, hc⟩ := contDiff_infty_iff_deriv.mp h.1
  exact ⟨fun r _ => hd r, hc.continuous.continuousOn⟩

theorem Test.balance (hφ : Test a b φ) (hψ : Test a b ψ) (c : ℝ) :
    Test a b (fun r => φ r - c * ψ r) := by
  refine ⟨hφ.1.sub (contDiff_const.mul hψ.1), ?_⟩
  exact (tsupport_binop_subset (fun x y : ℝ => x - c * y) (by simp) φ ψ).trans
    (union_subset hφ.2 hψ.2)

theorem Test.buffer (h : Test a b φ) (hab : a < b) :
    ∃ l u, a < l ∧ u < b ∧ Function.support φ ⊆ Icc l u := by
  obtain ⟨x, hx, hx'⟩ := exists_between hab
  let K := insert x (tsupport φ)
  have hc : IsCompact (tsupport φ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) (h.2.trans Ioo_subset_Icc_self)
  have hk : IsCompact K := hc.insert x
  have hn : K.Nonempty := ⟨x, mem_insert _ _⟩
  have hs : K ⊆ Ioo a b := insert_subset ⟨hx, hx'⟩ h.2
  obtain ⟨l, hl⟩ := hk.exists_isLeast hn
  obtain ⟨u, hu⟩ := hk.exists_isGreatest hn
  refine ⟨l, u, (hs hl.1).1, (hs hu.1).2, ?_⟩
  intro r hr
  have hr' : r ∈ K := mem_insert_of_mem _ (subset_tsupport φ hr)
  exact ⟨hl.2 hr', hu.2 hr'⟩

theorem test_integral_zero {x y : ℝ}
    (h : ∀ t ∈ uIcc x y, t ∉ Function.support φ) : (∫ t in x..y, φ t) = 0 := by
  have he : EqOn φ (fun _ => 0) (uIcc x y) :=
    fun t ht => Classical.byContradiction fun hn => h t ht hn
  exact (intervalIntegral.integral_congr he).trans intervalIntegral.integral_zero

theorem Test.primitive (h : Test a b φ) (hab : a < b) (hi : (∫ r in a..b, φ r) = 0) :
    ∃ v, Test a b v ∧ deriv v = φ := by
  let v : ℝ → ℝ := fun x => ∫ t in a..x, φ t
  have hd : ∀ r, HasDerivAt v (φ r) r := primitive_derivative h.1.continuous a
  have hev : deriv v = φ := deriv_eq hd
  have hv : ContDiff ℝ ∞ v :=
    contDiff_infty_iff_deriv.mpr ⟨fun r => (hd r).differentiableAt, hev.symm ▸ h.1⟩
  obtain ⟨l, u, hl, hu, hs⟩ := h.buffer hab
  refine ⟨v, ⟨hv, ?_⟩, hev⟩
  have hv' : Function.support v ⊆ Icc l u := by
    intro x hx
    constructor
    · by_contra! hxl
      exact hx (test_integral_zero fun t ht hne =>
        (not_lt_of_ge (hs hne).1) (lt_of_le_of_lt ht.2 (max_lt hl hxl)))
    · by_contra! hux
      have hz : (∫ t in b..x, φ t) = 0 := test_integral_zero fun t ht hne =>
        (not_lt_of_ge (hs hne).2) (lt_of_lt_of_le (lt_min hu hux) ht.1)
      have hsum := intervalIntegral.integral_add_adjacent_intervals
        (h.1.continuous.intervalIntegrable a b (μ := volume)) (h.1.continuous.intervalIntegrable b x)
      rw [hi, hz, add_zero] at hsum
      exact hx hsum.symm
  exact (closure_minimal hv' isClosed_Icc).trans fun _ hr =>
    ⟨hl.trans_le hr.1, hr.2.trans_lt hu⟩

theorem positive_test_integral (hab : a < b) :
    ∃ ψ, Test a b ψ ∧ 0 < ∫ r in a..b, ψ r := by
  obtain ⟨x, hx, hx'⟩ := exists_between hab
  obtain ⟨ψ, hψ, hi⟩ := detecting_test (g := fun _ => 1) continuousOn_const
    (show x ∈ Ioo a b from ⟨hx, hx'⟩) one_ne_zero
  exact ⟨ψ, hψ, by simpa only [one_mul] using hi⟩

theorem constant_of_smooth_derivative_tests {g : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b))
    (h : ∀ v, Test a b v → (∫ r in a..b, g r * deriv v r) = 0) :
    ∃ c, ∀ x ∈ Icc a b, g x = c := by
  obtain ⟨θ, hθ, hi⟩ := positive_test_integral hab
  let c := (∫ r in a..b, g r * θ r) / ∫ r in a..b, θ r
  have hc : ContinuousOn (fun r => g r - c) (Icc a b) := hg.sub continuousOn_const
  refine ⟨c, ?_⟩
  suffices hh : ∀ φ, Test a b φ → (∫ r in a..b, (g r - c) * φ r) = 0 from
    fun _ hx => sub_eq_zero.mp (fundamental_lemma hab hc hh _ hx)
  intro φ hφ
  let k := (∫ r in a..b, φ r) / ∫ r in a..b, θ r
  have hzero : (∫ r in a..b, φ r - k * θ r) = 0 := by
    rw [intervalIntegral.integral_sub (hφ.1.continuous.intervalIntegrable a b)
      ((hθ.1.continuous.intervalIntegrable a b).const_mul k), intervalIntegral.integral_const_mul,
      show k * (∫ r in a..b, θ r) = _ from div_mul_cancel₀ _ hi.ne', sub_self]
  obtain ⟨v, hv, hd⟩ := (hφ.balance hθ k).primitive hab hzero
  have he := h v hv
  have hmul : ∀ w, Test a b w → IntervalIntegrable (fun r => g r * w r) volume a b :=
    fun _ hw => (hg.mul hw.1.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
  rw [hd] at he
  simp only [mul_sub, mul_left_comm (g _) k] at he
  rw [intervalIntegral.integral_sub (hmul φ hφ) ((hmul θ hθ).const_mul k),
    intervalIntegral.integral_const_mul] at he
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hmul φ hφ) ((hφ.1.continuous.intervalIntegrable a b).const_mul c),
    intervalIntegral.integral_const_mul, sub_eq_zero.mp he]
  unfold k c
  ring

end SeedCore.V5.B4EY
