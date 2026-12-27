import SeedCore.V5.EYMH.B4MetricMedium

/-!
A comparison with arbitrary electric and magnetic tensors, allowing them to
be different.  The metric forces the two tensors to agree.  In particular,
a scalar fit to all fields is impossible in a generic areal chart.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric

def Realizes (g : Mat) (q σ : ℝ) (ε μ : Medium) : Prop :=
  ∀ E H : Vec, density g (encode q σ E (μ.act H)) = encodeDual q σ (ε.act E) H

theorem Medium.probe {m n : Medium}
    (h : m.act ⟨1, 1, 0⟩ = n.act ⟨1, 1, 0⟩) : m = n := by
  refine Medium.ext ?_ ?_
  · simpa only [Medium.act, mul_one] using congrArg Vec.r h
  · simpa only [Medium.act, mul_one] using congrArg Vec.th h

theorem realizes_iff {A B R q σ : ℝ} (ha : 0 < A) (hb : 0 < B) (hr : 0 < R)
    (hq : 0 < q) (hs : 0 < σ) (ε μ : Medium) :
    Realizes (metric A B R σ) q σ ε μ ↔ ε = optics A B R q ∧ μ = optics A B R q := by
  constructor
  · intro h
    obtain ⟨he, hm⟩ := (constitutive_iff ha hb hr hq hs _ _ _ _).mp
      (h ⟨1, 1, 0⟩ ⟨1, 1, 0⟩)
    exact ⟨Medium.probe he, Medium.probe hm⟩
  · rintro ⟨rfl, rfl⟩ E H
    exact (constitutive_iff ha hb hr hq hs _ _ _ _).mpr ⟨rfl, rfl⟩

theorem scalar_realization_iff {A B R q σ : ℝ} (ha : 0 < A) (hb : 0 < B) (hr : 0 < R)
    (hq : 0 < q) (hs : 0 < σ) :
    (∃ e m, Realizes (metric A B R σ) q σ (scalar e) (scalar m)) ↔ R ^ 2 = B * q ^ 2 := by
  rw [← optics_scalar_iff ha hb hq]
  constructor
  · rintro ⟨e, m, h⟩
    exact ⟨e, ((realizes_iff ha hb hr hq hs _ _).mp h).1.symm⟩
  · rintro ⟨n, h⟩
    exact ⟨n, n, (realizes_iff ha hb hr hq hs _ _).mpr ⟨h.symm, h.symm⟩⟩

theorem no_areal_scalar {A B r σ : ℝ} (ha : 0 < A) (hb : 0 < B) (hr : 0 < r)
    (hs : 0 < σ) (hne : B ≠ 1) :
    ¬ ∃ e m, Realizes (metric A B r σ) r σ (scalar e) (scalar m) := by
  rw [scalar_realization_iff ha hb hr hr hs, ← optics_scalar_iff ha hb hr,
    areal_scalar_iff ha hb hr]
  exact hne

end SeedCore.V5.B4Metric
