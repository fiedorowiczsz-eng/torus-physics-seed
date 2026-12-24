import SeedCore.L2_Memory240

/-!
# SeedCore.L3_LinkTransport — Warstwa 3: Transport cechowania U(1) i koszt połączeń

Łączy strukturę adresową `Box240` z niezmienniczością cechowania `U(1)` (`L0_Seed.rot`)
oraz kanonicznym kosztem dopasowania `a * ‖y - U * x‖²`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L3_LinkTransport

open SeedCore

/-- Kwadratowy koszt rozbieżności na ogniwie z transportem `U : ℂ`. -/
def linkMismatchCost (a : ℝ) (U x y : ℂ) : ℝ :=
  a * ‖y - U * x‖ ^ 2

private lemma norm_rot (θ : ℝ) : ‖L0_Seed.rot θ‖ = 1 := by
  unfold L0_Seed.rot
  have h1 : ‖(Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    have ht := Real.cos_sq_add_sin_sq θ
    linear_combination ht
  nlinarith [norm_nonneg ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))]

/-- Lokalna niezmienniczość cechowania U(1) kosztu ogniwa pod wspólnym obrotem `L0_Seed.rot θ`. -/
theorem linkCost_gauge_invariant (a θ : ℝ) (U x y : ℂ) :
    linkMismatchCost a U (L0_Seed.rot θ * x) (L0_Seed.rot θ * y) =
      linkMismatchCost a U x y := by
  unfold linkMismatchCost
  have hfac : L0_Seed.rot θ * y - U * (L0_Seed.rot θ * x) = L0_Seed.rot θ * (y - U * x) := by
    ring
  rw [hfac, norm_mul, norm_rot, one_mul]

theorem linkCost_zero_iff_aligned {a : ℝ} (ha : 0 < a) (U x y : ℂ) :
    linkMismatchCost a U x y = 0 ↔ y = U * x := by
  unfold linkMismatchCost
  constructor
  · intro h
    have hmul : ‖y - U * x‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with ha0 | hnorm
      · linarith
      · exact hnorm
    have h0 : ‖y - U * x‖ = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro hy
    subst hy
    simp

/-- Transport pojedynczego ogniwa przez kwadraturową ewolucję `L0_Seed.Q` zachowuje klin i normę. -/
theorem pairLink_recovers_Q (ω : ℝ) (u v : L0_Seed.SeedPair) :
    L0_Seed.canonicalWedge (L0_Seed.Q ω u) (L0_Seed.Q ω v) = L0_Seed.canonicalWedge u v ∧
    L0_Seed.normSq (L0_Seed.Q ω u) = L0_Seed.normSq u :=
  ⟨L0_Seed.Q_preserves_wedge ω u v, L0_Seed.Q_preserves_normSq ω u⟩

end SeedCore.L3_LinkTransport
