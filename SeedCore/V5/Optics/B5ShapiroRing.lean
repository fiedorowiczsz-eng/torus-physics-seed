import SeedCore.V5.Optics.B5ShapiroTransfer
import SeedCore.V5.Optics.B5ShapiroModes

/-!
Test częstotliwości własnej okresowego stosu warstw wyłącznie z wag.
Jest równoważny pełnej ewolucji stojącego modu w 3D.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants

def transferTrace (w : ℝ) (L : List (ℝ × ℝ)) : ℝ :=
  (march w L (1, 0)).1 + (march w L (0, 1)).2

private theorem march_linear (w : ℝ) (L : List (ℝ × ℝ)) (a b : ℝ) (u v : ℝ × ℝ) :
    march w L (a • u + b • v) = a • march w L u + b • march w L v := by
  induction L generalizing u v with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨ε, μ⟩ := z
    have h : cell w ε μ (a • u + b • v) = a • cell w ε μ u + b • cell w ε μ v := by
      apply Prod.ext <;> simp only [cell, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> ring
    rw [march, march, march, h, ih]

theorem march_basis (w : ℝ) (L : List (ℝ × ℝ)) (u : ℝ × ℝ) :
    march w L u =
      ((march w L (1, 0)).1 * u.1 + (march w L (0, 1)).1 * u.2,
       (march w L (1, 0)).2 * u.1 + (march w L (0, 1)).2 * u.2) := by
  have he : u.1 • ((1, 0) : ℝ × ℝ) + u.2 • ((0, 1) : ℝ × ℝ) = u := by
    apply Prod.ext <;> simp
  have hm := march_linear w L u.1 u.2 (1, 0) (0, 1)
  rw [he] at hm
  rw [hm]
  apply Prod.ext <;> simp [mul_comm]

private theorem matrix_fixed_iff (a b c d : ℝ) (hd : a * d - c * b = 1) :
    (∃ u : ℝ × ℝ, u ≠ 0 ∧ (a * u.1 + b * u.2, c * u.1 + d * u.2) = u) ↔
      a + d = 2 := by
  constructor
  · rintro ⟨⟨x, y⟩, hu, he⟩
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    by_cases hz : x = 0
    · have hny : y ≠ 0 := by intro h; exact hu (by rw [hz, h]; rfl)
      apply mul_right_cancel₀ hny
      linear_combination c * hx - (a - 1) * hy + y * hd
    · apply mul_right_cancel₀ hz
      linear_combination -(d - 1) * hx + b * hy + x * hd
  · intro ht
    by_cases hz : (b, 1 - a) = (0 : ℝ × ℝ)
    · have hb : b = 0 := congrArg Prod.fst hz
      have ha : 1 - a = 0 := congrArg Prod.snd hz
      have hd' : d = 1 := by linarith
      exact ⟨(0, 1), by simp, by simp [hb, hd']⟩
    · refine ⟨(b, 1 - a), hz, ?_⟩
      apply Prod.ext
      · change a * b + b * (1 - a) = b
        ring
      · change c * b + d * (1 - a) = 1 - a
        linear_combination ht - hd

theorem fixed_iff_trace (w : ℝ) (L : List (ℝ × ℝ)) :
    (∃ u : ℝ × ℝ, u ≠ 0 ∧ march w L u = u) ↔ transferTrace w L = 2 := by
  have hd := march_wedge w L (1, 0) (0, 1)
  simp only [wedge, mul_one, mul_zero, sub_zero] at hd
  have hh (u : ℝ × ℝ) : march w L u = u ↔
      ((march w L (1, 0)).1 * u.1 + (march w L (0, 1)).1 * u.2,
       (march w L (1, 0)).2 * u.1 + (march w L (0, 1)).2 * u.2) = u :=
    iff_of_eq (congrArg (· = u) (march_basis w L u))
  simp_rw [hh]
  exact matrix_fixed_iff _ _ _ _ hd

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d b : Fin 3}
    {e p : Row (n d)} {ne : LinkArray n} {np : PlaqWeight n}

/-- Jeden odczyt pola elektrycznego ze stanu spoczynkowego wystarcza do
odzyskania równania własnego. W drugą stronę wynika cała iteracja. -/
theorem standing_iff_eigen (h : d ≠ b) (hs : Stratified d b e p ne np)
    {dt w : ℝ} (hd : dt ≠ 0) (ht : |dt * w / 2| < 1) (f : Row (n d)) :
    (∀ j : ℕ, (opticalYeeStep dt ne np)^[j] (liftField d b f, 0) =
      oscillation dt w (j * angle dt w) (liftField d b f)) ↔
    ∀ i, rowForce e p f i = w ^ 2 * f i := by
  constructor
  · intro hi
    have hc := (clockCos_pos ht).ne'
    have hsin : w / clockCos dt w * sin (angle dt w) = dt * w ^ 2 := by
      have ha := sin_two_mul (angle dt w / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), angle_dispersion ht.le,
        ← clockCos] at ha
      rw [ha]
      field_simp
    have hstep := congrArg Prod.snd (hi 1)
    simp only [Function.iterate_one, opticalYeeStep, Pi.zero_apply, mul_zero, sub_zero,
      zero_add, oscillation, Nat.cast_one, one_mul, hsin] at hstep
    have he : liftField (n := n) d b (rowForce e p f) =
        liftField d b (fun i => w ^ 2 * f i) := by
      rw [← liftField_force h hs]
      funext a x
      have hh := congrFun (congrFun hstep a) x
      have hl : liftField (n := n) d b (fun i => w ^ 2 * f i) a x =
          w ^ 2 * liftField d b f a x := by
        by_cases ha : a = b <;> simp [liftField, ha]
      rw [hl]
      apply mul_left_cancel₀ hd
      rw [← mul_assoc dt (w ^ 2)]
      exact hh
    exact fun i => congrFun (liftField_injective d b he) i
  · intro hf j
    exact opticalYeeStep_eigenmode_iter dt w (angle dt w) ne np _ (lift_eigen h hs f hf)
      (angle_dispersion ht.le) (clockCos_pos ht).ne' j

/-- Równoważność między skalarnym testem śladu i istnieniem niezerowego
rozwiązania 3D dla dowolnej liczby kroków. Wagi mogą zmieniać się dowolnie. -/
theorem yee_ring_iff_trace (h : d ≠ b) (hs : Stratified d b e p ne np)
    (he : ∀ i, e i ≠ 0) (hp : ∀ i, p i ≠ 0) {dt w : ℝ}
    (hd : dt ≠ 0) (ht : |dt * w / 2| < 1) :
    (∃ f : Row (n d), f ≠ 0 ∧
      ∀ j : ℕ, (opticalYeeStep dt ne np)^[j] (liftField d b f, 0) =
        oscillation dt w (j * angle dt w) (liftField d b f)) ↔
    transferTrace w (prefixWeights e p (n d)) = 2 := by
  simp_rw [standing_iff_eigen h hs hd ht]
  exact (periodic_mode_iff_fixed he hp w).trans (fixed_iff_trace w _)

end SeedCore.V5.B5Shapiro
