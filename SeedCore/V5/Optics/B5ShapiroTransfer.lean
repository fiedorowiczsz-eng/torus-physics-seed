import SeedCore.V5.Optics.B5ShapiroAxis

/-!
Przenoszenie amplitudy i strumienia przez warstwy. Stan wejściowy komórki
zawiera amplitudę na węźle i strumień na odcinku z lewej. Prawy odcinek
ma wagę magnetyczną komórki. Na torusie po pełnym obiegu stan musi wrócić.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

section Algebra

variable {K : Type*} [CommRing K]

/-- Jeden węzeł i prawy odcinek, najpierw bilans strumienia, potem przyrost pola. -/
def cell (w ε μ : K) (u : K × K) : K × K :=
  let v := u.2 - ε * w ^ 2 * u.1
  (u.1 + μ * v, v)

def march (w : K) : List (K × K) → K × K → K × K
  | [], u => u
  | (ε, μ) :: L, u => march w L (cell w ε μ u)

theorem march_append (w : K) (L R : List (K × K)) (u : K × K) :
    march w (L ++ R) u = march w R (march w L u) := by
  induction L generalizing u with
  | nil => rfl
  | cons a L ih => cases a; simp only [List.cons_append, march, ih]

theorem march_zero (w : K) (L : List (K × K)) : march w L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨ε, μ⟩ := a
    have hz : cell w ε μ 0 = 0 := by simp [cell]
    rw [march, hz, ih]

def wedge (u v : K × K) : K := u.1 * v.2 - u.2 * v.1

theorem cell_wedge (w ε μ : K) (u v : K × K) :
    wedge (cell w ε μ u) (cell w ε μ v) = wedge u v := by
  simp only [wedge, cell]
  ring

theorem march_wedge (w : K) (L : List (K × K)) (u v : K × K) :
    wedge (march w L u) (march w L v) = wedge u v := by
  induction L generalizing u v with
  | nil => rfl
  | cons a L ih => cases a; rw [march, march, ih, cell_wedge]

end Algebra

variable {N : ℕ} [NeZero N] {e p : Row N}

/-- Dane wejściowe węzła obliczone z amplitud rzeczywistych. -/
def incoming (p f : Row N) (i : Fin N) : ℝ × ℝ :=
  (f i, (f i - f (i - 1)) / p (i - 1))

theorem force_flux_iff {i : Fin N} (he : e i ≠ 0) (p f : Row N) (w : ℝ) :
    rowForce e p f i = w ^ 2 * f i ↔
      (f (i + 1) - f i) / p i = (f i - f (i - 1)) / p (i - 1) - e i * w ^ 2 * f i := by
  rw [rowForce, inv_mul_eq_iff_eq_mul₀ he, rowCurl]
  constructor <;> intro hx <;> linear_combination -hx

theorem row_eigen_cell_iff {i : Fin N} (he : e i ≠ 0) (hp : p i ≠ 0)
    (f : Row N) (w : ℝ) :
    rowForce e p f i = w ^ 2 * f i ↔
      cell w (e i) (p i) (incoming p f i) = incoming p f (i + 1) := by
  rw [force_flux_iff he]
  simp only [cell, incoming, add_sub_cancel_right]
  constructor
  · intro hx
    rw [← hx, mul_div_cancel₀ _ hp, add_sub_cancel]
  · intro hx
    exact (congrArg Prod.snd hx).symm

open scoped Fin.CommRing

/-- Uporządkowana lista par wag, od węzła zero do węzła `j-1`. -/
def prefixWeights (e p : Row N) (j : ℕ) : List (ℝ × ℝ) :=
  (List.range j).map (fun i : ℕ => (e (i : Fin N), p (i : Fin N)))

theorem march_succ (w : ℝ) (e p : Row N) (j : ℕ) (u : ℝ × ℝ) :
    march w (prefixWeights e p (j + 1)) u =
      cell w (e (j : Fin N)) (p (j : Fin N)) (march w (prefixWeights e p j) u) := by
  rw [prefixWeights, List.range_succ, List.map_append, march_append]
  rfl

theorem march_eigen (he : ∀ i, e i ≠ 0) (hp : ∀ i, p i ≠ 0)
    {w : ℝ} {f : Row N} (hf : ∀ i, rowForce e p f i = w ^ 2 * f i) (j : ℕ) :
    march w (prefixWeights e p j) (incoming p f 0) = incoming p f (j : Fin N) := by
  induction j with
  | zero => simp [prefixWeights, march]
  | succ j ih =>
    rw [march_succ, ih, Nat.cast_succ]
    exact (row_eigen_cell_iff (he _) (hp _) _ _).mp (hf _)

theorem row_of_fixed (he : ∀ i, e i ≠ 0) (hp : ∀ i, p i ≠ 0)
    (w : ℝ) (u : ℝ × ℝ) (hu : march w (prefixWeights e p N) u = u) :
    ∃ f : Row N, incoming p f 0 = u ∧ ∀ i, rowForce e p f i = w ^ 2 * f i := by
  let v := fun i : Fin N => march w (prefixWeights e p i.val) u
  have step (i : Fin N) : cell w (e i) (p i) (v i) = v (i + 1) := by
    have hi : (i.val : Fin N) = i := by simp
    have h := march_succ w e p i.val u
    rw [hi] at h
    change cell _ _ _ (march _ _ _) = march _ _ _
    rw [← h]
    have hval : (i + 1).val = (i.val + 1) % N := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [hval]
    by_cases hlt : i.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = N := by omega
      rw [heq, Nat.mod_self, hu]
      simp [prefixWeights, march]
  let f := fun i => (v i).1
  have hin (i : Fin N) : incoming p f i = v i := by
    have h := step (i - 1)
    rw [sub_add_cancel] at h
    have hbal : f i = f (i - 1) + p (i - 1) * (v i).2 := by
      change (v i).1 = (v (i - 1)).1 + p (i - 1) * (v i).2
      rw [← h]
      rfl
    apply Prod.ext
    · rfl
    · change (f i - f (i - 1)) / p (i - 1) = _
      rw [hbal, add_sub_cancel_left, mul_div_cancel_left₀ _ (hp _)]
  refine ⟨f, (hin 0).trans (by simp [v, prefixWeights, march]), fun i => ?_⟩
  rw [row_eigen_cell_iff (he _) (hp _), hin, hin, step]

/-- Dokładne kryterium periodycznego modu warstwowego na skończonym torusie.
Dwuwymiarowy test nie zakłada istnienia profilu. -/
theorem periodic_mode_iff_fixed (he : ∀ i, e i ≠ 0) (hp : ∀ i, p i ≠ 0) (w : ℝ) :
    (∃ f : Row N, f ≠ 0 ∧ ∀ i, rowForce e p f i = w ^ 2 * f i) ↔
    ∃ u : ℝ × ℝ, u ≠ 0 ∧ march w (prefixWeights e p N) u = u := by
  constructor
  · rintro ⟨f, hn, hf⟩
    refine ⟨incoming p f 0, ?_, ?_⟩
    · intro hz
      apply hn
      funext i
      have hh := march_eigen he hp hf i.val
      rw [hz, march_zero] at hh
      simpa [incoming] using (congrArg Prod.fst hh).symm
    · simpa only [Fin.natCast_self] using march_eigen he hp hf N
  · rintro ⟨u, hn, hu⟩
    obtain ⟨f, hi, hf⟩ := row_of_fixed he hp w u hu
    refine ⟨f, ?_, hf⟩
    rintro rfl
    exact hn (hi.symm.trans (by simp [incoming]))

end SeedCore.V5.B5Shapiro
