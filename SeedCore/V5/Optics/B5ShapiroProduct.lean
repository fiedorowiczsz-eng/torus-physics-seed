import SeedCore.V5.Optics.B5ShapiroDiagonal
import SeedCore.V5.Optics.B5ShapiroGrowth

/-!
Jednostajne oszacowanie dla dowolnego ciągu warstw izotropowych,
bez regularności przestrzennej. Przy N |w| ≤ B otrzymujemy błąd
pochodnej fazy rzędu 1/N przed przeliczeniem na czas fizyczny.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Set ComplexConjugate

def isotropic (ns : List ℝ) : List (ℝ × ℝ) := ns.map (fun n => (n, n))

theorem isotropic_length (ns : List ℝ) : (isotropic ns).length = ns.length := by
  simp [isotropic]

theorem isotropic_vacuum (N : ℕ) :
    isotropic (List.replicate N 1) = List.replicate N (1, 1) := by
  simp [isotropic]

theorem isotropic_lowDelay (ns : List ℝ) : lowDelay (isotropic ns) = ns.sum - ns.length := by
  simp [isotropic, lowDelay, lowLength, Function.comp_def]

/-- Tutaj M jest stałą dla pojedynczej komórki, a K jest ograniczeniem
indeksów optycznych wszystkich komórek. -/
structure UniformCell (K M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound : ∀ n ∈ Icc 0 K, ∀ w : ℝ, |w| ≤ 1 →
    ‖(cellJet (n, w)).b‖ ≤ M * w ^ 2 ∧ (cellJet (n, w)).defect n ≤ M * |w| ∧
    ‖(cellJet (n, w)).ra n‖ ≤ M * w ^ 2

theorem uniform_cell (K : ℝ) : ∃ M, UniformCell K M := by
  obtain ⟨A, hA, ha⟩ := cell_uniform K
  obtain ⟨B, hB, hb⟩ := diagonal_uniform K
  refine ⟨A + B, ⟨by positivity, ?_⟩⟩
  intro n hn w hw
  obtain ⟨h₁, h₂⟩ := ha n hn w hw
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)),
    (hb n hn w hw).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

def mixedConstant (K M B : ℝ) : ℝ := M * (1 + 2 * K * B)
def diagConstant (K M B : ℝ) : ℝ := (2 + 8 * mixedConstant K M B * B) * M

variable {K M B w : ℝ} {ns : List ℝ}

private theorem sum_bound (hn : ∀ n ∈ ns, n ∈ Icc 0 K) : |ns.sum| ≤ K * ns.length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have h := hn n (List.mem_cons_self ..)
    have hu := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons, List.length_cons]
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h.1]
    linarith [h.2]

private theorem mixed_bound {s n : ℝ} {Y : Jet} (hM : 0 ≤ M)
    (hs : |s| * |w| ≤ K * B) (hb : ‖Y.b‖ ≤ M * w ^ 2) (hd : Y.defect n ≤ M * |w|) :
    Y.defect n + 2 * |s| * ‖Y.b‖ ≤ mixedConstant K M B * |w| := by
  calc
    _ ≤ M * |w| + 2 * |s| * (M * w ^ 2) :=
      add_le_add hd (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = M * |w| + 2 * (|s| * |w|) * (M * |w|) := by
      rw [← sq_abs w, sq]
      ring
    _ ≤ M * |w| + 2 * (K * B) * (M * |w|) := by
      gcongr
    _ = _ := by unfold mixedConstant; ring

private theorem diag_bound {i : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hi : i * |w| ≤ B) :
    2 * (M * w ^ 2) + 8 * i * (mixedConstant K M B * |w|) * (M * w ^ 2) ≤
      diagConstant K M B * w ^ 2 := by
  have hc : 0 ≤ mixedConstant K M B := by unfold mixedConstant; positivity
  have hu := mul_le_mul_of_nonneg_right hi (show 0 ≤ mixedConstant K M B * M * w ^ 2 by positivity)
  unfold diagConstant
  linarith

theorem small_open (hw : w ≠ 0) (hb : |w| ≤ 1) : OpenBand w := by
  refine ⟨hw, ?_⟩
  rw [one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem column_prefix (hK : 0 ≤ K) (hM : UniformCell K M) (hB : 0 ≤ B)
    (hw : w ≠ 0) (hb : |w| ≤ 1)
    (hn : ∀ n ∈ ns, n ∈ Icc 0 K) (hp : (ns.length : ℝ) * |w| ≤ B)
    (hs : 4 * (ns.length : ℝ) * (M * w ^ 2) ≤ 1) :
    ∃ X : Jet, X.Represents w (isotropic ns) ∧ X.Prefix ns.sum ns.length
      (M * w ^ 2) (mixedConstant K M B * |w|) (diagConstant K M B * w ^ 2) := by
  have ho := small_open hw hb
  have hm := hM.nonneg
  have hc : 0 ≤ mixedConstant K M B := by unfold mixedConstant; positivity
  have hd : 0 ≤ diagConstant K M B := by unfold diagConstant; positivity
  induction ns using List.reverseRecOn with
  | nil =>
    refine ⟨_, Jet.represents_nil ho, ?_⟩
    simpa using Jet.prefix_nil (M * w ^ 2) (mixedConstant K M B * |w|) (diagConstant K M B * w ^ 2)
  | append_singleton ns n ih =>
    have hn' : ∀ x ∈ ns, x ∈ Icc 0 K := fun x hx => hn x (List.mem_append_left _ hx)
    have hn₀ := hn n (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
      Nat.cast_add, Nat.cast_one] at hp hs ⊢
    have hp' : (ns.length : ℝ) * |w| ≤ B := by linarith [abs_nonneg w]
    have hs' : 4 * (ns.length : ℝ) * (M * w ^ 2) ≤ 1 := by linarith [mul_nonneg hm (sq_nonneg w)]
    obtain ⟨X, hx, hu⟩ := ih hn' hp' hs'
    have hY := cellJet_represents hw hb n
    obtain ⟨h₁, h₂, h₃⟩ := hM.bound n hn₀ w hb
    have hsum : |ns.sum| * |w| ≤ K * B :=
      (mul_le_mul_of_nonneg_right (sum_bound hn') (abs_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp' hK)
    have hh := mixed_bound hm hsum h₁ h₂
    have hy := (hY.bounds ho).2
    have hy' : (cellJet (n, w)).size ≤ 1 + 2 * (M * w ^ 2) := by linarith
    have he := hu.append (hx.bounds ho).1 (by positivity) (by positivity) (by positivity) hs'
      (diag_bound hK hm hB hp') hy' h₁ h₃ hh
    rw [List.sum_append, List.sum_singleton]
    refine ⟨_, ?_, he⟩
    unfold isotropic
    rw [List.map_append]
    exact hx.append hY ho

private theorem rescale_bound {N A C : ℝ} (hN : 0 < N) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hp : N * |w| ≤ B) :
    A * N * (C * w ^ 2) ≤ A * C * B ^ 2 / N := by
  rw [le_div_iff₀ hN]
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2)
    (mul_nonneg hA hC)
  rw [mul_pow, sq_abs] at hu
  linarith

/-- Oszacowanie dla pełnego stosu. Znikanie odbić jest wnioskiem. -/
theorem column_bound (hK : 0 ≤ K) (hM : UniformCell K M) (hB : 0 ≤ B)
    (hw : w ≠ 0) (hb : |w| ≤ 1) {N : ℕ} (hN : 0 < N)
    (hn : ∀ n ∈ ns, n ∈ Icc 0 K) (he : ns.length = N) (hp : (N : ℝ) * |w| ≤ B)
    (hs : 4 * (N : ℝ) * (M * w ^ 2) ≤ 1) :
    ∃ X : Jet, X.Represents w (isotropic ns) ∧
      |(X.da / X.a).im - ns.sum| ≤ 2 * diagConstant K M B * B ^ 2 / N ∧
      ‖reflection w (isotropic ns)‖ ≤ 4 * M * B ^ 2 / N := by
  subst N
  have hm := hM.nonneg
  have hd : 0 ≤ diagConstant K M B := by unfold diagConstant mixedConstant; positivity
  have ho := small_open hw hb
  obtain ⟨X, hx, hu⟩ := column_prefix hK hM hB hw hb hn hp hs
  have hn' := (hx.bounds ho).1
  refine ⟨X, hx, (hx.diag_phase ho ns.sum).trans (hu.diag.trans
    (rescale_bound (by positivity) (by norm_num) hd hp)), ?_⟩
  rw [reflection, hx.value, norm_div, norm_neg, Complex.norm_conj]
  have h₁ : ‖X.b‖ ≤ 4 * (ns.length : ℝ) * (M * w ^ 2) := by
    have h₂ := hu.small
    unfold Jet.size at h₂
    linarith
  exact (div_le_self (norm_nonneg _) hn').trans
    (h₁.trans (rescale_bound (by positivity) (by norm_num) hm hp))

end SeedCore.V5.B5Shapiro
