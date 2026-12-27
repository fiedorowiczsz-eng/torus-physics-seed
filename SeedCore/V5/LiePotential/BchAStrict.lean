import SeedCore.V5.LiePotential.BchAGradient
import SeedCore.V5.LiePotential.BchAClassification
import SeedCore.V5.LiePotential.BchAHamiltonian

/-!
# Pełny test dla każdej ustalonej zmiany ram

Wystarczy sprawdzić, czy energii da się nie zwiększyć. Na kracie z dwiema
czynnymi osiami wystarczają nawet same gradienty. Klasyfikacja pozostaje
w mocy dla energii całkowitej, choć po zmianie ram wolno dobrać dowolne
nowe pędy, także zależne od wszystkich pól.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b : Fin 3} {g : Gauge n}

def GradientTest (q : ℝ) (g : Gauge n) : Prop :=
  ∀ f : Sites n → Color, ∃ B, Lifts q g (gradient f) B ∧ energy B = 0

theorem gradient_rigid (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hg : GradientTest q g) : ∀ x, g.val x = g.val 0 := by
  have hc := flat_central hq (g := g) (fun f _ => hg f) hab ha hb
  apply constant_of_edges
  intro i x
  by_cases hi : n i = 1
  · rw [collapsed hi]
  have hi' : 1 < n i := by have := NeZero.ne (n i); omega
  rcases hc i x with h₁ | h₁
  · have he := jump_cancel g i x
    rw [h₁,Matrix.one_mul] at he
    exact he.symm
  have ht : ∃ j, i ≠ j ∧ 1 < n j := by
    by_cases h : i = a
    · subst i
      exact ⟨b,hab,hb⟩
    exact ⟨a,h,ha⟩
  obtain ⟨j,hj,hj'⟩ := ht
  have htest : ∃ B, Lifts q g (signTest q i j x) B ∧ energy B = 0 := hg _
  obtain ⟨B,hB,he⟩ := htest
  exact ((central_flip_gap hq hc hj hi' hj' h₁ hB).ne' he).elim

theorem gradient_gap (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hn : ¬ ∀ x, g.val x = g.val 0) :
    ∃ f : Sites n → Color, energy (gradient f) = 0 ∧ (∃ B, Lifts q g (gradient f) B) ∧
      ∀ B, Lifts q g (gradient f) B → 0 < energy B := by
  have h : ¬ GradientTest q g := fun hg => hn (gradient_rigid hq hab ha hb hg)
  unfold GradientTest at h
  push Not at h
  obtain ⟨f,hf⟩ := h
  exact ⟨f,gradient_zero f,lift_exists hq _ _,fun B hB =>
    lt_of_le_of_ne (energy_nonneg B) (Ne.symm (hf B hB))⟩

theorem keepsZero_iff (q : ℝ) (g : Gauge n) : KeepsZero q g ↔ Preserves q g := by
  refine ⟨fun hg => ?_,Preserves.keepsZero⟩
  by_cases hq : q = 0
  · subst q
    exact global_lift 0 g (neutral_constant hg)
  by_cases ht : Thin n
  · obtain ⟨i,hi⟩ := SeedCore.V5.B1Restrict.other_axis 0
    have he : n 0 = 1 ∨ n i = 1 := by
      by_contra! hne
      exact hi (ht 0 i (by have := NeZero.ne (n 0); omega)
        (by have := NeZero.ne (n i); omega))
    exact thin_suffices hq ht (he.elim (loop_central hq hg) (loop_central hq hg))
  unfold Thin at ht
  push Not at ht
  obtain ⟨i,j,hi,hj,hij⟩ := ht
  exact global_lift q g (gradient_rigid hq hij hi hj (fun f => hg _ (gradient_zero f)))

theorem nonincrease_iff (q : ℝ) (g : Gauge n) :
    (∀ A, ∃ B, Lifts q g A B ∧ energy B ≤ energy A) ↔ Preserves q g := by
  constructor
  · intro h
    apply (keepsZero_iff q g).mp
    intro A hA
    obtain ⟨B,hB,he⟩ := h A
    exact ⟨B,hB,le_antisymm (he.trans_eq hA) (energy_nonneg B)⟩
  · intro h A
    obtain ⟨B,hB,he⟩ := h A
    exact ⟨B,hB,he.le⟩

/-- Próbę przeprowadzamy dla jednego dowolnie ustalonego zestawu sprzężeń
i pól materii. Wszystkie pędy przed zmianą ram są zerowe. -/
theorem total_nonincrease_iff (q : ℝ) (g : Gauge n) (c : Couplings) (Φ : Scalar n)
    (Ψ : DoubletField n) :
    (∀ A, ∃ B r, Lifts q g A B ∧
      total q c B (moveHiggs g Φ) (moveSpin g Ψ) r ≤ total q c A Φ Ψ 0) ↔ Preserves q g := by
  constructor
  · intro h
    apply (nonincrease_iff q g).mp
    intro A
    obtain ⟨B,r,hB,he⟩ := h A
    refine ⟨B,hB,?_⟩
    rw [← sub_nonpos,total_change hB,kinetic,kinetic,map_zero,zero_div,sub_zero] at he
    have hn := div_nonneg (metric_nonneg r) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  · intro h A
    obtain ⟨B,hB,he⟩ := h A
    refine ⟨B,0,hB,?_⟩
    rw [← sub_nonpos,total_change hB,he,sub_self,sub_self,add_zero]

theorem total_preserves_iff (q : ℝ) (g : Gauge n) (c : Couplings) (Φ : Scalar n)
    (Ψ : DoubletField n) :
    (∀ A p, ∃ B r, Lifts q g A B ∧
      total q c B (moveHiggs g Φ) (moveSpin g Ψ) r = total q c A Φ Ψ p) ↔ Preserves q g := by
  constructor
  · intro h
    apply (total_nonincrease_iff q g c Φ Ψ).mp
    intro A
    obtain ⟨B,r,hB,he⟩ := h A 0
    exact ⟨B,r,hB,he.le⟩
  · intro h A p
    obtain ⟨B,hB,he⟩ := h A
    exact ⟨B,gaugeMom g p,hB,sub_eq_zero.mp
      ((canonical_momentum_change hB c Φ Ψ p).trans (sub_eq_zero.mpr he))⟩

theorem strict_full_gradient (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hn : ¬ ∀ x, g.val x = g.val 0) :
    ∃ f : Sites n → Color, energy (gradient f) = 0 ∧ (∃ B, Lifts q g (gradient f) B) ∧
      ∀ B, Lifts q g (gradient f) B → 0 < energy B ∧
        ∀ (c : Couplings) (Φ : Scalar n) (Ψ : DoubletField n) (r : Mom n),
          total q c (gradient f) Φ Ψ 0 < total q c B (moveHiggs g Φ) (moveSpin g Ψ) r := by
  obtain ⟨f,hf,hex,hgap⟩ := gradient_gap hq hab ha hb hn
  refine ⟨f,hf,hex,fun B hB => ⟨hgap B hB,?_⟩⟩
  intro c Φ Ψ r
  rw [← sub_pos,total_change hB,hf,sub_zero,kinetic,kinetic,map_zero,zero_div,sub_zero]
  exact add_pos_of_pos_of_nonneg (hgap B hB) (div_nonneg (metric_nonneg r) (by norm_num))

end SeedCore.V5.BchA
