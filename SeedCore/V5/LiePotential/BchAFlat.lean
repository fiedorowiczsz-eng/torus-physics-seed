import SeedCore.V5.LiePotential.BchASignedFlat
import SeedCore.V5.LiePotential.BchAStrict
import SeedCore.V5.LiePotential.BchACompactAxis

/-!
# Najmocniejsza próba przez płaskie dane

Dla każdego niestałego g stabilny zakaz uzyskujemy już na danych z
zerową rzeczywistą rotacją i jednocześnie trywialnym transportem po
wszystkich zamkniętych drogach zwartych. Wyjątki dla cienkich torusów
i ładunku zero są opisane oddzielnie.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b : Fin 3} {g k : Gauge n}

theorem flat_rigid (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hg : FlatTest q g) : ∀ x, g.val x = g.val 0 := by
  have hc := flat_central hq hg hab ha hb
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
  obtain ⟨B,hB,he⟩ := hg (Mirror.labels q i j x) (Mirror.pure_projection hq hj x)
  exact ((Mirror.signed_flat_gap hq hc hj hi' hj' h₁ hB).ne' he).elim

theorem flat_thin (hq : q ≠ 0) (ht : Thin n) (g : Gauge n) : FlatTest q g := by
  rintro f ⟨k,hk⟩
  let m : Gauge n := ⟨fun x => g.val x * k.val x,fun x => su2_mul (g.property x) (k.property x)⟩
  obtain ⟨B,hB,hE⟩ := (pure_lift_iff hq).mpr ht m
  refine ⟨B,?_,hE⟩
  unfold Lifts at hk hB ⊢
  rw [hB,hk,transform_product g k m (fun _ => rfl)]

theorem flat_iff (q : ℝ) (g : Gauge n) :
    FlatTest q g ↔ (∀ x, g.val x = g.val 0) ∨ (q ≠ 0 ∧ Thin n) := by
  constructor
  · intro hg
    by_cases hq : q = 0
    · subst q
      obtain ⟨B,hB,_⟩ := hg 0 (pure_gradient 0 0 (by simp))
      left
      apply neutral_constant
      intro A hA
      refine ⟨A,?_,hA⟩
      funext i x
      simpa only [project,link_neutral,nonAbelianGaugeTransform] using congrFun (congrFun hB i) x
    by_cases ht : Thin n
    · exact Or.inr ⟨hq,ht⟩
    unfold Thin at ht
    push Not at ht
    obtain ⟨i,j,hi,hj,hij⟩ := ht
    exact Or.inl (flat_rigid hq hij hi hj hg)
  · rintro (hc | ⟨hq,ht⟩)
    · intro f _
      obtain ⟨B,hB,he⟩ := global_lift q g hc (gradient f)
      exact ⟨B,hB,he.trans (gradient_zero _)⟩
    exact flat_thin hq ht g

theorem pure_after {A B : Potential n} (hk : Lifts q k 0 A) (hg : Lifts q g A B) :
    ∃ m : Gauge n, Lifts q m 0 B := by
  let m : Gauge n := ⟨fun x => g.val x * k.val x,fun x => su2_mul (g.property x) (k.property x)⟩
  exact ⟨m,composition (fun _ => rfl) hk hg⟩

/-- Jeden rzeczywisty gradient zależny tylko od g i q wystarcza jednocześnie
dla wszystkich sprzężeń, wszystkich pól Higgsa i JR oraz wszystkich wyborów
nowego pędu. Obie projekcje należą do orbity łączy jednostkowych. -/
theorem strict_full_flat (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hn : ¬ ∀ x, g.val x = g.val 0) :
    ∃ (f : Sites n → Color) (k : Gauge n), energy (gradient f) = 0 ∧
      Lifts q k 0 (gradient f) ∧ (∃ B, Lifts q g (gradient f) B) ∧
      ∀ B, Lifts q g (gradient f) B → (∃ m, Lifts q m 0 B) ∧ 0 < energy B ∧
        ∀ (c : Couplings) (Φ : Scalar n) (Ψ : DoubletField n) (r : Mom n),
          total q c (gradient f) Φ Ψ 0 < total q c B (moveHiggs g Φ) (moveSpin g Ψ) r := by
  have h : ¬ FlatTest q g := fun hg => hn (flat_rigid hq hab ha hb hg)
  unfold FlatTest at h
  push Not at h
  obtain ⟨f,⟨k,hk⟩,hf⟩ := h
  refine ⟨f,k,gradient_zero f,hk,lift_exists hq _ _,fun B hB => ⟨pure_after hk hB,?_⟩⟩
  have hgap := lt_of_le_of_ne (energy_nonneg B) (Ne.symm (hf B hB))
  refine ⟨hgap,?_⟩
  intro c Φ Ψ r
  rw [← sub_pos,total_change hB,gradient_zero,sub_zero,kinetic,kinetic,map_zero,zero_div,sub_zero]
  exact add_pos_of_pos_of_nonneg hgap (div_nonneg (metric_nonneg r) (by norm_num))

end SeedCore.V5.BchA
