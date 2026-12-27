import SeedCore.V5.YangMills.B1RestrictMultiplicity
import SeedCore.V5.YangMills.B1RestrictCut

/-!
# Brak jednostajnego przybliżenia dla nieograniczonych danych

Dwa niezależne argumenty. Zwartość wyklucza każdą ciągłą siłę na
łączach nawet po zmianie sposobu kodowania potencjału. Okresowość
konkretnego osadzenia wyklucza także siły nieciągłe z dowolnym
skończonym zbiorem dodatkowych etykiet.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

theorem magnetic_scale (A : LinkArray n) (c : ℝ) (i : Fin 3) (x : Sites n) :
    magnetic (c • A) i x = c * magnetic A i x := by
  simp only [magnetic,coDiv,diff,flux_scale,mul_sub,Finset.mul_sum]

theorem force_component {A : LinkArray n} (h : magnetic A ≠ 0) :
    ∃ a x, magnetic A a x ≠ 0 := by
  by_contra! hz
  exact h (funext fun a => funext (hz a))

theorem compact_force_error {b : Fin 3} (hb : 1 < n b)
    (Q : NonAbelianLinks n 2 → LinkArray n)
    (hc : ContinuousOn Q {U | ∀ a x, IsSU2Mat (U a x)}) :
    ∃ a x, ∀ R : ℝ, ∃ A : LinkArray n,
      ∀ U : NonAbelianLinks n 2, (∀ i y, IsSU2Mat (U i y)) →
        R < |magnetic A a x - Q U a x| := by
  obtain ⟨i,hi⟩ := other_axis b
  let S := spike i (0 : Sites n) 1
  have hn : magnetic S ≠ 0 := by
    intro hm
    have hh := congrFun (congrFun (congrFun ((magnetic_eq_zero_iff S).mp hm) i) b) 0
    exact one_ne_zero ((spike_flux hi hb 1).symm.trans hh)
  obtain ⟨a,x,hx⟩ := force_component hn
  have hh : ContinuousOn (fun U => Q U a x) {U | ∀ j y, IsSU2Mat (U j y)} :=
    (continuous_apply x).comp_continuousOn ((continuous_apply a).comp_continuousOn hc)
  obtain ⟨C,hC⟩ := (links_compact n).bddAbove_image hh
  refine ⟨a,x,fun R => ⟨((C + R + 1) / magnetic S a x) • S,?_⟩⟩
  intro U hU
  have hu : Q U a x ≤ C := hC ⟨U,hU,rfl⟩
  rw [magnetic_scale,div_mul_cancel₀ _ hx]
  exact lt_of_lt_of_le (by linarith : R < C + R + 1 - Q U a x) (le_abs_self _)

omit [∀ a, NeZero (n a)] in
theorem invisible_multiple (hu : normSq u = 1) {q : ℝ} {S : LinkArray n}
    (h : embed u q S = embed u q 0) (k : ℕ) :
    embed u q ((k : ℝ) • S) = embed u q 0 := by
  apply (embed_eq_iff_mod hu _ _ _).mpr
  intro i x
  obtain ⟨m,hm⟩ := (embed_eq_iff_mod hu _ _ _).mp h i x
  refine ⟨(k : ℤ) * m,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_zero,Int.cast_mul,
    Int.cast_natCast] at hm ⊢
  linear_combination (k : ℝ) * hm

theorem finite_force_error (hu : normSq u = 1) (q : ℝ) {b : Fin 3} (hb : 1 < n b)
    {ι : Type*} [Finite ι] (Q : NonAbelianLinks n 2 → ι → LinkArray n) (A : LinkArray n) :
    ∃ a x, ∀ R : ℝ, ∃ B, embed u q B = embed u q A ∧
      ∀ j, R < |magnetic B a x - Q (embed u q B) j a x| := by
  obtain ⟨S,hs,_,hm,_⟩ := invisible_magnetic hu q hb
  obtain ⟨a,x,hx⟩ := force_component hm
  let d := fun j => magnetic A a x - Q (embed u q A) j a x
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j => |d j|)).bddAbove
  refine ⟨a,x,?_⟩
  intro R
  obtain ⟨k,hk⟩ := exists_nat_gt ((C + R) / |magnetic S a x|)
  rw [div_lt_iff₀ (abs_pos.mpr hx)] at hk
  let B := A - (k : ℝ) • S
  have he : embed u q B = embed u q A := by
    simpa only [sub_zero] using embed_translate hu (invisible_multiple hu hs k) A
  refine ⟨B,he,?_⟩
  intro j
  have hj : |d j| ≤ C := hC (Set.mem_range_self j)
  have hl := abs_sub (d j) (d j - k * magnetic S a x)
  rw [sub_sub_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)] at hl
  rw [he,show B = A - (k : ℝ) • S from rfl,magnetic_sub,Pi.sub_apply,Pi.sub_apply,
    magnetic_scale,sub_right_comm]
  change R < |d j - k * magnetic S a x|
  linarith

end SeedCore.V5.B1Restrict
