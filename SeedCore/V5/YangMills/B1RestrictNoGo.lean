import SeedCore.V5.YangMills.B1RestrictFlux
import SeedCore.V5.YangMills.B1RestrictCompact

/-!
# Niejednoznaczność rzutowania na łącza zwarte

Impuls na jednym łączu daje różne siły przy tych samych macierzach.
Wersja ze znakami przeciwnymi ma nawet identyczną energię.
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
open SeedCore.L5_JRCurrent
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair}

/-- Zmiana jednego reprezentanta na torusie. -/
def spike (a : Fin 3) (x : Sites n) (c : ℝ) : LinkArray n :=
  fun i y => if i = a ∧ y = x then c else 0

theorem spike_invisible (hu : normSq u = 1) {q c : ℝ} {k : ℤ}
    (hc : q * c = 2 * Real.pi * (k : ℝ)) (a : Fin 3) (x : Sites n) :
    embed u q (spike a x c) = embed u q 0 := by
  apply (embed_eq_iff_mod hu _ _ _).mpr
  intro i y
  by_cases h : i = a ∧ y = x
  · exact ⟨k, by simpa only [spike, ite_eq_left h, Pi.zero_apply, sub_zero] using hc⟩
  · exact ⟨0, by simp [spike, h]⟩

theorem exists_invisible_step (q : ℝ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ k : ℤ, q * c = 2 * Real.pi * (k : ℝ) := by
  by_cases hq : q = 0
  · exact ⟨1, one_ne_zero, 0, by simp [hq]⟩
  exact ⟨2 * Real.pi / q, div_ne_zero (by positivity) hq, 1, by
    rw [Int.cast_one, mul_one]
    field_simp⟩

variable [∀ a, NeZero (n a)]

theorem after_ne_origin {b : Fin 3} (hb : 1 < n b) :
    after b (0 : Sites n) ≠ 0 := by
  intro h
  have he := congrFun h b
  simp only [after, Function.update_self, Pi.zero_apply, zero_add] at he
  have hn := congrArg Fin.val he
  rw [Fin.val_one', Nat.mod_eq_of_lt hb, Fin.val_zero] at hn
  exact Nat.one_ne_zero hn

theorem spike_flux {a b : Fin 3} (hab : b ≠ a) (hb : 1 < n b) (c : ℝ) :
    flux (spike a (0 : Sites n) c) a b 0 = c := by
  simp [flux, spike, hab, after_ne_origin hb]

/-- Żadne przyjęcie wartości q nie daje wiernego opisu wszystkich potencjałów. -/
theorem embed_not_injective (hu : normSq u = 1) (q : ℝ) :
    ¬Function.Injective (embed (n := n) u q) := by
  obtain ⟨c,hc,k,hk⟩ := exists_invisible_step q
  intro h
  have he := h (spike_invisible hu hk 0 (0 : Sites n))
  exact hc (by simpa [spike] using congrFun (congrFun he 0) 0)

theorem other_axis (b : Fin 3) : ∃ a : Fin 3, b ≠ a := by
  by_cases hb : b = 0
  · exact ⟨1, by rw [hb]; decide⟩
  · exact ⟨0, hb⟩

/-- Dla każdego torusa o więcej niż jednym wierzchołku istnieje przedstawiciel
tożsamości z niezerowym strumieniem, siłą i energią Maxwella. -/
theorem invisible_magnetic (hu : normSq u = 1) (q : ℝ) {b : Fin 3} (hb : 1 < n b) :
    ∃ A : LinkArray n, embed u q A = embed u q 0 ∧
      flux A ≠ 0 ∧ magnetic A ≠ 0 ∧ emEnergy A 0 ≠ 0 := by
  obtain ⟨a, hab⟩ := other_axis b
  obtain ⟨c,hc,k,hk⟩ := exists_invisible_step q
  let A := spike a (0 : Sites n) c
  have hf : flux A ≠ 0 := by
    intro he
    have hh := spike_flux hab hb c
    change flux A a b 0 = c at hh
    rw [he] at hh
    exact hc hh.symm
  exact ⟨A, spike_invisible hu hk a _, hf,
    mt (magnetic_eq_zero_iff A).mp hf, mt (magnetic_energy_zero_iff A).mp hf⟩

/-- Dokładne kryterium faktoryzacji siły przez zwarte łącza, bez założenia ciągłości. -/
theorem magnetic_descends_iff (hu : normSq u = 1) (q : ℝ) :
    (∃ F : NonAbelianLinks n 2 → LinkArray n, ∀ A, F (embed u q A) = magnetic A) ↔
      ∀ b, n b = 1 := by
  constructor
  · rintro ⟨F, hF⟩ b
    by_contra hn
    have hb : 1 < n b := by
      have := NeZero.ne (n b)
      omega
    obtain ⟨A,he,_,hm,_⟩ := invisible_magnetic hu q hb
    apply hm
    rw [← hF, he, hF]
    exact funext fun a => funext (magnetic_zero a)
  · intro hn
    have hs (x y : Sites n) : x = y := by
      funext a
      apply Fin.ext
      have hx := (x a).isLt
      have hy := (y a).isLt
      have ha := hn a
      omega
    refine ⟨fun _ => 0, fun A => Eq.symm ((magnetic_eq_zero_iff A).mpr ?_)⟩
    funext a b x
    rw [flux, hs (after a x) x, hs (after b x) x]
    simp

theorem energy_does_not_descend (hu : normSq u = 1) (q : ℝ) {b : Fin 3} (hb : 1 < n b) :
    ¬ ∃ W : NonAbelianLinks n 2 → ℝ, ∀ A, W (embed u q A) = emEnergy A 0 := by
  obtain ⟨A,he,_,_,hw⟩ := invisible_magnetic hu q hb
  rintro ⟨W,hW⟩
  apply hw
  rw [← hW, he, hW]
  exact (magnetic_energy_zero_iff _).mpr (by funext a b x; exact flux_zero a b x)

theorem flux_neg (A : LinkArray n) : flux (-A) = -flux A := by
  funext a b x
  simp only [flux, Pi.neg_apply]
  ring

theorem neg_lift_pair (hu : normSq u = 1) (q : ℝ) {b : Fin 3} (hb : 1 < n b) :
    ∃ A : LinkArray n, embed u q A = embed u q (-A) ∧
      (∀ E, emEnergy A E = emEnergy (-A) E) ∧ magnetic A ≠ magnetic (-A) := by
  obtain ⟨A,he,hf,_,_⟩ := invisible_magnetic hu q hb
  refine ⟨A, ?_, ?_, ?_⟩
  · apply (embed_eq_iff_mod hu _ _ _).mpr
    intro i x
    obtain ⟨k,hk⟩ := (embed_eq_iff_mod hu q _ _).mp he i x
    simp only [Pi.zero_apply, sub_zero] at hk
    refine ⟨k + k, ?_⟩
    simp only [Pi.neg_apply, sub_neg_eq_add, mul_add, hk, Int.cast_add]
  · intro E
    simp only [emEnergy, flux_neg, Pi.neg_apply, neg_sq]
  · intro hm
    have h := (magnetic_eq_iff _ _).mp hm
    rw [flux_neg] at h
    apply hf
    funext i j x
    have hi := congrFun (congrFun (congrFun h i) j) x
    simp only [Pi.neg_apply] at hi
    simp only [Pi.zero_apply]
    linarith

end SeedCore.V5.B1Restrict
