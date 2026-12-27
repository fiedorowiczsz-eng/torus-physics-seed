import SeedCore.V5.Witness.PairNSolution
import SeedCore.V5.YangMills.B1RestrictCapEnergy

/-!
# Nieskończona rodzina nieusuwalnych przekroczeń progu

Wartości potencjału umieszczamy w kierunku 2 na tej samej warstwie co
materię. Nieparzyste wielokrotności π są dobrane celowo. Ujemny kosinus
plakietki wyklucza nawet wybór innego podniesienia do gałęzi capEnergy.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L3_LatticeNonAbelian
open SeedCore.V5.B1Restrict

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q M : ℝ}

def sheet (c : ℝ) : LinkArray n :=
  fun i x => if i = 2 ∧ x 0 = 0 then c else 0

def angle (k : ℕ) : ℝ := Real.pi + k * (2 * Real.pi)

def wound (q : ℝ) (k : ℕ) : LinkArray n := sheet (angle k / q)

theorem one_ne_origin (hn : 1 < n 0) : (1 : Fin (n 0)) ≠ 0 := by
  intro he
  have hh := congrArg Fin.val he
  rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at hh
  exact Nat.one_ne_zero hh

theorem sheet_flux (hn : 1 < n 0) (c : ℝ) : flux (sheet (n := n) c) 2 0 0 = c := by
  simp [sheet, flux, after, one_ne_origin hn]

theorem wound_angle (hq : q ≠ 0) (hn : 1 < n 0) (k : ℕ) :
    q * flux (wound (n := n) q k) 2 0 0 = angle k := by
  rw [wound, sheet_flux hn, mul_div_cancel₀ _ hq]

omit [∀ a, NeZero (n a)] in
theorem angle_cos (k : ℕ) : Real.cos (angle k) = -1 := by
  rw [angle, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

omit [∀ a, NeZero (n a)] in
theorem large_angle (q M : ℝ) :
    ∃ k : ℕ, max M (2 * Real.pi) < angle k ∧
      |q| * max M (2 * Real.pi) < angle k ∧ q ^ 2 < angle k := by
  let R := max M (2 * Real.pi)
  let L := max (max R (|q| * R)) (q ^ 2)
  obtain ⟨k,hk⟩ := exists_nat_gt (L / (2 * Real.pi))
  have ha : L < angle k := ((div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk).trans
    (lt_add_of_pos_left _ Real.pi_pos)
  exact ⟨k,lt_of_le_of_lt (le_max_left R _) ((le_max_left _ _).trans_lt ha),
    lt_of_le_of_lt (le_max_right _ (|q| * R)) ((le_max_left _ _).trans_lt ha),
    (le_max_right _ _).trans_lt ha⟩

theorem wound_large (hq : q ≠ 0) (hn : 1 < n 0) (M : ℝ) :
    ∃ k : ℕ, Huge q M (wound (n := n) q k) ∧ q ^ 2 < angle k := by
  obtain ⟨k,ha,hb,hc⟩ := large_angle q M
  refine ⟨k,⟨?_,?_⟩,hc⟩
  · rw [wound_angle hq hn k, abs_of_pos ((sq_nonneg _).trans_lt hc)]
    exact ha
  · apply lt_of_mul_lt_mul_left _ (abs_nonneg q)
    rw [← abs_mul, wound_angle hq hn k, abs_of_pos ((sq_nonneg _).trans_lt hc)]
    exact hb

theorem wound_curl (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0) (k : ℕ) :
    flux (jrChargeCurrent (n := n) u 0 q (embed u q (wound q k))
      (join u layerP layerD)) 2 0 0 = 2 * q := by
  rw [layer_curl hu hn, gridLink, fourierPhase_eq]
  have hw : q * wound (n := n) q k 2 0 = angle k := by
    simp [wound, sheet, mul_div_cancel₀ _ hq]
  rw [hw]
  simp [rot, angle_cos]

theorem wound_no_representative (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (k : ℕ) {B : LinkArray n} (he : embed u q B = embed u q (wound q k)) :
    ¬halfBranch q B := by
  intro hb
  have hh := congrArg (fun U => wilsonPlaquetteAction U 2 0 0) he
  simp only [wilsonAction_embed hu, abelian_wilsonAction_eq_one_sub_cos,
    wound_angle hq hn, angle_cos] at hh
  linarith [half_cos (hb 2 0 0)]

theorem large_exists (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0) (M : ℝ) :
    ∃ (k : ℕ) (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      Solution u q (wound q k) P D A E ∧ Huge q M (A 0) ∧ q ^ 2 < angle k := by
  obtain ⟨k,hh,ha⟩ := wound_large hq hn M
  obtain ⟨P,D,A,E,h⟩ := solution_exists (n := n) hu q (wound q k)
  exact ⟨k,P,D,A,E,h,by rw [h.initA]; exact hh,ha⟩

end SeedCore.V5.PairN
