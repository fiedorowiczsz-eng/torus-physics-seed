import SeedCore.V5.Witness.PairNHuge
import SeedCore.V5.Witness.PairNQuadratic

/-!
# Ewolucja dużego strumienia

Drugą pochodną liczymy z rzeczywistej kodywergencji L5. Na torusie
o dwóch warstwach dwa sąsiednie węzły się pokrywają. Daje to współczynnik
4 zamiast 3. W obu przypadkach wielki strumień jest niestacjonarny.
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
open Filter
open scoped Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q M : ℝ} {k : ℕ}

theorem sheet_magnetic (c : ℝ) (i : Fin 3) (x : Sites n) :
    magnetic (sheet c) i x =
      if i = 2 then 2 * sheet c 2 x - sheet c 2 (after 0 x) - sheet c 2 (before 0 x)
      else 0 := by
  fin_cases i <;> simp [magnetic, coDiv, Fin.sum_univ_three, diff, flux, sheet, after, before]
  split_ifs <;> ring

def factor (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : ℝ :=
  if (1 : Fin (n 0)) + 1 = 0 then 4 else 3

theorem sheet_curvature (hn : 1 < n 0) (c : ℝ) :
    flux (magnetic (sheet (n := n) c)) 2 0 0 = factor n * c := by
  simp only [flux, sheet_magnetic]
  simp [sheet, after, before, one_ne_origin hn, factor]
  split <;> ring

def deceleration (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (q : ℝ) (k : ℕ) : ℝ :=
  2 * q ^ 2 - factor n * angle k

theorem deceleration_neg (hk : q ^ 2 < angle k) : deceleration n q k < 0 := by
  have ha := sq_nonneg q
  unfold deceleration factor
  split <;> linarith

variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem wound_acceleration (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (h : Solution u q (wound q k) P D A E) :
    HasDerivAt (fun t => q * -flux (E t) 2 0 0) (deceleration n q k) 0 := by
  refine ((flux_accel h.l5 0 2 0 0).const_mul q).congr_deriv ?_
  rw [h.initA, paired, h.initP, h.initD, wound_curl hu hq hn, wound, sheet_curvature hn]
  unfold deceleration
  field_simp

theorem wound_quadratic (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (h : Solution u q (wound q k) P D A E) :
    Tendsto (fun t => (q * flux (A t) 2 0 0 - angle k) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (deceleration n q k / 2)) := by
  apply quadratic_limit (g := fun t => q * -flux (E t) 2 0 0)
  · exact fun t => ((flux_rate h.l5 t 2 0 0).const_mul q).sub_const (angle k)
  · rw [h.initA, wound_angle hq hn, sub_self]
  · rw [h.initE, flux_zero, neg_zero, mul_zero]
  · exact wound_acceleration hu hq hn h

theorem Huge.persists (h : Solution u q (wound q k) P D A E) (hh : Huge q M (A 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Huge q M (A t) := by
  have hc := (flux_rate h.l5 0 2 0 0).continuousAt
  exact (((hc.const_mul q).abs.tendsto.eventually (lt_mem_nhds hh.1)).and
    (hc.abs.tendsto.eventually (lt_mem_nhds hh.2)))

theorem wound_evolves (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (h : Solution u q (wound q k) P D A E) (hh : Huge q M (A 0)) (hk : q ^ 2 < angle k) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), Huge q M (A t) ∧ q * flux (A t) 2 0 0 < angle k := by
  have hd : deceleration n q k / 2 < 0 := by linarith [deceleration_neg (n := n) hk]
  filter_upwards [self_mem_nhdsWithin, (hh.persists h).filter_mono nhdsWithin_le_nhds,
    (wound_quadratic hu hq hn h).eventually (gt_mem_nhds hd)] with t ht ht' hs
  change (q * flux (A t) 2 0 0 - angle k) / t ^ 2 < 0 at hs
  rw [div_lt_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from ht)), zero_mul] at hs
  exact ⟨ht',sub_neg.mp hs⟩

end SeedCore.V5.PairN
