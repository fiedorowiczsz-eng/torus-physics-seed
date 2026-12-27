import SeedCore.V5.Green.B8GreenRates
import Mathlib.Data.ZMod.ValMinAbs

/-! # B8.1. Norma operatorowa na wszystkich danych kratowych

Reprezentant minimalny modulo okres w każdej osi wybiera wielomian
interpolujący. Dla parzystego okresu wybieramy dodatni koniec pasma.
Porównanie odbywa się w węzłach ze wspólną miarą h³.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open Filter Topology

section Parseval

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Synteza rzeczywista. Normalizację umieszczamy w amplitudach. -/
def synth (b : Mode n → ℂ) : ScalarField n :=
  fun x => (∑ m, b m * planeWave (index m) x).re

theorem synth_pair (b : Mode n → ℂ) (f : ScalarField n) :
    (∑ x, f x * synth b x) = ∑ m, (b m * star (coefficient m f)).re := by
  simp only [synth, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coefficient, star_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, ← Complex.re_ofReal_mul]
  exact congrArg Complex.re (by ring)

/-- Twierdzenie Parsevala z normalizacją analizy z L5. -/
theorem seed_parseval (f : ScalarField n) :
    (∑ m, ‖coefficient m f‖ ^ 2) = (Fintype.card (Sites n) : ℝ) * ∑ x, f x ^ 2 := by
  calc
    _ = ∑ m : Mode n, (coefficient m f * star (coefficient m f)).re := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = ∑ x, f x * synth (fun m => coefficient m f) x := (synth_pair _ _).symm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [synth, fourier_synthesis, card_modes]
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring

/-- Nierówność dla dowolnych współczynników, także bez symetrii hermitowskiej. -/
theorem synth_l2_bound (b : Mode n → ℂ) :
    (∑ x, synth b x ^ 2) ≤ (Fintype.card (Sites n) : ℝ) * ∑ m, ‖b m‖ ^ 2 := by
  have he : (∑ x, synth b x ^ 2) ≤ ∑ m, ‖b m‖ * ‖coefficient m (synth b)‖ := by
    simp only [sq, synth_pair]
    refine Finset.sum_le_sum fun m _ => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.star_def, Complex.norm_conj]
  have hg : 0 ≤ ∑ x, synth b x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := (pow_le_pow_left₀ hg he 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [seed_parseval] at hs
  rcases hg.eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  · by_contra! h
    linarith [mul_lt_mul_of_pos_right h hp]

/-- Mnożnik rzeczywisty o wartości bezwzględnej ≤ C daje normę ≤ C. -/
theorem real_multiplier_bound (f : ScalarField n) (w : Mode n → ℝ)
    {C : ℝ} (hw : ∀ m, |w m| ≤ C) :
    (∑ x, synth (fun m => (w m : ℂ) * (coefficient m f / (Fintype.card (Sites n) : ℂ))) x ^ 2) ≤
      C ^ 2 * ∑ x, f x ^ 2 := by
  have hc : 0 < (Fintype.card (Sites n) : ℝ) := by exact_mod_cast Fintype.card_pos
  refine (synth_l2_bound _).trans ?_
  calc
    _ ≤ (Fintype.card (Sites n) : ℝ) *
        ∑ m, (C ^ 2 / (Fintype.card (Sites n) : ℝ) ^ 2) * ‖coefficient m f‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) hc.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_natCast, mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw m) 2)
        (sq_nonneg _)).trans_eq (by ring)
    _ = _ := by
      rw [← Finset.mul_sum, seed_parseval]
      field_simp

end Parseval

abbrev Dual (N : ℕ) := Mode (cube (N + 1))

def balanced (N : ℕ) (m : Dual N) : Wave := fun a => (m a).valMinAbs

theorem balanced_residue (N : ℕ) (m : Dual N) : residue N (balanced N m) = m := by
  funext a
  exact ZMod.coe_valMinAbs _

theorem balanced_resolved (N : ℕ) (m : Dual N) : Resolved N (balanced N m) := by
  intro a
  have h : (balanced N m a).natAbs ≤ (N + 1) / 2 := ZMod.natAbs_valMinAbs_le (m a)
  omega

theorem balanced_phase (N : ℕ) (m : Dual N) (x : Grid N) :
    phase (balanced N m) (node N x) = planeWave (index m) x := by
  rw [← phase_node]
  exact phase_alias N _ _ ((balanced_residue N m).trans (modeOf_index m).symm) x

def balancedAmp (N : ℕ) (f : ScalarField (cube (N + 1))) (m : Dual N) : ℂ :=
  coefficient m f / (Fintype.card (Grid N) : ℂ)

def extension (N : ℕ) (f : ScalarField (cube (N + 1))) : Coord → ℝ :=
  source (balanced N) (balancedAmp N f)

def potential (N : ℕ) (f : ScalarField (cube (N + 1))) : Coord → ℝ :=
  inverse (balanced N) (balancedAmp N f)

theorem sample_balanced (N : ℕ) (f : ScalarField (cube (N + 1))) :
    sample N (balanced N) (balancedAmp N f) = f := by
  have hc : (Fintype.card (Grid N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext x
  simp only [sample, source, packet, one_mul, tone, balancedAmp, balanced_phase,
    ← Complex.re_sum, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [fourier_synthesis, card_modes, mul_div_cancel_left₀ _ hc, Complex.ofReal_re]

theorem extension_nodes (N : ℕ) (f : ScalarField (cube (N + 1))) (x : Grid N) :
    extension N f (node N x) = f x :=
  congrFun (sample_balanced N f) x

theorem extension_neutral (N : ℕ) (f : ScalarField (cube (N + 1))) (hf : ∑ x, f x = 0) :
    mean (extension N f) = 0 := by
  rw [extension, ← aliasMean_eq _ _ (balanced_resolved N), ← sample_neutral_iff,
    sample_balanced, hf]

theorem potential_poisson (N : ℕ) (f : ScalarField (cube (N + 1))) (hf : ∑ x, f x = 0) :
    mean (potential N f) = 0 ∧ minusDelta (potential N f) = extension N f :=
  (inverse_poisson (balanced N) (balancedAmp N f) (extension_neutral N f hf)).2.2

def gridError (N : ℕ) (f : ScalarField (cube (N + 1))) : ScalarField (cube (N + 1)) :=
  fun x => scaledGreen (spacing N) f x - potential N f (node N x)

def discrepancy (N : ℕ) (m : Dual N) : ℝ :=
  (gridEigen N (balanced N m))⁻¹ - (eigen (balanced N m))⁻¹

theorem gridError_synth (N : ℕ) (f : ScalarField (cube (N + 1))) (hf : ∑ x, f x = 0) :
    gridError N f = synth (fun m => (discrepancy N m : ℂ) * balancedAmp N f m) := by
  funext x
  have he := scaledGreen_sample_centre N (balanced N) (balancedAmp N f) x
  rw [sample_balanced, centre_eq _ hf] at he
  rw [gridError, he, interpolant, potential, inverse, packet, packet, synth,
    ← Finset.sum_sub_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [tone, balanced_phase, ← sub_mul, mul_assoc, Complex.re_ofReal_mul, discrepancy]

def gridL2 (N : ℕ) (f : ScalarField (cube (N + 1))) : ℝ :=
  Real.sqrt (spacing N ^ 3 * ∑ x, f x ^ 2)

/-- Jednostajna estymata operatorowa dla dowolnych neutralnych danych
względem interpolacji trygonometrycznej o minimalnych indeksach. -/
theorem lapGreen_l2 (N : ℕ) (f : ScalarField (cube (N + 1))) (hf : ∑ x, f x = 0) :
    gridL2 N (gridError N f) ≤ nyquistConstant * spacing N ^ 2 * gridL2 N f := by
  have hs := spacing_pos N
  have hb : (∑ x, gridError N f x ^ 2) ≤
      (nyquistConstant * spacing N ^ 2) ^ 2 * ∑ x, f x ^ 2 := by
    rw [gridError_synth N f hf]
    exact real_multiplier_bound f (discrepancy N)
      (fun m => inverse_symbol_optimal (balanced_resolved N m))
  unfold gridL2
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb (pow_pos hs 3).le)).trans_eq ?_
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
    (mul_nonneg nyquistConstant_pos.le (sq_nonneg _))]

section Extremizer

open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add rot_zero)

theorem phase_sub (k l : Wave) (y : Coord) :
    phase (k - l) y = phase k y * star (phase l y) := by
  have hn (t : ℝ) : SeedCore.L0_Seed.rot (-t) = star (SeedCore.L0_Seed.rot t) := by
    simpa only [fourierPhase_eq] using phase_neg t
  simp only [phase, momentum, Pi.sub_apply, Int.cast_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, rot_add, hn]

theorem residue_sub (N : ℕ) (k l : Wave) :
    residue N (k - l) = residue N k - residue N l := by
  funext a
  simp [residue, modeOf]

theorem grid_phase_sum_zero (N : ℕ) (k : Wave) (hk : residue N k ≠ 0) :
    ∑ x, phase k (node N x) = 0 := by
  apply Complex.ext
  · rw [Complex.re_sum, Complex.zero_re]
    simpa [tone, hk] using tone_grid_sum N k 1
  · rw [Complex.im_sum, Complex.zero_im]
    simpa [tone, hk] using tone_grid_sum N k (-Complex.I)

theorem edge_real (j : ℕ) (x : Grid (2 * j + 1)) :
    (sample (2 * j + 1) (monoIndex (j + 1)) amp x : ℂ) =
      phase (axial (j + 1)) (node (2 * j + 1) x) := by
  let k := axial (j + 1)
  have he : residue (2 * j + 1) (0 - k) = residue (2 * j + 1) k := by
    have hg : k - (0 - k) = axial (2 * j + 1 + 1) := by
      funext a
      fin_cases a <;> simp [k, axial]; omega
    symm
    rw [← sub_eq_zero, ← residue_sub, hg, alias_dc]
  have h := phase_alias _ _ _ he x
  rw [phase_sub] at h
  have hz : phase 0 (node (2 * j + 1) x) = 1 := by simp [phase, momentum, rot_zero]
  rw [hz, one_mul, Complex.star_def] at h
  simpa only [sample, source, packet, monoIndex, amp, tone, Fintype.sum_unique, one_mul]
    using Complex.conj_eq_iff_re.mp h

/-- Mod o naprzemiennych znakach ma tylko jeden współczynnik Fouriera. -/
theorem edge_support (j : ℕ) (m : Dual (2 * j + 1))
    (hm : m ≠ residue (2 * j + 1) (axial (j + 1))) :
    balancedAmp (2 * j + 1) (sample (2 * j + 1) (monoIndex (j + 1)) amp) m = 0 := by
  have hne : residue (2 * j + 1) (axial (j + 1) - index m) ≠ 0 := by
    rw [residue_sub, sub_ne_zero]
    have he : residue (2 * j + 1) (index m) = m := modeOf_index m
    rw [he]
    exact Ne.symm hm
  rw [balancedAmp, coefficient]
  simp_rw [edge_real, ← phase_node, ← phase_sub, grid_phase_sum_zero _ _ hne, zero_div]

theorem edge_balanced (j : ℕ) :
    balanced (2 * j + 1) (residue (2 * j + 1) (axial (j + 1))) = axial (j + 1) := by
  funext a
  fin_cases a
  · simpa [balanced, residue, modeOf, axial, cube] using
      (ZMod.valMinAbs_natCast_of_le_half (n := 2 * j + 1 + 1) (a := j + 1) (by omega))
  · simp [balanced, residue, modeOf, axial]
  · simp [balanced, residue, modeOf, axial]

theorem gridL2_scale (N : ℕ) (c : ℝ) (hc : 0 ≤ c) (f : ScalarField (cube (N + 1))) :
    gridL2 N (fun x => c * f x) = c * gridL2 N f := by
  simp only [gridL2, mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

theorem edge_norm (j : ℕ) :
    gridL2 (2 * j + 1) (sample (2 * j + 1) (monoIndex (j + 1)) amp) = 1 := by
  have he (x : Grid (2 * j + 1)) :
      sample (2 * j + 1) (monoIndex (j + 1)) amp x ^ 2 = 1 := by
    have hh := congrArg (fun z : ℂ => ‖z‖) (edge_real j x)
    simp only [Complex.norm_real, Real.norm_eq_abs, phase_norm] at hh
    rw [← sq_abs, hh, one_pow]
  unfold gridL2
  simp_rw [he]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, mul_comm, cube_spacing_volume,
    Real.sqrt_one]

/-- Stała w normie operatorowej jest osiągana dla sygnału o normie jeden. -/
theorem lapGreen_l2_optimal (j : ℕ) :
    let N := 2 * j + 1
    let f := sample N (monoIndex (j + 1)) amp
    (∑ x, f x) = 0 ∧ gridL2 N f = 1 ∧
    gridL2 N (gridError N f) = nyquistConstant * spacing N ^ 2 := by
  let N := 2 * j + 1
  let f := sample N (monoIndex (j + 1)) amp
  let C := nyquistConstant * spacing N ^ 2
  have hc : 0 ≤ C := mul_nonneg nyquistConstant_pos.le (sq_nonneg _)
  have hn : (∑ x, f x) = 0 := (nyquist_attained j).2.1
  have he (m : Dual N) : (discrepancy N m : ℂ) * balancedAmp N f m =
      (C : ℂ) * balancedAmp N f m := by
    by_cases hm : m = residue N (axial (j + 1))
    · rw [hm, discrepancy, edge_balanced, edge_symbol]
    · rw [edge_support j m hm, mul_zero, mul_zero]
  have hg : gridError N f = fun x => C * f x := by
    rw [gridError_synth _ _ hn]
    funext x
    have hcard : (Fintype.card (Grid N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp_rw [synth, he]
    simp only [balancedAmp, mul_assoc, ← Finset.mul_sum, Complex.re_ofReal_mul,
      div_mul_eq_mul_div, ← Finset.sum_div]
    rw [fourier_synthesis, card_modes, mul_div_cancel_left₀ _ hcard, Complex.ofReal_re]
  refine ⟨hn, edge_norm j, ?_⟩
  change gridL2 N (gridError N f) = C
  rw [hg, gridL2_scale _ _ hc, edge_norm, mul_one]

end Extremizer

end SeedCore.V5.B8Green

end
