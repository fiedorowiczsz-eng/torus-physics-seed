import SeedCore.V5.Green.B8GreenWeak
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-! # B8.1. Widmo nieskończone z jawną kontrolą aliasingu

Dla danych o bezwzględnie sumowalnych amplitudach i skończonym
drugim momencie częstotliwościowym wystarcza odjęcie średniej
na każdej siatce. Nie nakładamy odcięcia na szereg wejściowy.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.L3_LatticeHodge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open MeasureTheory UnitAddTorus Filter Topology

local instance measure_B8GreenSeries : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8GreenSeries : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem eigen_lower {k : Wave} (hk : k ≠ 0) : 4 * Real.pi ^ 2 ≤ eigen k := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hk
  change k a ≠ 0 at ha
  have hn : (1 : ℝ) ≤ |(k a : ℝ)| := by
    have hc : ((1 : ℕ) : ℝ) ≤ ((k a).natAbs : ℝ) := Nat.cast_le.mpr (by omega)
    simpa only [Nat.cast_one, Nat.cast_natAbs, Int.cast_abs] using hc
  calc
    _ = (2 * Real.pi) ^ 2 := by ring
    _ ≤ |momentum k a| ^ 2 := by
      rw [momentum, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hn) _
    _ = momentum k a ^ 2 := sq_abs _
    _ ≤ eigen k := Finset.single_le_sum (f := fun b => momentum k b ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem freeCoeff_le (k : Wave) : freeCoeff k ≤ 1 / 16 := by
  by_cases hk : k = 0
  · rw [hk, freeCoeff_zero]
    norm_num
  have hp := Real.sin_lt Real.pi_div_two_pos
  rw [Real.sin_pi_div_two] at hp
  rw [freeCoeff, one_div, inv_le_inv₀ (eigen_pos hk) (by norm_num)]
  exact le_trans (by nlinarith [Real.pi_pos] : (16 : ℝ) ≤ 4 * Real.pi ^ 2) (eigen_lower hk)

/-- Luka widmowa obowiązuje także po złożeniu dowolnego indeksu modulo M. -/
theorem inverse_grid_bounds (N : ℕ) (k : Wave) :
    0 ≤ (gridEigen N k)⁻¹ ∧ (gridEigen N k)⁻¹ ≤ 1 / 16 := by
  by_cases hm : residue N k = 0
  · rw [gridEigen, hm, scaledSymbol, symbol_zero]
    norm_num
  have hp := (gridEigen_pos_iff _ _).mpr hm
  refine ⟨(inv_pos.mpr hp).le, ?_⟩
  let l := balanced N (residue N k)
  have he : residue N l = residue N k := balanced_residue _ _
  have hn : l ≠ 0 := by
    intro h
    rw [h, residue_zero] at he
    exact hm he.symm
  have hh : gridEigen N l = gridEigen N k := by rw [gridEigen, he, gridEigen]
  have hc := (eigen_lower hn).trans (scaled_coercive (balanced_resolved N (residue N k)))
  rw [hh] at hc
  rw [one_div, inv_le_inv₀ hp (by norm_num)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.pi ^ 2 / 4)
  exact le_trans (le_of_eq (by ring)) hc

/-- Globalna kontrola błędu bez wymogu na pasmo. Koszt możliwych
kolizji pokrywamy drugim momentem tylko dla modów poza pasmem. -/
theorem gap_all (N : ℕ) (k : Wave) :
    |(gridEigen N k)⁻¹ - freeCoeff k| ≤
      spacing N ^ 2 * (nyquistConstant + eigen k / 64) := by
  by_cases h : Resolved N k
  · have he : 0 ≤ eigen k := by
      unfold eigen radiusSq
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine (inverse_symbol_optimal h).trans ?_
    rw [mul_comm nyquistConstant]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  have hx : k ∉ spectralBox ((N + 1) / 2) := by
    intro hm
    exact h fun a => by have ha := (mem_box _ _).mp hm a; omega
  have hl : 4 ≤ spacing N ^ 2 * eigen k := by
    have hn : (N : ℝ) + 1 ≤ 2 * ((((N + 1) / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show N + 1 ≤ 2 * ((N + 1) / 2 + 1) by omega)
    rw [spacing, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by positivity) hn 2, outside_eigen hx]
  have hu := inverse_grid_bounds N k
  have hc : 0 ≤ spacing N ^ 2 * nyquistConstant :=
    mul_nonneg (sq_nonneg _) nyquistConstant_pos.le
  rw [abs_le]
  constructor <;> linarith [freeCoeff_nonneg k, freeCoeff_le k]

def sampleField (N : ℕ) (f : ThreeTorus → ℝ) : ScalarField (cube (N + 1)) :=
  fun x => f (project (node N x))

def periodicPotential (f : ThreeTorus → ℝ) (y : Coord) : ℝ :=
  ∫ t, (periodicGreen t).re * f (project y - t) ∂torusMeasure

theorem scaledGreen_centre_sum (N : ℕ) (f : ScalarField (cube (N + 1))) (x : Grid N) :
    scaledGreen (spacing N) (centre f) x =
      spacing N ^ 2 * ∑ z, f z * (kernel (x - z)).re := by
  have h := congrArg Complex.re (lapGreen_centre_convolution f x)
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero] at h
  rw [scaledGreen, h]

variable {ι : Type} [Countable ι]

def seriesSource (k : ι → Wave) (c : ι → ℂ) (t : ThreeTorus) : ℝ :=
  ∑' i, (c i * mFourier (k i) t).re

theorem series_bound (k : Wave) (c : ℂ) (t : ThreeTorus) :
    |(c * mFourier k t).re| ≤ ‖c‖ := by
  obtain ⟨y, rfl⟩ := project_open.surjective t
  rw [mFourier_project]
  exact tone_bound _ _ _

omit [Countable ι] in
theorem series_hasSum (k : ι → Wave) (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖))
    (t : ThreeTorus) :
    HasSum (fun i => (c i * mFourier (k i) t).re) (seriesSource k c t) := by
  exact (hc.of_norm_bounded fun i => by rw [Real.norm_eq_abs]; exact series_bound _ _ _).hasSum

theorem series_integral (k : ι → Wave) (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖))
    (g : ThreeTorus → ℝ) (hg : Integrable g torusMeasure)
    (σ : ThreeTorus → ThreeTorus) (hσ : Continuous σ) :
    HasSum (fun i => ∫ t, g t * (c i * mFourier (k i) (σ t)).re ∂torusMeasure)
      (∫ t, g t * seriesSource k c (σ t) ∂torusMeasure) := by
  let F (i : ι) (t : ThreeTorus) := g t * (c i * mFourier (k i) (σ t)).re
  let B (i : ι) (t : ThreeTorus) := ‖c i‖ * ‖g t‖
  refine hasSum_integral_of_dominated_convergence (F := F)
    (f := fun t => g t * seriesSource k c (σ t)) B ?_ ?_ ?_ ?_ ?_
  · intro i
    exact hg.aestronglyMeasurable.mul
      (Complex.continuous_re.comp (continuous_const.mul
        ((mFourier (k i)).continuous.comp hσ))).aestronglyMeasurable
  · intro i
    refine Eventually.of_forall fun t => ?_
    unfold F B
    rw [norm_mul, mul_comm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (series_bound _ _ _) (norm_nonneg _)
  · exact Eventually.of_forall fun t => hc.mul_right ‖g t‖
  · simp only [B, tsum_mul_right]
    exact hg.norm.const_mul _
  · exact Eventually.of_forall fun t => (series_hasSum k c hc (σ t)).mul_left (g t)

theorem potential_hasSum (k : ι → Wave) (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖))
    (y : Coord) :
    HasSum (fun i => freeCoeff (k i) * tone (k i) (c i) y)
      (periodicPotential (seriesSource k c) y) := by
  have hg : Integrable (fun t => (periodicGreen t).re) torusMeasure :=
    ((Lp.memLp periodicGreen).integrable (by norm_num)).re
  have h := series_integral k c hc _ hg (fun t => project y - t) (by fun_prop)
  refine h.congr_fun fun i => ?_
  have he (t : ThreeTorus) : (c i * mFourier (k i) (project y - t)).re =
      torusTone (k i) (c i * phase (k i) y) t := by
    simpa only [torusSource, translateAmp, Fintype.sum_unique] using
      torusSource_shift (fun _ : Unit => k i) (fun _ => c i) y t
  simp_rw [he, ← kernel_moment periodicGreen periodicGreen_real, periodicGreen_coeff]
  rw [mul_comm _ (freeCoeff (k i) : ℂ), Complex.re_ofReal_mul]
  rfl

omit [Countable ι] in
theorem series_grid_hasSum (N : ℕ) (k : ι → Wave) (c : ι → ℂ)
    (hc : Summable (fun i => ‖c i‖)) (x : Grid N) :
    HasSum (fun i => tone (k i) (c i) (node N x)) (sampleField N (seriesSource k c) x) := by
  simpa only [tone, sampleField, mFourier_project] using series_hasSum k c hc (project (node N x))

omit [Countable ι] in
theorem grid_solution_hasSum (N : ℕ) (k : ι → Wave) (c : ι → ℂ)
    (hc : Summable (fun i => ‖c i‖)) (x : Grid N) :
    HasSum (fun i => (gridEigen N (k i))⁻¹ * tone (k i) (c i) (node N x))
      (scaledGreen (spacing N) (centre (sampleField N (seriesSource k c))) x) := by
  rw [scaledGreen_centre_sum]
  have h := (hasSum_sum (s := Finset.univ) fun z _ =>
    (series_grid_hasSum N k c hc z).mul_right (kernel (x - z)).re).mul_left (spacing N ^ 2)
  refine h.congr_fun fun i => ?_
  have he := scaledGreen_sample_centre N (fun _ : Unit => k i) (fun _ => c i) x
  rw [scaledGreen_centre_sum] at he
  simpa only [sample, source, interpolant, packet, Fintype.sum_unique, one_mul] using he.symm

def seriesRate (k : ι → Wave) (c : ι → ℂ) : ℝ :=
  nyquistConstant * (∑' i, ‖c i‖) + (∑' i, eigen (k i) * ‖c i‖) / 64

/-- Dwa warunki na amplitudy, bez przesłanki o zbieżności aproksymacji.
Ocena jest ważna na każdej siatce, także przed rozdzieleniem modów. -/
theorem series_rates (N : ℕ) (k : ι → Wave) (c : ι → ℂ)
    (hc : Summable (fun i => ‖c i‖)) (hk : Summable (fun i => eigen (k i) * ‖c i‖))
    (x : Grid N) :
    |scaledGreen (spacing N) (centre (sampleField N (seriesSource k c))) x -
        periodicPotential (seriesSource k c) (node N x)| ≤ spacing N ^ 2 * seriesRate k c := by
  have he := (grid_solution_hasSum N k c hc x).sub (potential_hasSum k c hc (node N x))
  have hr := ((hc.hasSum.mul_left nyquistConstant).add
    (hk.hasSum.div_const 64)).mul_left (spacing N ^ 2)
  have h (i : ι) :
      |(gridEigen N (k i))⁻¹ * tone (k i) (c i) (node N x) -
        freeCoeff (k i) * tone (k i) (c i) (node N x)| ≤
        spacing N ^ 2 * (nyquistConstant * ‖c i‖ + eigen (k i) * ‖c i‖ / 64) := by
    rw [← sub_mul, abs_mul]
    have hg := gap_all N (k i)
    exact (mul_le_mul hg (tone_bound _ _ _) (abs_nonneg _) ((abs_nonneg _).trans hg)).trans_eq
      (by ring)
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hr.neg he,
    hasSum_le (fun i => (abs_le.mp (h i)).2) he hr⟩

def normalizedGap (N : ℕ) (l : Wave) : ℝ :=
  ((gridEigen N l)⁻¹ - freeCoeff l) / spacing N ^ 2 - bias l

theorem normalizedGap_limit (l : Wave) :
    Tendsto (fun N => normalizedGap N l) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_resolved (fun _ : Unit => l),
    (spacing_sq_limit (Real.pi ^ 2 / 576 * eigen l)).eventually
      (gt_mem_nhds hε)] with N hN hrate
  have he : |(gridEigen N l)⁻¹ - (eigen l)⁻¹ - spacing N ^ 2 * bias l| ≤
      Real.pi ^ 2 / 576 * eigen l * spacing N ^ 4 :=
    (inverse_symbol (hN ())).2.2.trans_eq (by ring)
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (normalized_remainder (spacing_pos N) he) hrate

theorem normalizedGap_bound (N : ℕ) (l : Wave) :
    |normalizedGap N l| ≤ nyquistConstant + 1 / 12 + eigen l / 64 := by
  rw [normalizedGap]
  refine (abs_sub _ _).trans ?_
  have h : |((gridEigen N l)⁻¹ - freeCoeff l) / spacing N ^ 2| ≤
      nyquistConstant + eigen l / 64 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (spacing N)),
      div_le_iff₀ (pow_pos (spacing_pos N) _), mul_comm]
    exact gap_all N l
  exact (add_le_add h (bias_abs _)).trans_eq (by ring)

def seriesCorrection (k : ι → Wave) (c : ι → ℂ) (y : Coord) : ℝ :=
  ∑' i, bias (k i) * tone (k i) (c i) y

/-- Również przy nieskończonym widmie kontrolowanym drugim momentem
znormalizowany błąd zbiega jednostajnie po węzłach do tej samej poprawki. -/
theorem series_sharp (k : ι → Wave) (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖))
    (hk : Summable (fun i => eigen (k i) * ‖c i‖)) :
    ∀ ε > (0 : ℝ), ∀ᶠ N in atTop, ∀ x : Grid N,
      |(scaledGreen (spacing N) (centre (sampleField N (seriesSource k c))) x -
        periodicPotential (seriesSource k c) (node N x)) / spacing N ^ 2 -
          seriesCorrection k c (node N x)| < ε := by
  let a (N : ℕ) (i : ι) := |normalizedGap N (k i)| * ‖c i‖
  let b (i : ι) := (nyquistConstant + 1 / 12) * ‖c i‖ + eigen (k i) * ‖c i‖ / 64
  have hb : Summable b := (hc.mul_left _).add (hk.div_const _)
  have ha (N : ℕ) (i : ι) : ‖a N i‖ ≤ b i := by
    have hn : 0 ≤ a N i := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_right (normalizedGap_bound N (k i)) (norm_nonneg (c i))).trans_eq
      (by unfold b; ring)
  have ht : Tendsto (fun N => ∑' i, a N i) atTop (𝓝 0) := by
    have hl (i : ι) : Tendsto (fun N => a N i) atTop (𝓝 0) := by
      simpa only [a, abs_zero, zero_mul] using (normalizedGap_limit (k i)).abs.mul_const ‖c i‖
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (f := a)
      (g := fun _ => 0) hb hl (Eventually.of_forall ha)
  have hs (y : Coord) : HasSum (fun i => bias (k i) * tone (k i) (c i) y)
      (seriesCorrection k c y) := by
    refine Summable.hasSum ((hc.mul_left (1 / 12 : ℝ)).of_norm_bounded fun i => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bias_abs _) (tone_bound _ _ _) (abs_nonneg _) (by norm_num)
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with N hN x
  have he := (((grid_solution_hasSum N k c hc x).sub
    (potential_hasSum k c hc (node N x))).div_const (spacing N ^ 2)).sub (hs (node N x))
  have hr := (hb.of_norm_bounded (ha N)).hasSum
  have hh (i : ι) :
      |((gridEigen N (k i))⁻¹ * tone (k i) (c i) (node N x) -
        freeCoeff (k i) * tone (k i) (c i) (node N x)) / spacing N ^ 2 -
        bias (k i) * tone (k i) (c i) (node N x)| ≤ a N i := by
    rw [← sub_mul, mul_div_right_comm, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (tone_bound _ _ _) (abs_nonneg _)
  refine lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) hN
  · exact hasSum_le (fun i => (abs_le.mp (hh i)).1) hr.neg he
  · exact hasSum_le (fun i => (abs_le.mp (hh i)).2) he hr

end SeedCore.V5.B8Green

end
