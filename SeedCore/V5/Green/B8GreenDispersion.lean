import SeedCore.V5.Green.B8GreenEstimates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.Inv
import SeedCore.V5.Green.B8GreenKernel

/-! # B8.1. Najlepsza stała jednostajna na paśmie Nyquista

W jednym wymiarze różnica odwrotności rośnie wraz z modułem kąta.
Dowód korzysta z nierówności sin³ t ≥ t³ cos t dla 0 ≤ t ≤ π/2,
którą wyprowadzamy przy użyciu pochodnych.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open Filter Topology

def nyquistConstant : ℝ := 1 / 4 - (Real.pi ^ 2)⁻¹

theorem nyquistConstant_pos : 0 < nyquistConstant := by
  have hp := Real.sin_lt Real.pi_div_two_pos
  rw [Real.sin_pi_div_two] at hp
  have hs : (4 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_pos]
  rw [nyquistConstant, one_div, sub_pos]
  exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr hs

private def auxTrig (x : ℝ) : ℝ :=
  x * (Real.sin x ^ 2 + 3 * Real.cos x ^ 2) - 3 * Real.sin x * Real.cos x

private theorem auxTrig_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ auxTrig x := by
  have hd (t : ℝ) : deriv auxTrig t =
      4 * Real.sin t * (Real.sin t - t * Real.cos t) := by
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have h := ((hasDerivAt_id' t).mul ((hs.fun_pow 2).add ((hc.fun_pow 2).const_mul 3))).sub
      ((hs.const_mul 3).mul hc)
    refine h.deriv.trans ?_
    norm_num
    ring
  have hm : MonotoneOn auxTrig (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold auxTrig; fun_prop)
      (by unfold auxTrig; fun_prop)
    intro t ht
    rw [interior_Icc] at ht
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hc := Real.cos_le_sinc (show |t| < Real.pi / 2 by
      rw [abs_of_pos ht.1]; exact ht.2)
    rw [Real.sinc_of_ne_zero ht.1.ne', le_div_iff₀ ht.1, mul_comm] at hc
    rw [hd]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hc)
  have he : auxTrig 0 = 0 := by simp [auxTrig]
  exact he.symm.trans_le (hm ⟨le_rfl, Real.pi_div_two_pos.le⟩ hx hx.1)

private def sincRatio (x : ℝ) := Real.cos x / Real.sinc x ^ 3

private theorem sincRatio_deriv {x : ℝ} (hx : 0 < x) (hs : 0 < Real.sin x) :
    HasDerivAt sincRatio (-(x ^ 2 * auxTrig x) / Real.sin x ^ 4) x := by
  have hd := ((((hasDerivAt_id' x).fun_pow 3).mul (Real.hasDerivAt_cos x)).fun_div
    ((Real.hasDerivAt_sin x).fun_pow 3) (pow_ne_zero _ hs.ne'))
  have he : sincRatio =ᶠ[𝓝 x] fun t => t ^ 3 * Real.cos t / Real.sin t ^ 3 := by
    filter_upwards [eventually_ne_nhds hx.ne'] with t ht
    rw [sincRatio, Real.sinc_of_ne_zero ht, div_pow, div_div_eq_mul_div, mul_comm]
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  unfold auxTrig
  norm_num
  field_simp
  ring

theorem sin_cube_ge {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ Real.pi / 2) :
    x ^ 3 * Real.cos x ≤ Real.sin x ^ 3 := by
  have hp {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 < Real.sinc t := by
    apply Real.sinc_pos
    rw [abs_of_nonneg ht.1]
    linarith [ht.2, Real.pi_pos]
  have hm : AntitoneOn sincRatio (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun t => -(t ^ 2 * auxTrig t) / Real.sin t ^ 4)
      (Real.continuous_cos.continuousOn.div (Real.continuous_sinc.pow 3).continuousOn
        (fun _ ht => pow_ne_zero _ (hp ht).ne')) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (sincRatio_deriv ht.1
        (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))).hasDerivWithinAt
    · intro t ht
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (auxTrig_nonneg (interior_subset ht))))
        (by positivity)
  have hg := hm ⟨le_rfl, Real.pi_div_two_pos.le⟩ ⟨hx, hb⟩ hx
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hs := hp ⟨hx.le, hb⟩
  rw [sincRatio, sincRatio, Real.cos_zero, Real.sinc_zero, one_pow, div_one,
    div_le_iff₀ (pow_pos hs _), one_mul, Real.sinc_of_ne_zero hx.ne', div_pow,
    le_div_iff₀ (pow_pos hx _)] at hg
  rw [mul_comm]
  exact hg

private def invGap (t : ℝ) : ℝ := ((2 * Real.sin t) ^ 2)⁻¹ - ((2 * t) ^ 2)⁻¹

private theorem invGap_deriv {x : ℝ} (hx : 0 < x) (hs : 0 < Real.sin x) :
    HasDerivAt invGap ((Real.sin x ^ 3 - x ^ 3 * Real.cos x) /
      (2 * Real.sin x ^ 3 * x ^ 3)) x := by
  have hd := ((((Real.hasDerivAt_sin x).const_mul 2).fun_pow 2).inv
    (by positivity)).sub ((((hasDerivAt_id' x).const_mul 2).fun_pow 2).inv (by positivity))
  refine hd.congr_deriv ?_
  norm_num
  field_simp
  ring

private theorem invGap_mono : MonotoneOn invGap (Set.Ioc (0 : ℝ) (Real.pi / 2)) := by
  have hs {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (f' := fun t => (Real.sin t ^ 3 - t ^ 3 * Real.cos t) / (2 * Real.sin t ^ 3 * t ^ 3))
    (fun x hx => (invGap_deriv hx.1 (hs hx)).continuousAt.continuousWithinAt) ?_ ?_
  · intro t ht
    have hh := interior_subset ht
    exact (invGap_deriv hh.1 (hs hh)).hasDerivWithinAt
  · intro t ht
    have hh := interior_subset ht
    exact div_nonneg (sub_nonneg.mpr (sin_cube_ge hh.1.le hh.2))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hs hh).le _)) (pow_nonneg hh.1.le _))

/-- Jednowymiarowa nierówność w postaci bez dzielenia, również w zerze. -/
theorem nyquist_axis (x : ℝ) (hx : |x| ≤ Real.pi) :
    x ^ 2 - (2 * Real.sin (x / 2)) ^ 2 ≤
      nyquistConstant * (2 * Real.sin (x / 2)) ^ 2 * x ^ 2 := by
  wlog hn : 0 ≤ x
  · have hh := this (-x) (by rwa [abs_neg]) (neg_nonneg.mpr (le_of_not_ge hn))
    simpa only [neg_div, Real.sin_neg, mul_neg, neg_sq] using hh
  rcases hn.eq_or_lt with rfl | hn
  · simp
  rw [abs_of_pos hn] at hx
  have hp : x / 2 ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [Real.pi_pos])
  have hg := invGap_mono hp ⟨Real.pi_div_two_pos, le_rfl⟩ hp.2
  have he : invGap (Real.pi / 2) = nyquistConstant := by
    rw [invGap, Real.sin_pi_div_two, mul_one, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
      nyquistConstant]
    norm_num
  rw [he, invGap, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hg
  have hi : ((2 * Real.sin (x / 2)) ^ 2)⁻¹ - (x ^ 2)⁻¹ =
      (x ^ 2 - (2 * Real.sin (x / 2)) ^ 2) / ((2 * Real.sin (x / 2)) ^ 2 * x ^ 2) := by
    field_simp
  rw [hi, div_le_iff₀ (by positivity)] at hg
  rw [mul_assoc nyquistConstant]
  exact hg

theorem nyquist_vector (v : Fin 3 → ℝ) (hv : ∀ a, |v a| ≤ Real.pi) :
    (∑ a, v a ^ 2) - (∑ a, (2 * Real.sin (v a / 2)) ^ 2) ≤
      nyquistConstant * (∑ a, (2 * Real.sin (v a / 2)) ^ 2) * (∑ a, v a ^ 2) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum _ _ nyquistConstant, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => (nyquist_axis _ (hv a)).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun b => v b ^ 2)
    (fun _ _ => sq_nonneg _) ha) (mul_nonneg nyquistConstant_pos.le (sq_nonneg _))

end SeedCore.V5.B8Green

end

/-! # B8.1. Ostry wyraz główny błędu i jednostajne oszacowania na paśmie Nyquista -/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell

open SeedCore.L5_DiracMaxwellPhysics
open Filter Topology

/-- Dopuszczamy równość na obu końcach pasma. -/
def Resolved (N : ℕ) (k : Wave) : Prop := ∀ a, 2 * (k a).natAbs ≤ N + 1

def bandwidth {ι : Type} [Fintype ι] (k : ι → Wave) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun a => (k i a).natAbs

theorem resolved_of_bandwidth {ι : Type} [Fintype ι] (k : ι → Wave) (N : ℕ)
    (h : 2 * bandwidth k ≤ N + 1) (i : ι) : Resolved N (k i) := by
  intro a
  refine le_trans (Nat.mul_le_mul_left 2 ?_) h
  exact le_trans (Finset.le_sup (f := fun b => (k i b).natAbs) (Finset.mem_univ a))
    (Finset.le_sup (f := fun j => Finset.univ.sup fun b => (k j b).natAbs) (Finset.mem_univ i))

theorem eventually_resolved {ι : Type} [Fintype ι] (k : ι → Wave) :
    ∀ᶠ N in atTop, ∀ i, Resolved N (k i) :=
  (eventually_ge_atTop (2 * bandwidth k)).mono fun N h =>
    resolved_of_bandwidth k N (h.trans (Nat.le_succ N))

theorem resolved_angle {N : ℕ} {k : Wave} (h : Resolved N k) (a : Fin 3) :
    |waveNum (n := cube (N + 1)) k a| ≤ Real.pi := by
  have hp := Real.pi_pos
  have hc : ((2 * (k a).natAbs : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (h a)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs, Nat.cast_add, Nat.cast_one] at hc
  rw [waveNum_eq, abs_mul, abs_of_pos (spacing_pos N), momentum, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), spacing]
  calc
    _ = Real.pi * (2 * |(k a : ℝ)|) / (N + 1 : ℝ) := by ring
    _ ≤ Real.pi := (div_le_iff₀ (by positivity : 0 < (N : ℝ) + 1)).mpr
      (mul_le_mul_of_nonneg_left hc hp.le)

def quartic (k : Wave) : ℝ := (∑ a, momentum k a ^ 4) / 12
def sixth (k : Wave) : ℝ := (∑ a, momentum k a ^ 6) / 360

/-- Współczynnik h² w błędzie odwrotności. -/
def bias (k : Wave) : ℝ := quartic k / eigen k ^ 2

theorem quartic_bounds (k : Wave) :
    eigen k ^ 2 / 36 ≤ quartic k ∧ quartic k ≤ eigen k ^ 2 / 12 := by
  simp only [quartic, eigen, radiusSq, Fin.sum_univ_three]
  generalize momentum k 0 = a, momentum k 1 = b, momentum k 2 = c
  constructor
  · linarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - c ^ 2)]
  · linarith [sq_nonneg (a * b), sq_nonneg (b * c), sq_nonneg (a * c)]

theorem sixth_bound (k : Wave) : sixth k ≤ eigen k ^ 3 / 360 := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 360)
  rw [show eigen k ^ 3 = (∑ a, momentum k a ^ 2) * eigen k ^ 2 by
    unfold eigen radiusSq; ring, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have h : momentum k a ^ 2 ≤ eigen k :=
    Finset.single_le_sum (f := fun b => momentum k b ^ 2) (fun _ _ => sq_nonneg _) ha
  rw [show momentum k a ^ 6 = momentum k a ^ 2 * (momentum k a ^ 2) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h _) (sq_nonneg _)

theorem bias_bounds {k : Wave} (hk : k ≠ 0) : 1 / 36 ≤ bias k ∧ bias k ≤ 1 / 12 := by
  have h := pow_pos (eigen_pos hk) 2
  rw [bias, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith [(quartic_bounds k).1, (quartic_bounds k).2]

theorem angle_radius (N : ℕ) (k : Wave) :
    radiusSq (waveNum (n := cube (N + 1)) k) = spacing N ^ 2 * eigen k := by
  simp only [radiusSq, eigen, waveNum_eq, mul_pow, Finset.mul_sum]

theorem raw_coercive {N : ℕ} {k : Wave} (h : Resolved N k) :
    spacing N ^ 2 * eigen k ≤ Real.pi ^ 2 / 4 * symbolSq (residue N k) := by
  rw [← angle_radius, residue, symbolSq_modeOf, waveDispersionSq3D, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => one_axis_coercive _ (resolved_angle h a)

theorem scaled_coercive {N : ℕ} {k : Wave} (h : Resolved N k) :
    eigen k ≤ Real.pi ^ 2 / 4 * gridEigen N k := by
  rw [gridEigen, scaledSymbol, ← mul_div_assoc, le_div_iff₀ (pow_pos (spacing_pos N) _), mul_comm]
  exact raw_coercive h

theorem scaled_upper (N : ℕ) (k : Wave) : 0 ≤ eigen k - gridEigen N k := by
  have he := (directional_error _ _ (waveNum_represents (n := cube (N + 1)) k)).1
  rw [angle_radius] at he
  rw [sub_nonneg, gridEigen, scaledSymbol, div_le_iff₀ (pow_pos (spacing_pos N) _), mul_comm]
  exact sub_nonneg.mp he

theorem resolved_nonzero {N : ℕ} {k : Wave} (h : Resolved N k) (hk : k ≠ 0) :
    residue N k ≠ 0 := by
  intro he
  have hb := scaled_coercive h
  rw [gridEigen, he, scaledSymbol, symbol_zero, zero_div, mul_zero] at hb
  exact (eigen_pos hk).not_ge hb

theorem resolved_iff_zero {N : ℕ} {k : Wave} (h : Resolved N k) :
    residue N k = 0 ↔ k = 0 :=
  ⟨fun h₀ => Classical.byContradiction fun hk => resolved_nonzero h hk h₀,
   fun e => by rw [e, residue_zero]⟩

/-- Dwustronny rozwój symbolu nieskalowanego. -/
theorem raw_remainder (N : ℕ) (k : Wave) :
    0 ≤ symbolSq (residue N k) - spacing N ^ 2 * eigen k + spacing N ^ 4 * quartic k ∧
    symbolSq (residue N k) - spacing N ^ 2 * eigen k + spacing N ^ 4 * quartic k ≤
      spacing N ^ 6 * sixth k := by
  let v := waveNum (n := cube (N + 1)) k
  have h₄ : spacing N ^ 4 * quartic k = ∑ a, v a ^ 4 / 12 := by
    simp only [v, waveNum_eq, quartic, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  have h₆ : spacing N ^ 6 * sixth k = ∑ a, v a ^ 6 / 360 := by
    simp only [v, waveNum_eq, sixth, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  rw [h₄, h₆, ← angle_radius, radiusSq, residue, symbolSq_modeOf, waveDispersionSq3D,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_nonneg fun a _ => (one_axis_remainder (v a)).1,
    Finset.sum_le_sum fun a _ => (one_axis_remainder (v a)).2⟩

theorem scaled_remainder (N : ℕ) (k : Wave) :
    0 ≤ gridEigen N k - eigen k + spacing N ^ 2 * quartic k ∧
    gridEigen N k - eigen k + spacing N ^ 2 * quartic k ≤
      (spacing N ^ 2) ^ 2 * eigen k ^ 3 / 360 := by
  have hs := spacing_pos N
  have he : gridEigen N k - eigen k + spacing N ^ 2 * quartic k =
      (symbolSq (residue N k) - spacing N ^ 2 * eigen k + spacing N ^ 4 * quartic k) /
        spacing N ^ 2 := by
    unfold gridEigen scaledSymbol
    field_simp
  rw [he]
  refine ⟨div_nonneg (raw_remainder N k).1 (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < spacing N ^ 2)]
  calc
    _ ≤ spacing N ^ 6 * sixth k := (raw_remainder N k).2
    _ ≤ spacing N ^ 6 * (eigen k ^ 3 / 360) :=
      mul_le_mul_of_nonneg_left (sixth_bound k) (by positivity)
    _ = _ := by ring

/-- Oszacowanie jednostajne względem częstotliwości w paśmie i jawna
reszta po odjęciu ostrego współczynnika. Mod zerowy daje obie strony 0
w rozwinięciu z resztą. -/
theorem inverse_symbol {N : ℕ} {k : Wave} (h : Resolved N k) :
    0 ≤ (gridEigen N k)⁻¹ - (eigen k)⁻¹ ∧
    (gridEigen N k)⁻¹ - (eigen k)⁻¹ ≤ Real.pi ^ 2 / 48 * spacing N ^ 2 ∧
    |(gridEigen N k)⁻¹ - (eigen k)⁻¹ - spacing N ^ 2 * bias k| ≤
      Real.pi ^ 2 / 576 * (spacing N ^ 2) ^ 2 * eigen k := by
  by_cases hk : k = 0
  · rw [hk, gridEigen_zero, eigen_zero, bias, eigen_zero]
    simp
    positivity
  have hb := (quartic_bounds k).1
  exact reciprocal_estimate ((gridEigen_pos_iff _ _).mpr (resolved_nonzero h hk))
    (eigen_pos hk) (pow_pos (spacing_pos N) _) (scaled_coercive h) (scaled_upper _ _)
    ((by positivity : 0 ≤ eigen k ^ 2 / 36).trans hb) (quartic_bounds k).2
    (scaled_remainder _ _).1 (scaled_remainder _ _).2

/-- Najlepszy wspólny współczynnik h² w pełnym paśmie Nyquista. -/
theorem inverse_symbol_optimal {N : ℕ} {k : Wave} (h : Resolved N k) :
    |(gridEigen N k)⁻¹ - (eigen k)⁻¹| ≤ nyquistConstant * spacing N ^ 2 := by
  rw [abs_of_nonneg (inverse_symbol h).1]
  by_cases hk : k = 0
  · rw [hk, gridEigen_zero, eigen_zero, sub_self]
    exact mul_nonneg nyquistConstant_pos.le (sq_nonneg _)
  have he := eigen_pos hk
  have hs := symbolSq_pos _ (resolved_nonzero h hk)
  have hr : spacing N ^ 2 * eigen k - symbolSq (residue N k) ≤
      nyquistConstant * symbolSq (residue N k) * (spacing N ^ 2 * eigen k) := by
    rw [← angle_radius, residue, symbolSq_modeOf, waveDispersionSq3D, radiusSq]
    exact nyquist_vector _ (resolved_angle h)
  rw [gridEigen, scaledSymbol, inv_div]
  have hid : spacing N ^ 2 / symbolSq (residue N k) - (eigen k)⁻¹ =
      (spacing N ^ 2 * eigen k - symbolSq (residue N k)) /
        (symbolSq (residue N k) * eigen k) := by
    field_simp
  rw [hid, div_le_iff₀ (mul_pos hs he)]
  exact hr.trans_eq (by ring)

end SeedCore.V5.B8Green

end
