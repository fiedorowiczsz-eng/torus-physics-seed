import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import SeedCore.L6_FourierSymbols
import SeedCore.L5_DiscreteIntegrator

/-! # Stabilność propagatora pojedynczego modu

Wykładnicza w algebrze operatorów ograniczonych. Oszacowanie przez
interpolację Duhamela nie wymaga przemienności generatorów, znaku ich
widma, ortogonalności ani diagonalizacji. Jest wspólne dla obu sektorów,
obejmuje w szczególności mody zerowe i podłużne Maxwella.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open NormedSpace

section Algebra
variable {B : Type} [NormedRing B] [NormOneClass B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem exp_bound (x : B) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) x).norm_le_of_bounded
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖) fun n => ?_
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

omit [NormOneClass B] in
theorem exp_segment (A B' : B) (s : ℝ) :
    HasDerivAt (fun v : ℝ => exp ((1-v) • A) * exp (v • B'))
      (exp ((1-s) • A) * (B'-A) * exp (s • B')) s := by
  have ha := (hasDerivAt_exp_smul_const A (1-s)).scomp s
    ((hasDerivAt_id' s).const_sub 1)
  have hb := hasDerivAt_exp_smul_const' B' s
  have hf := ha.mul hb
  simp only [Function.comp_def, neg_smul, one_smul, neg_mul, mul_neg, mul_add, add_mul, mul_assoc,
    sub_eq_neg_add, Pi.mul_def] at hf ⊢
  exact hf

theorem exp_difference (A B' : B) :
    ‖exp A - exp B'‖ ≤ Real.exp (‖A‖ + ‖B'‖) * ‖A - B'‖ := by
  have hf := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => exp ((1-s) • A) * exp (s • B'))
    (f' := fun s : ℝ => exp ((1-s) • A) * (B'-A) * exp (s • B'))
    (C := Real.exp (‖A‖ + ‖B'‖) * ‖A - B'‖)
    (fun s _ => (exp_segment A B' s).hasDerivWithinAt)
  rw [norm_sub_rev (exp A)]
  apply le_trans _ (hf ?_)
  · simp
  intro s hs
  have ha : ‖exp ((1-s) • A)‖ ≤ Real.exp ‖A‖ := by
    refine (exp_bound _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1)
  have hb : ‖exp (s • B')‖ ≤ Real.exp ‖B'‖ := by
    refine (exp_bound _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
  rw [Real.exp_add, mul_right_comm, norm_sub_rev A]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    hb (norm_nonneg _) (by positivity))

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def flow (G : E →L[ℂ] E) (t : ℝ) (u : E) : E := exp (t • G) u

omit [CompleteSpace E] in
@[simp]
theorem flow_zero (G : E →L[ℂ] E) (u : E) : flow G 0 u = u := by
  simp [flow]

theorem flow_deriv (G : E →L[ℂ] E) (t : ℝ) (u : E) :
    HasDerivAt (fun s => flow G s u) (G (flow G t u)) t := by
  let L := (ContinuousLinearMap.apply ℂ E u).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' G t)

theorem flow_continuous (G : E →L[ℂ] E) (u : E) :
    Continuous (fun t => flow G t u) :=
  continuous_iff_continuousAt.mpr fun t => (flow_deriv G t u).continuousAt

theorem flow_add (G : E →L[ℂ] E) (t s : ℝ) (u : E) :
    flow G (t+s) u = flow G t (flow G s u) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℂ] E)
  have h : Commute (t • G) (s • G) := ((Commute.refl G).smul_left t).smul_right s
  rw [flow, add_smul, exp_add_of_commute h]
  rfl

variable [Nontrivial E]

theorem flow_size (G : E →L[ℂ] E) (u : E) {t T : ℝ} (ht : |t| ≤ T) :
    ‖flow G t u‖ ≤ Real.exp (T * ‖G‖) * ‖u‖ := by
  refine ((exp (t • G)).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    ((exp_bound _).trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

def stability (T g C b D : ℝ) : ℝ :=
  Real.exp (T * (g + C)) * D + Real.exp (T * (2 * g + C)) * T * C * b

theorem flow_stability (G H : E →L[ℂ] E) (u v : E)
    {t T C D δ : ℝ} (ht : |t| ≤ T) (hc : 0 ≤ C)
    (h1 : δ ≤ 1) (hop : ‖H - G‖ ≤ C * δ) (hu : ‖v - u‖ ≤ D * δ) :
    ‖flow H t v - flow G t u‖ ≤ stability T ‖G‖ C ‖u‖ D * δ := by
  have hT := (abs_nonneg t).trans ht
  have hH : ‖H‖ ≤ ‖G‖ + C := by
    have := norm_le_norm_sub_add H G
    linarith [hop.trans (mul_le_of_le_one_right hc h1)]
  have he : ‖exp (t • H) - exp (t • G)‖ ≤
      Real.exp (T * (2 * ‖G‖ + C)) * (T * (C * δ)) := by
    refine (exp_difference _ _).trans (mul_le_mul (Real.exp_le_exp.mpr ?_) ?_
      (norm_nonneg _) (Real.exp_pos _).le)
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, ← mul_add]
      exact mul_le_mul ht (by linarith) (by positivity) hT
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht hop (norm_nonneg _) hT
  calc
    _ ≤ ‖flow H t v - flow H t u‖ + ‖flow H t u - flow G t u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖flow H t (v - u)‖ + ‖(exp (t • H) - exp (t • G)) u‖ := by
      simp only [flow, map_sub, sub_apply]
    _ ≤ Real.exp (T * (‖G‖ + C)) * (D * δ) +
        Real.exp (T * (2 * ‖G‖ + C)) * (T * (C * δ)) * ‖u‖ := by
      exact add_le_add ((flow_size _ _ ht).trans (mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH hT)) hu
        (norm_nonneg _) (Real.exp_pos _).le))
        (((exp (t • H) - exp (t • G)).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
    _ = _ := by unfold stability; ring

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Znaki i próbkowanie na torusie
Lewa współrzędna węzła i środek łącza są różnymi punktami.
Średnia dwóch sąsiednich odczytów składowej a jest wycentrowana w x.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge (rot_eq_exp)
open SeedCore.L4_DiracWilsonConservation (hasDerivAt_rot)
open Filter Topology

theorem hle (N : ℕ) : meshH N ≤ 1 := by
  unfold meshH
  exact div_le_self (by norm_num) (by simp)

theorem hlim : Tendsto meshH atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem norm_rot_one (s : ℝ) : ‖rot s‖ = 1 := by
  nlinarith [rot_norm_sq_eq_one s, norm_nonneg (rot s)]

theorem phase_norm (k : K) (y : Y) : ‖phase k y‖ = 1 := norm_rot_one _

theorem phase_shift (k : K) (y : Y) (a : Fin 3) (s : ℝ) :
    phase k (Function.update y a s) = rot (freq k a * (s-y a)) * phase k y := by
  unfold phase
  rw [← rot_add]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), Function.update_self,
    ← Finset.sum_erase_add _ (fun b => freq k b * y b) (Finset.mem_univ a)]
  have he : (∑ b ∈ Finset.univ.erase a, freq k b * Function.update y a s b) =
      ∑ b ∈ Finset.univ.erase a, freq k b * y b :=
    Finset.sum_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
  rw [he]
  ring

theorem phase_period (k : K) (y : Y) (a : Fin 3) :
    phase k (Function.update y a (y a + 1)) = phase k y := by
  have he : rot (freq k a) = 1 := by
    rw [rot_eq_exp, freq]
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I (k a) using 2
    ring
  rw [phase_shift, add_sub_cancel_left, mul_one, he, one_mul]

theorem phase_mid (N : ℕ) (k : K) (a : Fin 3) (y : Y) :
    phase k (mid N a y) = rot (angle N k a / 2) * phase k y := by
  rw [mid, phase_shift, add_sub_cancel_left, ← mul_div_assoc, mul_comm (freq k a)]
  rfl

theorem phase_deriv (k : K) (y : Y) (a : Fin 3) :
    HasDerivAt (fun s => phase k (Function.update y a s))
      (Complex.I * (freq k a : ℂ) * phase k y) (y a) := by
  simp_rw [phase_shift]
  have h := (hasDerivAt_rot (freq k a * (y a - y a))).scomp (y a)
    ((((hasDerivAt_id' (y a)).sub_const (y a))).const_mul (freq k a))
  refine (h.mul_const _).congr_deriv ?_
  simp only [sub_self, mul_zero, SeedCore.Bridges.Book_LekcjaModulo_CircleBridge.rot_zero,
    Complex.real_smul, mul_one]
  ring

theorem phase_continuous (k : K) : Continuous (phase k) := by
  have hr : Continuous rot :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_rot s).continuousAt
  exact hr.comp (continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a))

theorem sample_angle (N : ℕ) (k : K) (a : Fin 3) (x : X N) :
    rot (freq k a * physCoord N x a) = modePhase k a x := by
  have he : ZMod.finEquiv (uniformDims N a) (x a) =
      ((x a).val : ZMod (uniformDims N a)) := by
    have := (ZMod.natCast_zmod_val (ZMod.finEquiv (uniformDims N a) (x a))).symm
    exact this
  unfold modePhase
  rw [he, ← Int.cast_natCast, ← Int.cast_mul, SeedAlternatives.sampled_rotation]
  congr 1
  simp only [physCoord, meshH, freq, uniformDims, Int.cast_mul, Int.cast_natCast,
    Nat.cast_add, Nat.cast_one]
  ring

theorem sample_phase (N : ℕ) (k : K) (x : X N) :
    phase k (physCoord N x) = planeWave k x := by
  unfold phase planeWave
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.prod_empty, add_zero, mul_one, rot_add, sample_angle]

theorem wave_preceding (N : ℕ) (k : K) (a : Fin 3) (x : X N) :
    planeWave k (before a x) = rot (-angle N k a) * planeWave k x := by
  have hs (y : X N) : planeWave k y =
      modePhase k a y * ∏ b ∈ Finset.univ.erase a, modePhase k b y :=
    (Finset.mul_prod_erase _ (fun b => modePhase k b y) (Finset.mem_univ a)).symm
  have ht (y : X N) : planeWave k (after a y) = rot (angle N k a) * planeWave k y := by
    have hu : modePhase k a (after a y) = rot (angle N k a) * modePhase k a y := by
      unfold modePhase after
      rw [Function.update_self, map_add, map_one, mul_add, mul_one,
        AddChar.map_add_eq_mul, mul_comm, SeedAlternatives.sampled_rotation, angle_eq]
      rfl
    rw [hs, hs y, hu, mul_assoc]
    have rest : (∏ b ∈ Finset.univ.erase a, modePhase k b (after a y)) =
        ∏ b ∈ Finset.univ.erase a, modePhase k b y := by
      refine Finset.prod_congr rfl fun b hb => ?_
      unfold modePhase after
      rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
    rw [rest]
  have h := ht (before a x)
  rw [after_before] at h
  rw [h, ← mul_assoc, ← SeedAlternatives.rot_reverse, rot_star_mul_self, one_mul]

theorem gridSpin_eval (N : ℕ) (k : K) (u : DiracSpinor) (x : X N) :
    gridSpin N k u x = atSpin k u (physCoord N x) := by
  rw [atSpin, sample_phase]; rfl

theorem gridLink_eval (N : ℕ) (k : K) (u : Pol) (a : Fin 3) (x : X N) :
    gridLinkMode N k u a x = atLink k u a (mid N a (physCoord N x)) := by
  rw [atLink, phase_mid, sample_phase, gridLinkMode, profile3D, center]
  exact congrArg Complex.re (by ring)

theorem adjacent_average (N : ℕ) (k : K) (u : Pol) (a : Fin 3) (x : X N) :
    (gridLinkMode N k u a x + gridLinkMode N k u a (before a x)) / 2 =
      Real.cos (angle N k a / 2) * atLink k u a (physCoord N x) := by
  let s := angle N k a / 2
  have h : rot (angle N k a / 2) * rot (-angle N k a) = rot (-s) := by
    rw [← rot_add]
    congr 1
    unfold s
    ring
  have h2 : (rot s + rot (-s)) = 2 * (Real.cos s : ℂ) := by
    simp only [rot, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  unfold gridLinkMode profile3D center atLink
  rw [sample_phase, wave_preceding, ← Complex.add_re]
  have he (z w : ℂ) :
      rot s * z * w + rot s * z * (rot (-angle N k a) * w) = 2 * (Real.cos s : ℂ) * (z * w) := by
    rw [← h2, ← h]
    ring
  rw [he]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat]
  unfold s
  ring

theorem cos_quadratic (z : ℝ) : |Real.cos z - 1| ≤ z ^ 2 / 2 := by
  have h : Real.cos z - 1 = -2 * Real.sin (z/2) ^ 2 := by
    have hc := Real.cos_two_mul' (z/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hc
    linarith [Real.sin_sq_add_cos_sq (z/2)]
  rw [h, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg _)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := z/2)) 2
  rw [sq_abs, sq_abs] at hs
  linarith

theorem rot_linear (z : ℝ) : ‖rot z - 1‖ ≤ |z| := by
  have h : ‖rot z - 1‖ ^ 2 = 2 * (1 - Real.cos z) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [rot, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith [Real.sin_sq_add_cos_sq z]
  have hs := cos_quadratic z
  nlinarith [neg_le_abs (Real.cos z - 1), sq_abs z, abs_nonneg z, norm_nonneg (rot z - 1)]

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Równania w kontinuum z rzeczywistymi pochodnymi na T³

Skończone rodziny indeksowane niezależnie w obu sektorach. Bez warunku
poprzeczności w równaniu ewolucji. Prawo Gaussa jest warunkiem osobnym.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open Filter Topology

section Differential
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem deriv_left {f : ℝ → U × V} {d : U × V} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun s => (f s).1) d.1 t :=
  (ContinuousLinearMap.fst ℝ U V).hasFDerivAt.comp_hasDerivAt t h

theorem deriv_right {f : ℝ → U × V} {d : U × V} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun s => (f s).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ U V).hasFDerivAt.comp_hasDerivAt t h

theorem deriv_real {f : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt f d t) :
    HasDerivAt (fun s => (f s).re) d.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

end Differential

def freeH (m : ℝ) (u : DiracSpinor) (v : Fin 3 → DiracSpinor) : DiracSpinor :=
  ((∑ a, pauli a ((-Complex.I) • (v a).1)) + (m : ℂ) • u.2,
   -(∑ a, pauli a ((-Complex.I) • (v a).2)) + (m : ℂ) • u.1)

theorem freeH_seed (u : DiracSpinor) (v : Fin 3 → DiracSpinor) :
    freeH 1 u v = contDiracH 0 u v := by
  simp [freeH, contDiracH]

theorem pauli_superpose {ι : Type} [Fintype ι] (a : Fin 3) (f : ι → SeedPair) :
    pauli a (∑ i, f i) = ∑ i, pauli a (f i) := by
  let L : SeedPair →+ SeedPair :=
    { toFun := pauli a
      map_add' := pauli_add a
      map_zero' := by simpa using pauli_smul a 0 0 }
  exact map_sum L _ _

theorem freeH_sum {ι : Type} [Fintype ι] (m : ℝ)
    (u : ι → DiracSpinor) (v : ι → Fin 3 → DiracSpinor) :
    freeH m (∑ i, u i) (fun a => ∑ i, v i a) = ∑ i, freeH m (u i) (v i) := by
  apply Prod.ext
  · simp only [freeH, Prod.fst_sum, Prod.snd_sum, Finset.smul_sum, pauli_superpose,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  · simp only [freeH, Prod.fst_sum, Prod.snd_sum, Finset.smul_sum, pauli_superpose,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]

def dSpin (k : K) (u : DiracSpinor) (a : Fin 3) (y : Y) : DiracSpinor :=
  (Complex.I * (freq k a : ℂ) * phase k y) • u

def dLink (k : K) (u : Pol) (a b : Fin 3) (y : Y) : ℝ :=
  (u b * (Complex.I * (freq k a : ℂ) * phase k y)).re

def dFlux (k : K) (u : Pol) (a b : Fin 3) (y : Y) : ℝ :=
  ((freq k b : ℂ) * ((freq k b : ℂ) * u a - (freq k a : ℂ) * u b) * phase k y).re

theorem atSpin_spatial (k : K) (u : DiracSpinor) (a : Fin 3) (y : Y) :
    HasDerivAt (fun s => atSpin k u (Function.update y a s)) (dSpin k u a y) (y a) :=
  (phase_deriv k y a).smul_const u

theorem atLink_spatial (k : K) (u : Pol) (a b : Fin 3) (y : Y) :
    HasDerivAt (fun s => atLink k u b (Function.update y a s)) (dLink k u a b y) (y a) :=
  deriv_real ((phase_deriv k y a).const_mul (u b))

theorem dFlux_spatial (k : K) (u : Pol) (a b : Fin 3) (y : Y) :
    HasDerivAt (fun s => dLink k u a b (Function.update y b s) -
      dLink k u b a (Function.update y b s)) (dFlux k u a b y) (y b) := by
  have h (i j : Fin 3) :=
    deriv_real (((phase_deriv k y b).const_mul (Complex.I * (freq k i : ℂ))).const_mul (u j))
  refine ((h a b).sub (h b a)).congr_deriv ?_
  unfold dFlux
  rw [← Complex.sub_re]
  congr 1
  linear_combination ((freq k b : ℂ) * ((freq k a : ℂ) * u b - (freq k b : ℂ) * u a) *
    phase k y) * Complex.I_sq

theorem atSpin_mode (k : K) (u : DiracSpinor) (m : ℝ) (y : Y) :
    atSpin k (dRhs m (freq k) u) y =
      (-Complex.I) • freeH m (atSpin k u y) (fun a => dSpin k u a y) := by
  have hi (a : Fin 3) : -Complex.I * (Complex.I * (freq k a : ℂ) * phase k y) =
      phase k y * (freq k a : ℂ) := by
    linear_combination -(freq k a : ℂ) * phase k y * Complex.I_sq
  rw [atSpin, dRhs, smul_comm]
  congr 1
  apply Prod.ext <;>
    simp only [dHam, dSpin, freeH, atSpin, Prod.smul_fst, Prod.smul_snd, smul_add, smul_neg,
      Finset.smul_sum, smul_smul, hi, pauli_smul, mul_comm (phase k y) (m : ℂ)]

theorem atLink_mode (k : K) (u : Pol) (a : Fin 3) (y : Y) :
    atLink k (curlSq (freq k) u) a y = ∑ b, dFlux k u a b y := by
  simp only [atLink, dFlux, curlSq, Finset.sum_mul, Complex.re_sum]

theorem atSpin_time (k : K) (y : Y) {u : ℝ → DiracSpinor} {v : DiracSpinor} {t : ℝ}
    (h : HasDerivAt u v t) :
    HasDerivAt (fun s => atSpin k (u s) y) (atSpin k v y) t :=
  h.const_smul (phase k y)

theorem atLink_time (k : K) (a : Fin 3) (y : Y) {u : ℝ → Pol} {v : Pol} {t : ℝ}
    (h : HasDerivAt u v t) :
    HasDerivAt (fun s => atLink k (u s) a y) (atLink k v a y) t :=
  deriv_real ((hasDerivAt_pi.mp h a).mul_const (phase k y))

/-- Klasyczne równania q = 0. dA a b = ∂ₐ A_b, dB a b = ∂ᵦ(∂ₐ A_b - ∂ᵦ A_a).
Zgodnie z SEED przyjmujemy ∂ₜ A = -E, ∂ₜ E = curl* curl A. -/
structure FreePDE (m : ℝ) (ψ : ℝ → Y → DiracSpinor) (A E : ℝ → Fin 3 → Y → ℝ)
    (dψ : ℝ → Fin 3 → Y → DiracSpinor) (dA dB : ℝ → Fin 3 → Fin 3 → Y → ℝ) : Prop where
  periodic_psi : ∀ t y a, ψ t (Function.update y a (y a + 1)) = ψ t y
  periodic_A : ∀ t b y a, A t b (Function.update y a (y a + 1)) = A t b y
  periodic_E : ∀ t b y a, E t b (Function.update y a (y a + 1)) = E t b y
  joint : Continuous (fun z : ℝ × Y =>
    (ψ z.1 z.2, fun a => A z.1 a z.2, fun a => E z.1 a z.2))
  spatial_psi : ∀ t a y, HasDerivAt (fun s => ψ t (Function.update y a s)) (dψ t a y) (y a)
  spatial_A : ∀ t a b y, HasDerivAt (fun s => A t b (Function.update y a s)) (dA t a b y) (y a)
  spatial_B : ∀ t a b y, HasDerivAt (fun s => dA t a b (Function.update y b s) -
    dA t b a (Function.update y b s)) (dB t a b y) (y b)
  dirac : ∀ t y, HasDerivAt (fun s => ψ s y)
    ((-Complex.I) • freeH m (ψ t y) (fun a => dψ t a y)) t
  faraday : ∀ t a y, HasDerivAt (fun s => A s a y) (-E t a y) t
  ampere : ∀ t a y, HasDerivAt (fun s => E s a y) (∑ b, dB t a b y) t

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def sumSpin (k : ι → K) (u : ι → DiracSpinor) (y : Y) := ∑ i, atSpin (k i) (u i) y

def sumLink (k : κ → K) (u : κ → Pol) (a : Fin 3) (y : Y) :=
  ∑ i, atLink (k i) (u i) a y

def sumDSpin (k : ι → K) (u : ι → DiracSpinor) (a : Fin 3) (y : Y) :=
  ∑ i, dSpin (k i) (u i) a y

def sumDLink (k : κ → K) (u : κ → Pol) (a b : Fin 3) (y : Y) :=
  ∑ i, dLink (k i) (u i) a b y

def sumDFlux (k : κ → K) (u : κ → Pol) (a b : Fin 3) (y : Y) :=
  ∑ i, dFlux (k i) (u i) a b y

theorem finite_fourier_pde (m : ℝ) (kd : ι → K) (km : κ → K)
    (u : ℝ → ι → DiracSpinor) (v : ℝ → κ → EM)
    (hu : ∀ t i, HasDerivAt (fun s => u s i) (dRhs m (freq (kd i)) (u t i)) t)
    (hv : ∀ t i, HasDerivAt (fun s => v s i) (mRhs (freq (km i)) (v t i)) t) :
    FreePDE m (fun t => sumSpin kd (u t))
      (fun t => sumLink km (fun i => (v t i).1))
      (fun t => sumLink km (fun i => (v t i).2))
      (fun t => sumDSpin kd (u t))
      (fun t => sumDLink km (fun i => (v t i).1))
      (fun t => sumDFlux km (fun i => (v t i).1)) := by
  constructor
  · intro t y a; simp only [sumSpin, atSpin, phase_period]
  · intro t b y a; simp only [sumLink, atLink, phase_period]
  · intro t b y a; simp only [sumLink, atLink, phase_period]
  · have hc (i : ι) : Continuous (fun t => u t i) :=
      continuous_iff_continuousAt.mpr fun t => (hu t i).continuousAt
    have hc' (i : κ) : Continuous (fun t => v t i) :=
      continuous_iff_continuousAt.mpr fun t => (hv t i).continuousAt
    refine Continuous.prodMk (continuous_finsetSum _ fun i _ => ?_)
      (Continuous.prodMk (continuous_pi fun a => continuous_finsetSum _ fun i _ => ?_)
        (continuous_pi fun a => continuous_finsetSum _ fun i _ => ?_))
    · exact ((phase_continuous (kd i)).comp continuous_snd).smul ((hc i).comp continuous_fst)
    · exact Complex.continuous_re.comp ((((continuous_apply a).comp ((hc' i).fst.comp continuous_fst)).mul
        ((phase_continuous (km i)).comp continuous_snd)))
    · exact Complex.continuous_re.comp ((((continuous_apply a).comp ((hc' i).snd.comp continuous_fst)).mul
        ((phase_continuous (km i)).comp continuous_snd)))
  · intro t a y
    exact HasDerivAt.fun_sum fun i _ => atSpin_spatial (kd i) (u t i) a y
  · intro t a b y
    exact HasDerivAt.fun_sum fun i _ => atLink_spatial (km i) (v t i).1 a b y
  · intro t a b y
    simp only [sumDLink, ← Finset.sum_sub_distrib]
    exact HasDerivAt.fun_sum fun i _ => dFlux_spatial (km i) (v t i).1 a b y
  · intro t y
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      atSpin_time (kd i) y (hu t i))).congr_deriv ?_
    unfold sumSpin sumDSpin
    rw [freeH_sum m (fun i => atSpin (kd i) (u t i) y)
      (fun i a => dSpin (kd i) (u t i) a y), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => atSpin_mode (kd i) (u t i) m y
  · intro t a y
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      atLink_time (km i) a y (deriv_left (hv t i)))).congr_deriv ?_
    simp only [sumLink, mRhs, atLink, Pi.neg_apply, neg_mul, Complex.neg_re, Finset.sum_neg_distrib]
  · intro t a y
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      atLink_time (km i) a y (deriv_right (hv t i)))).congr_deriv ?_
    simp only [mRhs, atLink_mode, sumDFlux]
    exact Finset.sum_comm

/-- Nie zakładamy dywergencji zerowej. Każdy mod zachowuje swoją wartość początkową. -/
def longitudinal (p : Y) (u : Pol) : ℂ := ∑ a, (p a : ℂ) * u a

theorem longitudinal_curl (p : Y) (u : Pol) : longitudinal p (curlSq p u) = 0 :=
  m_curl_transverse p u

theorem longitudinal_conserved (p : Y) (v : ℝ → EM)
    (hv : ∀ t, HasDerivAt v (mRhs p (v t)) t) (t : ℝ) :
    longitudinal p (v t).2 = longitudinal p (v 0).2 := by
  have hh (s : ℝ) : HasDerivAt (fun z => longitudinal p (v z).2) 0 s := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
      (hasDerivAt_pi.mp (deriv_right (hv s)) a).const_mul (p a : ℂ))).congr_deriv ?_
    exact longitudinal_curl p (v s).1
  exact is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) t 0

def divLink (k : κ → K) (u : κ → Pol) (y : Y) := ∑ a, sumDLink k u a a y

theorem divLink_eq (k : κ → K) (u : κ → Pol) (y : Y) :
    divLink k u y = ∑ i, (Complex.I * longitudinal (freq (k i)) (u i) * phase (k i) y).re := by
  unfold divLink sumDLink
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [longitudinal, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg Complex.re (by ring)

theorem div_continuum (k : κ → K) (v : ℝ → κ → EM)
    (hv : ∀ t i, HasDerivAt (fun s => v s i) (mRhs (freq (k i)) (v t i)) t) (t : ℝ) (y : Y) :
    divLink k (fun i => (v t i).2) y = divLink k (fun i => (v 0 i).2) y := by
  rw [divLink_eq, divLink_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [longitudinal_conserved _ (fun s => v s i) (fun s => hv s i) t]

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Superpozycja dokładnych rozwiązań siatkowych w czasie ciągłym

Czas kraty s odpowiada czasowi fizycznemu h s. Skale stanu i odczytu są
dokładnie skalami L6. Wartości początkowych modów mogą zależeć od N.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def spinScale (N : ℕ) : ℂ := ↑(meshH N * Real.sqrt (meshH N))

def onSpin (N : ℕ) (k : ι → K) (u : ι → DiracSpinor) : DiracField (uniformDims N) :=
  spinScale N • ∑ i, gridSpin N (k i) (u i)

def onLink (N : ℕ) (c : ℝ) (k : κ → K) (u : κ → Pol) : LinkArray (uniformDims N) :=
  c • ∑ i, gridLinkMode N (k i) (u i)

/-- Amplitudy u, v są funkcjami czasu fizycznego. Argumentem trajektorii jest czas kraty. -/
def gridState (N : ℕ) (kd : ι → K) (km : κ → K)
    (u : ℝ → ι → DiracSpinor) (v : ℝ → κ → EM) (s : ℝ) : State (uniformDims N) :=
  (onSpin N kd (u (meshH N * s)),
   onLink N (meshH N) km (fun i => (v (meshH N * s) i).1),
   onLink N (meshH N ^ 2) km (fun i => (v (meshH N * s) i).2))

theorem magnetic_scale (N : ℕ) (c : ℝ) (A : LinkArray (uniformDims N)) :
    magnetic (c • A) = c • magnetic A := by
  funext a x
  simp only [magnetic, coDiv, diff, flux, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_add, mul_sub]

theorem magnetic_sum (N : ℕ) (A : κ → LinkArray (uniformDims N)) :
    magnetic (∑ i, A i) = ∑ i, magnetic (A i) := by
  funext a x
  simp only [magnetic, coDiv, diff, flux, Finset.sum_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem dirac_sum (N : ℕ) (m r q : ℝ) (A : LinkArray (uniformDims N))
    (ψ : ι → DiracField (uniformDims N)) :
    diracWilsonH m r q A (∑ i, ψ i) = ∑ i, diracWilsonH m r q A (ψ i) := by
  let L : DiracField (uniformDims N) →+ DiracField (uniformDims N) :=
    { toFun := diracWilsonH m r q A
      map_add' := diracWilsonH_add m r q A
      map_zero' := by simpa using diracWilsonH_smul m r q A 0 0 }
  exact map_sum L _ _

theorem gridSpin_deriv (N : ℕ) (k : K) {u : ℝ → DiracSpinor} {v : DiracSpinor} {s : ℝ}
    (hu : HasDerivAt u v (meshH N * s)) :
    HasDerivAt (fun z => gridSpin N k (u (meshH N * z))) (meshH N • gridSpin N k v) s := by
  have hh := hu.scomp s ((hasDerivAt_id' s).const_mul (meshH N))
  rw [mul_one] at hh
  refine hasDerivAt_pi.mpr fun x => ?_
  exact ((hh.const_smul (planeWave k x))).congr_deriv
    (smul_comm (planeWave k x) (meshH N) v)

theorem gridLink_deriv (N : ℕ) (k : K) {u : ℝ → Pol} {v : Pol} {s : ℝ}
    (hu : HasDerivAt u v (meshH N * s)) :
    HasDerivAt (fun z => gridLinkMode N k (u (meshH N * z)))
      (meshH N • gridLinkMode N k v) s := by
  refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => ?_
  simp only [Pi.smul_apply, smul_eq_mul, gridLink_eval]
  have h := atLink_time k a (mid N a (physCoord N x)) hu
  have hh := h.scomp s ((hasDerivAt_id' s).const_mul (meshH N))
  rwa [mul_one, smul_eq_mul] at hh

theorem onSpin_deriv (N : ℕ) (kd : ι → K)
    (u : ℝ → ι → DiracSpinor) (m r : ℝ) (A : LinkArray (uniformDims N))
    (du : ι → DiracSpinor) (s : ℝ)
    (hu : ∀ i, HasDerivAt (fun z => u z i) (du i) (meshH N * s))
    (hgrid : ∀ i x, (-Complex.I) • diracWilsonH (meshH N*m) r 0 A
      (gridSpin N (kd i) (u (meshH N * s) i)) x = meshH N • gridSpin N (kd i) (du i) x) :
    HasDerivAt (fun z => onSpin N kd (u (meshH N * z)))
      ((-Complex.I) • diracWilsonH (meshH N*m) r 0 A (onSpin N kd (u (meshH N * s)))) s := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => gridSpin_deriv N (kd i) (s := s) (hu i))
  refine (hs.const_smul (spinScale N)).congr_deriv ?_
  rw [onSpin, diracWilsonH_smul, dirac_sum, smul_comm (-Complex.I)]
  apply congrArg (fun w : DiracField (uniformDims N) => spinScale N • w)
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => funext fun x => (hgrid i x).symm

theorem onA_deriv (N : ℕ) (km : κ → K) (v : ℝ → κ → EM) (s : ℝ)
    (hv : ∀ i, HasDerivAt (fun z => v z i)
      (mRhs (sim N (km i)) (v (meshH N * s) i)) (meshH N * s)) :
    HasDerivAt (fun z => onLink N (meshH N) km (fun i => (v (meshH N * z) i).1))
      (-onLink N (meshH N ^ 2) km (fun i => (v (meshH N * s) i).2)) s := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => gridLink_deriv N (km i) (s := s) (deriv_left (hv i)))
  refine (hs.const_smul (meshH N)).congr_deriv ?_
  funext a x
  simp only [onLink, mRhs, gridLinkMode, profile3D, center, Pi.smul_apply, Pi.neg_apply,
    Finset.sum_apply, smul_eq_mul, mul_neg, neg_mul, Complex.neg_re,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem onE_deriv (N : ℕ) (km : κ → K) (v : ℝ → κ → EM) (s : ℝ)
    (hv : ∀ i, HasDerivAt (fun z => v z i)
      (mRhs (sim N (km i)) (v (meshH N * s) i)) (meshH N * s)) :
    HasDerivAt (fun z => onLink N (meshH N ^ 2) km (fun i => (v (meshH N * z) i).2))
      (magnetic (onLink N (meshH N) km (fun i => (v (meshH N * s) i).1))) s := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => gridLink_deriv N (km i) (s := s) (deriv_right (hv i)))
  refine (hs.const_smul (meshH N ^ 2)).congr_deriv ?_
  simp only [onLink, mRhs, magnetic_scale, magnetic_sum, m_grid, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem finite_fourier_grid (N : ℕ) (m r : ℝ) (kd : ι → K) (km : κ → K)
    (u : ℝ → ι → DiracSpinor) (v : ℝ → κ → EM) (du : ℝ → ι → DiracSpinor)
    (hu : ∀ t i, HasDerivAt (fun s => u s i) (du t i) t)
    (hv : ∀ t i, HasDerivAt (fun s => v s i) (mRhs (sim N (km i)) (v t i)) t)
    (hgrid : ∀ t i (A : LinkArray (uniformDims N)) x, (-Complex.I) •
      diracWilsonH (meshH N*m) r 0 A (gridSpin N (kd i) (u t i)) x =
      meshH N • gridSpin N (kd i) (du t i) x) :
    DiracMaxwellDynamics (meshH N*m) r 0
      (fun s => (gridState N kd km u v s).1)
      (fun s => (gridState N kd km u v s).2.1)
      (fun s => (gridState N kd km u v s).2.2) := by
  apply (hasDerivAt_speed_iff_dynamics _ _ _ (gridState N kd km u v)).mp
  intro s
  have hd := onSpin_deriv N kd u m r (gridState N kd km u v s).2.1 (du (meshH N*s)) s
    (hu _) (fun i => hgrid _ i _)
  have he := onE_deriv N km v s (hv _)
  simp only [speed, zero_mul, sub_zero]
  exact hd.prodMk ((onA_deriv N km v s (hv _)).prodMk he)

theorem grid_unique (N : ℕ) (m r : ℝ) (f g : ℝ → State (uniformDims N))
    (hf : DiracMaxwellDynamics (meshH N*m) r 0
      (fun t => (f t).1) (fun t => (f t).2.1) (fun t => (f t).2.2))
    (hg : DiracMaxwellDynamics (meshH N*m) r 0
      (fun t => (g t).1) (fun t => (g t).2.1) (fun t => (g t).2.2))
    (h : f 0 = g 0) : f = g := by
  exact (diracMaxwell_global_well_posed (meshH N*m) r 0
    (g 0).1 (g 0).2.1 (g 0).2.2).unique ⟨h, hf⟩ ⟨rfl, hg⟩

theorem grid_div_constant (N : ℕ) (m r : ℝ) (f : ℝ → State (uniformDims N))
    (hf : DiracMaxwellDynamics (meshH N*m) r 0
      (fun t => (f t).1) (fun t => (f t).2.1) (fun t => (f t).2.2)) (s : ℝ) :
    divergence (f s).2.2 = divergence (f 0).2.2 := by
  have hh := gaussDW_conserved (meshH N*m) r 0 (fun _ => 0) _ _ _ hf s 0
  funext x
  simpa only [gaussDW, zero_mul, sub_zero] using congrFun hh x

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Odczyt wszystkich węzłów i łączy

Stosujemy oryginalny readState, nie zmieniając trajektorii. Odróżniamy
wartość w środku łącza od rekonstrukcji składowej w węźle przez średnią.
Brak założenia, że różne częstości dają różne próbki na danej kracie.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def atNode (kd : ι → K) (km : κ → K) (u : ι → DiracSpinor) (v : κ → EM) (y : Y) : Sample :=
  (sumSpin kd u y, fun a => sumLink km (fun i => (v i).1) a y,
    fun a => sumLink km (fun i => (v i).2) a y)

def across (N : ℕ) (km : κ → K) (p : κ → Pol) (y : Y) (a : Fin 3) : ℝ :=
  sumLink km p a (mid N a y)

def averaged (N : ℕ) (km : κ → K) (p : κ → Pol) (y : Y) (a : Fin 3) : ℝ :=
  ∑ i, Real.cos (angle N (km i) a / 2) * atLink (km i) (p i) a y

def centeredRead (N : ℕ) (s : State (uniformDims N)) (x : X N) : Sample :=
  let r := readState N s
  ((r x).1, fun a => ((r x).2.1 a + (r (before a x)).2.1 a) / 2,
    fun a => ((r x).2.2 a + (r (before a x)).2.2 a) / 2)

theorem readSpin (N : ℕ) (kd : ι → K) (u : ι → DiracSpinor) (x : X N) :
    (spinScale N)⁻¹ • onSpin N kd u x = sumSpin kd u (physCoord N x) := by
  have hh := hpos N
  have hc : spinScale N ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [onSpin, Pi.smul_apply, inv_smul_smul₀ hc, Finset.sum_apply, gridSpin_eval, sumSpin]

theorem readLink (N : ℕ) (km : κ → K) (u : κ → Pol) (c : ℝ) (hc : c ≠ 0) (x : X N) (a : Fin 3) :
    c⁻¹ * onLink N c km u a x = across N km u (physCoord N x) a := by
  simp only [onLink, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc, Finset.sum_apply,
    gridLink_eval, across, sumLink]

theorem averageLink (N : ℕ) (km : κ → K) (u : κ → Pol) (x : X N) (a : Fin 3) :
    (across N km u (physCoord N x) a + across N km u (physCoord N (before a x)) a) / 2 =
      averaged N km u (physCoord N x) a := by
  simp only [across, sumLink, averaged, ← gridLink_eval, ← Finset.sum_add_distrib,
    Finset.sum_div, adjacent_average]

theorem read_grid (N : ℕ) (kd : ι → K) (km : κ → K)
    (u : ℝ → ι → DiracSpinor) (v : ℝ → κ → EM) (t : ℝ) (x : X N) :
    readState N (gridState N kd km u v (t / meshH N)) x =
      (sumSpin kd (u t) (physCoord N x),
        across N km (fun i => (v t i).1) (physCoord N x),
        across N km (fun i => (v t i).2) (physCoord N x)) := by
  have hh := hpos N
  simp only [readState, gridState, mul_div_cancel₀ _ hh.ne', Complex.ofReal_inv]
  refine Prod.ext (readSpin N kd (u t) x) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
  · exact readLink N km (fun i => (v t i).1) _ hh.ne' x a
  · exact readLink N km (fun i => (v t i).2) _ (pow_ne_zero _ hh.ne') x a

theorem read_average (N : ℕ) (kd : ι → K) (km : κ → K)
    (u : ℝ → ι → DiracSpinor) (v : ℝ → κ → EM) (t : ℝ) (x : X N) :
    centeredRead N (gridState N kd km u v (t / meshH N)) x =
      (sumSpin kd (u t) (physCoord N x),
        averaged N km (fun i => (v t i).1) (physCoord N x),
        averaged N km (fun i => (v t i).2) (physCoord N x)) := by
  simp only [centeredRead, read_grid, averageLink]

theorem spin_nonexpanding (k : ι → K) (v u : ι → DiracSpinor) (y : Y)
    (C : ι → ℝ) (δ : ℝ) (h : ∀ i, ‖v i - u i‖ ≤ C i * δ) :
    dist (sumSpin k v y) (sumSpin k u y) ≤ (∑ i, C i) * δ := by
  rw [dist_eq_norm, sumSpin, sumSpin, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [atSpin, atSpin, ← smul_sub, norm_smul, phase_norm, one_mul]
  exact h i

theorem link_size (k : K) (u : Pol) (a : Fin 3) (y : Y) :
    |atLink k u a y| ≤ ‖u‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, phase_norm, mul_one]
  exact norm_le_pi_norm _ a

theorem link_nonexpanding (k : K) (v u : Pol) (a : Fin 3) (y : Y) :
    |atLink k v a y - atLink k u a y| ≤ ‖v - u‖ := by
  simpa only [atLink, Pi.sub_apply, sub_mul, Complex.sub_re] using link_size k (v-u) a y

theorem link_mid_shift (N : ℕ) (k : K) (u : Pol) (a : Fin 3) (y : Y) :
    |atLink k u a (mid N a y) - atLink k u a y| ≤ ‖freq k‖ / 2 * ‖u‖ * meshH N := by
  rw [atLink, atLink, phase_mid, ← Complex.sub_re,
    show u a * (rot (angle N k a / 2) * phase k y) - u a * phase k y =
      (rot (angle N k a / 2) - 1) * u a * phase k y by ring]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, phase_norm, mul_one]
  have hh := hpos N
  calc
    _ ≤ |angle N k a / 2| * ‖u‖ :=
      mul_le_mul (rot_linear _) (norm_le_pi_norm u a) (norm_nonneg _) (abs_nonneg _)
    _ = |freq k a| / 2 * ‖u‖ * meshH N := by
      rw [angle, abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      ring
    _ ≤ _ := by gcongr; exact m_freq_le k a

theorem link_avg_shift (N : ℕ) (k : K) (v u : Pol) (a : Fin 3) (y : Y) :
    |Real.cos (angle N k a / 2) * atLink k v a y - atLink k u a y| ≤
      ‖v - u‖ + ‖freq k‖^2 / 8 * ‖u‖ * meshH N^2 := by
  let c := Real.cos (angle N k a / 2)
  have he : |c-1| ≤ ‖freq k‖ ^ 2 / 8 * meshH N ^ 2 := by
    refine (cos_quadratic _).trans ?_
    unfold angle
    have hh := pow_le_pow_left₀ (abs_nonneg _) (m_freq_le k a) 2
    rw [sq_abs] at hh
    calc
      _ = (freq k a)^2 / 8 * meshH N^2 := by ring
      _ ≤ _ := by gcongr
  rw [show Real.cos (angle N k a / 2) * atLink k v a y - atLink k u a y =
      c * (atLink k v a y - atLink k u a y) + (c-1) * atLink k u a y by unfold c; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (link_nonexpanding k v u a y)
  · rw [abs_mul, mul_right_comm (‖freq k‖ ^ 2 / 8)]
    exact mul_le_mul he (link_size k u a y) (abs_nonneg _) (by positivity)

def rawC (km : κ → K) (C b : κ → ℝ) := ∑ i, (C i + ‖freq (km i)‖ / 2 * b i)
def recC (km : κ → K) (C b : κ → ℝ) := ∑ i, (C i + ‖freq (km i)‖^2 / 8 * b i)

/-- Trzy porównania dla jednej korekty początkowej i tej samej ewolucji. -/
theorem link_estimates (N : ℕ) (km : κ → K) (v u : κ → Pol) (y : Y)
    (C b : κ → ℝ) (h : ∀ i, ‖v i - u i‖ ≤ C i * meshH N ^ 2) (hb : ∀ i, ‖u i‖ ≤ b i)
    (a : Fin 3) :
    |across N km v y a - across N km u y a| ≤ (∑ i, C i) * meshH N ^ 2 ∧
    |averaged N km v y a - sumLink km u a y| ≤ recC km C b * meshH N ^ 2 ∧
    |across N km v y a - sumLink km u a y| ≤ rawC km C b * meshH N := by
  have hh := hpos N
  have h2 : meshH N ^ 2 ≤ meshH N := by
    rw [sq]; exact mul_le_of_le_one_right hh.le (hle N)
  simp only [rawC, recC, averaged, across, sumLink, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (link_nonexpanding _ _ _ _ _).trans (h i))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [add_mul]
    refine (link_avg_shift _ _ _ _ _ _).trans (add_le_add (h i) ?_)
    gcongr
    exact hb i
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [add_mul]
    have hc : 0 ≤ C i := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h i)) (by positivity)
    refine (abs_sub_le _ (atLink (km i) (u i) a (mid N a y)) _).trans (add_le_add
      ((link_nonexpanding _ _ _ _ _).trans ((h i).trans (mul_le_mul_of_nonneg_left h2 hc))) ?_)
    refine (link_mid_shift _ _ _ _ _).trans ?_
    gcongr
    exact hb i

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Globalne rozwiązania Fouriera w obu skalach
Częstotliwości całkowite i współczynniki zespolone są dowolne. Pola
rzeczywiste A,E są sumami części rzeczywistych. Zerowe amplitudy, puste
rodziny, aliasy, obie orientacje i wszystkie rzeczywiste czasy są dozwolone.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open Filter Topology

structure Data (ι κ : Type) where
  kd : ι → K
  spin : ι → DiracSpinor
  km : κ → K
  em : κ → EM

variable {ι κ : Type}

namespace Data

def psiAmp (d : Data ι κ) (m t : ℝ) (i : ι) :=
  flow (dGen m (freq (d.kd i))) t (d.spin i)

def fieldAmp (d : Data ι κ) (t : ℝ) (i : κ) :=
  flow (mGen (freq (d.km i))) t (d.em i)

def psiN (d : Data ι κ) (m r : ℝ) (N : ℕ) (t : ℝ) (i : ι) :=
  flow (dGen (massN m r N (d.kd i)) (sid N (d.kd i))) t (d.spin i)

def fieldN (d : Data ι κ) (N : ℕ) (v : κ → EM) (t : ℝ) (i : κ) :=
  flow (mGen (sim N (d.km i))) t (v i)

theorem psiAmp_ode (d : Data ι κ) (m t : ℝ) (i : ι) :
    HasDerivAt (fun s => d.psiAmp m s i) (dRhs m (freq (d.kd i)) (d.psiAmp m t i)) t := by
  rw [← dGen_apply]
  exact flow_deriv _ _ _

theorem fieldAmp_ode (d : Data ι κ) (t : ℝ) (i : κ) :
    HasDerivAt (fun s => d.fieldAmp s i) (mRhs (freq (d.km i)) (d.fieldAmp t i)) t :=
  flow_deriv (mGen (freq (d.km i))) t (d.em i)

theorem fieldN_ode (d : Data ι κ) (N : ℕ) (v : κ → EM) (t : ℝ) (i : κ) :
    HasDerivAt (fun s => d.fieldN N v s i) (mRhs (sim N (d.km i)) (d.fieldN N v t i)) t :=
  flow_deriv (mGen (sim N (d.km i))) t (v i)

def coeffD (d : Data ι κ) (m r T : ℝ) (i : ι) :=
  stability T ‖dGen m (freq (d.kd i))‖ (dErr r (d.kd i)) ‖d.spin i‖ 0

def coeffM (d : Data ι κ) (T : ℝ) (D : κ → ℝ) (i : κ) :=
  stability T ‖mGen (freq (d.km i))‖ (mErr (d.km i)) ‖d.em i‖ (D i)

def sizeM (d : Data ι κ) (T : ℝ) (i : κ) :=
  Real.exp (T * ‖mGen (freq (d.km i))‖) * ‖d.em i‖

theorem estimateD (d : Data ι κ) (m r : ℝ) (N : ℕ) {t T : ℝ} (ht : |t| ≤ T) (i : ι) :
    ‖d.psiN m r N t i - d.psiAmp m t i‖ ≤ d.coeffD m r T i * meshH N :=
  flow_stability _ _ _ _ ht (dErr_nonneg r (d.kd i)) (hle N) (d_bound m r N (d.kd i))
    (by simp)

theorem estimateD_zero (d : Data ι κ) (m : ℝ) (N : ℕ) {t T : ℝ} (ht : |t| ≤ T) (i : ι) :
    ‖d.psiN m 0 N t i - d.psiAmp m t i‖ ≤ d.coeffD m 0 T i * meshH N^2 := by
  refine flow_stability _ _ _ _ ht (dErr_nonneg 0 (d.kd i))
    (pow_le_one₀ (hpos N).le (hle N)) ?_ (by simp)
  simpa only [massN, zero_mul, zero_div, add_zero, dErr, DSwilsonErr, abs_zero]
    using d_kinetic_bound m N (d.kd i)

theorem estimateM (d : Data ι κ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ T) (i : κ) :
    ‖d.fieldN N v t i - d.fieldAmp t i‖ ≤ d.coeffM T D i * meshH N^2 :=
  flow_stability _ _ _ _ ht (mErr_nonneg (d.km i)) (pow_le_one₀ (hpos N).le (hle N))
    (m_bound N (d.km i)) (h i)

theorem estimateSize (d : Data ι κ) {t T : ℝ} (ht : |t| ≤ T) (i : κ) :
    ‖d.fieldAmp t i‖ ≤ d.sizeM T i := flow_size _ _ ht

theorem psiAmp_zero (d : Data ι κ) (m : ℝ) : d.psiAmp m 0 = d.spin :=
  funext fun _ => flow_zero _ _

theorem fieldAmp_zero (d : Data ι κ) : d.fieldAmp 0 = d.em :=
  funext fun _ => flow_zero _ _

theorem psiN_zero (d : Data ι κ) (m r : ℝ) (N : ℕ) : d.psiN m r N 0 = d.spin :=
  funext fun _ => flow_zero _ _

theorem fieldN_zero (d : Data ι κ) (N : ℕ) (v : κ → EM) : d.fieldN N v 0 = v :=
  funext fun _ => flow_zero _ _

variable [Fintype ι] [Fintype κ]

def limit (d : Data ι κ) (m t : ℝ) (y : Y) : Sample :=
  atNode d.kd d.km (d.psiAmp m t) (d.fieldAmp t) y

def lattice (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) : ℝ → State (uniformDims N) :=
  gridState N d.kd d.km (d.psiN m r N) (d.fieldN N v)

theorem pde (d : Data ι κ) (m : ℝ) :
    FreePDE m (fun t y => (d.limit m t y).1)
      (fun t a y => (d.limit m t y).2.1 a)
      (fun t a y => (d.limit m t y).2.2 a)
      (fun t => sumDSpin d.kd (d.psiAmp m t))
      (fun t => sumDLink d.km (fun i => (d.fieldAmp t i).1))
      (fun t => sumDFlux d.km (fun i => (d.fieldAmp t i).1)) :=
  finite_fourier_pde m d.kd d.km (d.psiAmp m) d.fieldAmp (d.psiAmp_ode m) d.fieldAmp_ode

theorem solves (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) :
    DiracMaxwellDynamics (meshH N*m) r 0
      (fun s => (d.lattice m r N v s).1)
      (fun s => (d.lattice m r N v s).2.1)
      (fun s => (d.lattice m r N v s).2.2) := by
  refine finite_fourier_grid N m r d.kd d.km (d.psiN m r N) (d.fieldN N v)
    (fun t i => dGen (massN m r N (d.kd i)) (sid N (d.kd i)) (d.psiN m r N t i))
    (fun _ _ => flow_deriv _ _ _) (d.fieldN_ode N v) ?_
  exact fun _ i A x => d_grid m r N (d.kd i) _ A x

theorem limit_init (d : Data ι κ) (m : ℝ) :
    d.limit m 0 = atNode d.kd d.km d.spin d.em := by
  funext y
  rw [limit, psiAmp_zero, fieldAmp_zero]

theorem lattice_init (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) :
    d.lattice m r N v 0 =
      (onSpin N d.kd d.spin, onLink N (meshH N) d.km (fun i => (v i).1),
        onLink N (meshH N ^ 2) d.km (fun i => (v i).2)) := by
  rw [lattice, gridState, mul_zero, psiN_zero, fieldN_zero]

theorem unique (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (f : ℝ → State (uniformDims N))
    (hf : DiracMaxwellDynamics (meshH N*m) r 0
      (fun t => (f t).1) (fun t => (f t).2.1) (fun t => (f t).2.2))
    (h : f 0 = d.lattice m r N v 0) : f = d.lattice m r N v :=
  grid_unique N m r f _ hf (d.solves m r N v) h

theorem exact_probe (d : Data ι κ) (m r : ℝ) (N : ℕ) (x : X N) :
    readState N (d.lattice m r N d.em 0) x =
      ((d.limit m 0 (physCoord N x)).1,
       fun a => (d.limit m 0 (mid N a (physCoord N x))).2.1 a,
       fun a => (d.limit m 0 (mid N a (physCoord N x))).2.2 a) := by
  have hh := read_grid N d.kd d.km (d.psiN m r N) (d.fieldN N d.em) 0 x
  rw [zero_div] at hh
  rw [psiN_zero, fieldN_zero] at hh
  rw [limit_init]
  exact hh

omit [Fintype ι] in
theorem div_fixed (d : Data ι κ) (t : ℝ) (y : Y) :
    divLink d.km (fun i => (d.fieldAmp t i).2) y = divLink d.km (fun i => (d.em i).2) y := by
  rw [div_continuum d.km d.fieldAmp d.fieldAmp_ode t]
  simp only [fieldAmp, flow_zero]

end Data

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Analityczność wszystkich skończonych rozwiązań Fouriera
Skończone zbiory modów mogą mieć powtórzenia i aliasy. Stałe potencjały
i część podłużna nie wymagają dzielenia przez częstość modu. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open scoped ContDiff

theorem flow_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : E →L[ℂ] E) (u : E) : ContDiff ℝ ω (fun t : ℝ => flow G t u) := by
  have he : ContDiff ℝ ω (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E)) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hs : ContDiff ℝ ω (fun t : ℝ => t • G) := by fun_prop
  exact ((ContinuousLinearMap.apply ℂ E u).restrictScalars ℝ).contDiff.comp (he.comp hs)

theorem phase_analytic (k : K) : ContDiff ℝ ω (phase k) := by
  have hf : ContDiff ℝ ω (fun y : Y => ∑ a, freq k a * y a) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp hf.cos).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf.sin))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Data.analytic (d : Data ι κ) (m : ℝ) :
    ContDiff ℝ ω (fun z : ℝ × Y => d.limit m z.1 z.2) := by
  have hs (i : ι) : ContDiff ℝ ω (fun z : ℝ × Y => d.psiAmp m z.1 i) :=
    (flow_analytic _ _).comp contDiff_fst
  have he (i : κ) : ContDiff ℝ ω (fun z : ℝ × Y => d.fieldAmp z.1 i) :=
    (flow_analytic _ _).comp contDiff_fst
  unfold Data.limit atNode sumSpin sumLink atSpin atLink
  refine ContDiff.prodMk ?_ (ContDiff.prodMk (contDiff_pi.mpr fun a => ?_)
    (contDiff_pi.mpr fun a => ?_))
  · exact ContDiff.sum (fun i _ => ((phase_analytic (d.kd i)).comp contDiff_snd).smul (hs i))
  · exact ContDiff.sum (fun i _ => Complex.reCLM.contDiff.comp
      (((contDiff_apply ℝ _ a).comp (he i).fst).mul ((phase_analytic (d.km i)).comp contDiff_snd)))
  · exact ContDiff.sum (fun i _ => Complex.reCLM.contDiff.comp
      (((contDiff_apply ℝ _ a).comp (he i).snd).mul ((phase_analytic (d.km i)).comp contDiff_snd)))

theorem Data.smooth (d : Data ι κ) (m : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : ℝ × Y => d.limit m z.1 z.2) :=
  (d.analytic m).of_le le_top

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Granica liniowa na całym torusie
Stałe są jawne i nie zależą od N, t ani x przy |t| ≤ T.
Wniosek dotyczy dowolnego skończonego T, nie supremum po nieograniczonym czasie.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open Filter Topology

/-- Trzy docelowe normy dla obu składowych Maxwella. -/
structure Rates (N : ℕ) (raw avg target : Sample) (targetMid : Y × Y)
    (cd cm cr ca : ℝ) : Prop where
  spin : dist raw.1 target.1 ≤ cd * meshH N
  midA : ∀ a, |raw.2.1 a - targetMid.1 a| ≤ cm * meshH N ^ 2
  midE : ∀ a, |raw.2.2 a - targetMid.2 a| ≤ cm * meshH N ^ 2
  avgA : ∀ a, |avg.2.1 a - target.2.1 a| ≤ ca * meshH N ^ 2
  avgE : ∀ a, |avg.2.2 a - target.2.2 a| ≤ ca * meshH N ^ 2
  rawA : ∀ a, |raw.2.1 a - target.2.1 a| ≤ cr * meshH N
  rawE : ∀ a, |raw.2.2 a - target.2.2 a| ≤ cr * meshH N

theorem pair_dist {x y : Y × Y} {c : ℝ}
    (hA : ∀ a, |x.1 a - y.1 a| ≤ c) (hE : ∀ a, |x.2 a - y.2 a| ≤ c) :
    dist x y ≤ c := by
  have hc := (abs_nonneg _).trans (hA 0)
  rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff hc, dist_pi_le_iff hc]
  simpa only [Real.dist_eq] using And.intro hA hE

theorem Rates.maxwell {N : ℕ} {raw avg target : Sample} {targetMid : Y × Y} {cd cm cr ca : ℝ}
    (h : Rates N raw avg target targetMid cd cm cr ca) :
    dist raw.2 targetMid ≤ cm * meshH N ^ 2 ∧
    dist avg.2 target.2 ≤ ca * meshH N ^ 2 ∧
    dist raw.2 target.2 ≤ cr * meshH N :=
  ⟨pair_dist h.midA h.midE, pair_dist h.avgA h.avgE, pair_dist h.rawA h.rawE⟩

theorem Rates.total {N : ℕ} {raw avg target : Sample} {targetMid : Y × Y} {cd cm cr ca : ℝ}
    (h : Rates N raw avg target targetMid cd cm cr ca) : dist raw target ≤ max cd cr * meshH N := by
  rw [Prod.dist_eq, max_mul_of_nonneg _ _ (hpos N).le]
  exact max_le_max h.spin h.maxwell.2.2

def AllNodes (f : (N : ℕ) → ℝ → State (uniformDims N)) (g : ℝ → Y → Sample) : Prop :=
  ∀ T ε : ℝ, 0 ≤ T → 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, |t| ≤ T →
    ∀ x : X N, dist (readState N (f N (t / meshH N)) x) (g t (physCoord N x)) < ε

namespace Data
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def midTarget (d : Data ι κ) (m : ℝ) (N : ℕ) (t : ℝ) (y : Y) : Y × Y :=
  (fun a => (d.limit m t (mid N a y)).2.1 a, fun a => (d.limit m t (mid N a y)).2.2 a)

def CD (d : Data ι κ) (m r T : ℝ) := ∑ i, d.coeffD m r T i
def CM (d : Data ι κ) (T : ℝ) (D : κ → ℝ) := ∑ i, d.coeffM T D i
def CR (d : Data ι κ) (T : ℝ) (D : κ → ℝ) := rawC d.km (d.coeffM T D) (d.sizeM T)
def CA (d : Data ι κ) (T : ℝ) (D : κ → ℝ) := recC d.km (d.coeffM T D) (d.sizeM T)

theorem rates (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ T) (x : X N) :
    Rates N (readState N (d.lattice m r N v (t / meshH N)) x)
      (centeredRead N (d.lattice m r N v (t / meshH N)) x)
      (d.limit m t (physCoord N x)) (d.midTarget m N t (physCoord N x))
      (d.CD m r T) (d.CM T D) (d.CR T D) (d.CA T D) := by
  rw [lattice, read_grid, read_average]
  have hA := link_estimates N d.km (fun i => (d.fieldN N v t i).1)
    (fun i => (d.fieldAmp t i).1) (physCoord N x) (d.coeffM T D) (d.sizeM T)
    (fun i => (norm_fst_le (d.fieldN N v t i - d.fieldAmp t i)).trans (d.estimateM N v D h ht i))
    (fun i => (norm_fst_le (d.fieldAmp t i)).trans (d.estimateSize ht i))
  have hE := link_estimates N d.km (fun i => (d.fieldN N v t i).2)
    (fun i => (d.fieldAmp t i).2) (physCoord N x) (d.coeffM T D) (d.sizeM T)
    (fun i => (norm_snd_le (d.fieldN N v t i - d.fieldAmp t i)).trans (d.estimateM N v D h ht i))
    (fun i => (norm_snd_le (d.fieldAmp t i)).trans (d.estimateSize ht i))
  exact ⟨spin_nonexpanding d.kd _ _ _ _ _ (d.estimateD m r N ht),
    fun a => (hA a).1, fun a => (hE a).1, fun a => (hA a).2.1, fun a => (hE a).2.1,
    fun a => (hA a).2.2, fun a => (hE a).2.2⟩

theorem no_wilson (d : Data ι κ) (m : ℝ) (N : ℕ) (v : κ → EM)
    {t T : ℝ} (ht : |t| ≤ T) (x : X N) :
    dist (readState N (d.lattice m 0 N v (t / meshH N)) x).1
      (d.limit m t (physCoord N x)).1 ≤ d.CD m 0 T * meshH N ^ 2 := by
  rw [lattice, read_grid]
  exact spin_nonexpanding d.kd _ _ _ _ _ (d.estimateD_zero m N ht)

/-- Jedno N₀ dla wszystkich chwil i wszystkich węzłów. Możliwe jest zależne od N
przygotowanie amplitud A,E, z dokładnością rzędu drugiego po pewnym progu. -/
theorem uniform (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2) :
    AllNodes (fun N => d.lattice m r N (v N)) (d.limit m) := by
  intro T ε _ hε
  let c := max (d.CD m r T) (d.CR T D)
  have hc : Tendsto (fun N => c * meshH N) atTop (𝓝 0) := by simpa using hlim.const_mul c
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 (h.and (hc.eventually (gt_mem_nhds hε)))
  refine ⟨N₀, fun N hNN t ht x => ?_⟩
  exact (d.rates m r N (v N) D (hN N hNN).1 ht x).total.trans_lt (hN N hNN).2

/-- Proste próbkowanie na środkach łączy, bez korekty Gaussa. -/
theorem uniform_exact (d : Data ι κ) (m r : ℝ) :
    AllNodes (fun N => d.lattice m r N d.em) (d.limit m) :=
  d.uniform m r (fun _ => d.em) 0 (Eventually.of_forall fun _ _ => by simp)

theorem rates_exact (d : Data ι κ) (m r : ℝ) (N : ℕ) {t T : ℝ} (ht : |t| ≤ T) (x : X N) :
    Rates N (readState N (d.lattice m r N d.em (t / meshH N)) x)
      (centeredRead N (d.lattice m r N d.em (t / meshH N)) x)
      (d.limit m t (physCoord N x)) (d.midTarget m N t (physCoord N x))
      (d.CD m r T) (d.CM T 0) (d.CR T 0) (d.CA T 0) :=
  d.rates m r N d.em 0 (fun _ => by simp) ht x

end Data

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Stabilność energetyczna bez wzrostu wykładniczego w czasie

Dla amplitudy Diraca zachowuje się iloczyn hermitowski SEED. Dla Maxwella
zachowuje się energia pola, ale niekoniecznie norma potencjału. Jej wzrost
szacujemy liniowo w czasie, bez dzielenia przez częstość lub normę wektora fali.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open scoped RealInnerProductSpace
open NormedSpace

theorem pair_deriv {u v : ℝ → SeedPair} {du dv : SeedPair} {t : ℝ}
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => pairInner (u s) (v s))
      (pairInner du (v t) + pairInner (u t) dv) t := by
  refine ((((deriv_left hu).star.mul (deriv_left hv))).add
    ((deriv_right hu).star.mul (deriv_right hv))).congr_deriv ?_
  unfold pairInner
  ring

theorem dirac_isometry (m : ℝ) (p : Y) (u v : DiracSpinor) (t : ℝ) :
    diracInner (flow (dGen m p) t u) (flow (dGen m p) t v) = diracInner u v := by
  let G := dGen m p
  let f (s : ℝ) := diracInner (flow G s u) (flow G s v)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hu := flow_deriv G s u
    have hv := flow_deriv G s v
    refine ((pair_deriv (deriv_left hu) (deriv_left hv)).add
      (pair_deriv (deriv_right hu) (deriv_right hv))).congr_deriv ?_
    have h := d_gen_skew m p (flow G s u) (flow G s v)
    unfold diracInner at h
    rw [add_add_add_comm, h]
    exact add_neg_cancel _
  have hx := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [f, G, flow_zero] using hx

theorem dirac_norm (m : ℝ) (p : Y) (u : DiracSpinor) (t : ℝ) :
    diracDensity (flow (dGen m p) t u) = diracDensity u := by
  have hh := dirac_isometry m p u u t
  rwa [diracInner_self, diracInner_self, Complex.ofReal_inj] at hh

theorem spin_norm_compare (u : DiracSpinor) :
    ‖u‖^2 ≤ diracDensity u ∧ diracDensity u ≤ 4 * ‖u‖^2 := by
  have hl (v : SeedPair) : ‖v‖^2 ≤ normSq v ∧ normSq v ≤ 2 * ‖v‖^2 := by
    rw [normSq, Prod.norm_def]
    rcases le_total ‖v.1‖ ‖v.2‖ with h|h
    · rw [max_eq_right h]
      constructor <;> nlinarith [norm_nonneg v.1]
    · rw [max_eq_left h]
      constructor <;> nlinarith [norm_nonneg v.2]
  obtain ⟨hl1,hu1⟩ := hl u.1
  obtain ⟨hl2,hu2⟩ := hl u.2
  rw [diracDensity, Prod.norm_def]
  rcases le_total ‖u.1‖ ‖u.2‖ with h|h
  · rw [max_eq_right h]; constructor <;> nlinarith [norm_nonneg u.1]
  · rw [max_eq_left h]; constructor <;> nlinarith [norm_nonneg u.2]

theorem dirac_exp_bound (m : ℝ) (p : Y) (t : ℝ) :
    ‖exp (t • dGen m p)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  change ‖flow (dGen m p) t u‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact (spin_norm_compare _).1.trans (by
    rw [dirac_norm, show (2 : ℝ) ^ 2 = 4 by norm_num]; exact (spin_norm_compare _).2)

def curlPair (p : Y) (u : Pol) (a b : Fin 3) : ℂ := p b • u a - p a • u b

def fieldEnergy (p : Y) (v : EM) : ℝ :=
  (∑ a, ‖v.2 a‖^2) + (1/2 : ℝ) * ∑ a, ∑ b, ‖curlPair p v.1 a b‖^2

theorem curlPair_skew (p : Y) (u : Pol) (a b : Fin 3) :
    curlPair p u b a = - curlPair p u a b := by
  simp only [curlPair, neg_sub]

theorem curl_weak (p : Y) (u v : Pol) :
    (∑ a, ∑ b, ⟪curlPair p u a b, curlPair p v a b⟫) =
      2 * ∑ a, ⟪v a, curlSq p u a⟫ := by
  let f := fun a b => p b * ⟪curlPair p u a b, v a⟫
  have he (a b) : ⟪curlPair p u a b, curlPair p v a b⟫ = f a b + f b a := by
    unfold f
    rw [curlPair_skew p u a b, inner_neg_left,
      show curlPair p v a b = p b • v a - p a • v b from rfl, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right]
    ring
  have hf (a) : ⟪v a, curlSq p u a⟫ = ∑ b, f a b := by
    rw [curlSq, inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold f curlPair
    rw [← Complex.real_smul, real_inner_smul_right, real_inner_comm]
    simp only [Complex.real_smul]
  simp only [he, hf, Finset.sum_add_distrib, two_mul]
  exact congrArg (fun z => (∑ a, ∑ b, f a b) + z) Finset.sum_comm

theorem curlPair_deriv (p : Y) (a b : Fin 3) {v : ℝ → EM} {t : ℝ}
    (hv : HasDerivAt v (mRhs p (v t)) t) :
    HasDerivAt (fun s => curlPair p (v s).1 a b) (-curlPair p (v t).2 a b) t := by
  have h := hasDerivAt_pi.mp (deriv_left hv)
  refine (((h a).const_smul (p b)).sub ((h b).const_smul (p a))).congr_deriv ?_
  simp only [mRhs, Pi.neg_apply, smul_neg, curlPair, neg_sub, neg_sub_neg]

theorem fieldEnergy_deriv (p : Y) {v : ℝ → EM} {t : ℝ}
    (hv : HasDerivAt v (mRhs p (v t)) t) :
    HasDerivAt (fun s => fieldEnergy p (v s)) 0 t := by
  have he := HasDerivAt.fun_sum (u := Finset.univ)
    fun a _ => (hasDerivAt_pi.mp (deriv_right hv) a).norm_sq
  have hm := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (curlPair_deriv p a b hv).norm_sq
  refine (he.add (hm.const_mul (1/2))).congr_deriv ?_
  simp only [inner_neg_right, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum, mRhs,
    curl_weak]
  ring

theorem fieldEnergy_conserved (p : Y) (v : EM) (t : ℝ) :
    fieldEnergy p (flow (mGen p) t v) = fieldEnergy p v := by
  have hd (s : ℝ) := fieldEnergy_deriv p (v := fun t => flow (mGen p) t v)
    (flow_deriv (mGen p) s v)
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [flow_zero] using h

theorem fieldEnergy_bounds (p : Y) (v : EM) {F : ℝ} (hp : ∀ a, |p a| ≤ F) :
    ‖v.2‖ ≤ Real.sqrt (fieldEnergy p v) ∧
    Real.sqrt (fieldEnergy p v) ≤ Real.sqrt (3+18*F^2) * ‖v‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
      Real.le_sqrt_of_sq_le ?_
    refine le_trans (Finset.single_le_sum (f := fun b => ‖v.2 b‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) ?_
    exact le_add_of_nonneg_right (by positivity)
  have hF := (abs_nonneg _).trans (hp 0)
  have ha (a : Fin 3) : ‖v.1 a‖ ≤ ‖v‖ := (norm_le_pi_norm _ a).trans (norm_fst_le v)
  have hb (a : Fin 3) : ‖v.2 a‖ ≤ ‖v‖ := (norm_le_pi_norm _ a).trans (norm_snd_le v)
  have hw (a b) : ‖curlPair p v.1 a b‖ ≤ 2 * (F * ‖v‖) := by
    rw [two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_smul, Real.norm_eq_abs]
    · exact mul_le_mul (hp _) (ha _) (norm_nonneg _) hF
    · exact mul_le_mul (hp _) (ha _) (norm_nonneg _) hF
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_⟩
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hb a) 2)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => pow_le_pow_left₀ (norm_nonneg _) (hw a b) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    at h₁ h₂
  unfold fieldEnergy
  linarith

def fieldGrowth (T F : ℝ) := 1 + (1+T) * Real.sqrt (3+18*F^2)

theorem maxwell_exp_bound (p : Y) {F t T : ℝ} (hp : ∀ a, |p a| ≤ F) (ht : |t| ≤ T) :
    ‖exp (t • mGen p)‖ ≤ fieldGrowth T F := by
  have hT := (abs_nonneg t).trans ht
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold fieldGrowth; positivity) fun v => ?_
  let f (s : ℝ) := flow (mGen p) s v
  have he (s : ℝ) : ‖(f s).2‖ ≤ Real.sqrt (3+18*F^2) * ‖v‖ := by
    refine (fieldEnergy_bounds p (f s) hp).1.trans ?_
    rw [show fieldEnergy p (f s) = fieldEnergy p v from fieldEnergy_conserved p v s]
    exact (fieldEnergy_bounds p v hp).2
  have h (s : ℝ) : HasDerivAt (fun z => (f (z*t)).1) (t • (-(f (s*t)).2)) s := by
    have hd : HasDerivAt (fun z => (f z).1) (-(f (s*t)).2) (s*t) :=
      deriv_left (flow_deriv (mGen p) (s*t) v)
    simpa only [one_mul, Function.comp_def] using hd.scomp s ((hasDerivAt_id' s).mul_const t)
  have hs := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s => (f (s*t)).1) (f' := fun s => t • (-(f (s*t)).2))
    (C := T * (Real.sqrt (3+18*F^2) * ‖v‖)) (fun s _ => (h s).hasDerivWithinAt)
    (fun s _ => by
      rw [norm_smul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul ht (he _) (norm_nonneg _) hT)
  rw [one_mul, zero_mul, show f 0 = v from flow_zero _ _] at hs
  change ‖f t‖ ≤ _
  rw [Prod.norm_def, max_le_iff, fieldGrowth]
  have h₁ := norm_le_norm_sub_add (f t).1 v.1
  have h₂ := norm_fst_le v
  constructor
  · nlinarith [mul_nonneg (Real.sqrt_nonneg (3+18*F^2)) (norm_nonneg v)]
  · nlinarith [he t, norm_nonneg v, mul_nonneg hT
      (mul_nonneg (Real.sqrt_nonneg (3+18*F^2)) (norm_nonneg v))]

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Jawne wielomianowe stałe w oszacowaniu wszystkich węzłów

Ten wariant korzysta z zachowania normy i energii. W szczególności nie
podstawia wyrażenia exp(T ‖k‖²) za wzrost propagatora Maxwella.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open NormedSpace

section Duhamel
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem variation (H G : E →L[ℂ] E) {t T M : ℝ} (ht : |t| ≤ T)
    (hH : ∀ s : ℝ, |s| ≤ T → ‖exp (s • H)‖ ≤ M)
    (hG : ∀ s : ℝ, |s| ≤ T → ‖exp (s • G)‖ ≤ M) :
    ‖exp (t • H) - exp (t • G)‖ ≤ M ^ 2 * T * ‖H - G‖ := by
  let A := t • H
  let B := t • G
  have hn : 0 ≤ M := (norm_nonneg _).trans (hH t ht)
  have hc : ‖B-A‖ ≤ T * ‖H-G‖ := by
    rw [norm_sub_rev, show A-B = t • (H-G) by unfold A B; rw [smul_sub], norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hd (s : ℝ) (hs : s ∈ Set.Ico (0:ℝ) 1) :
      ‖exp ((1-s) • A) * (B-A) * exp (s • B)‖ ≤ M^2 * T * ‖H-G‖ := by
    have hl : ‖exp ((1-s) • A)‖ ≤ M := by
      unfold A
      rw [smul_smul]
      apply hH
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hs.1)).trans ht
    have hr : ‖exp (s • B)‖ ≤ M := by
      unfold B
      rw [smul_smul]
      apply hG
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2.le).trans ht
    have hT := (abs_nonneg t).trans ht
    refine (norm_mul_le _ _).trans ((mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul hl hc (norm_nonneg _) hn)) hr (norm_nonneg _)
      (by positivity)).trans_eq ?_)
    ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => exp ((1-s) • A) * exp (s • B))
    (f' := fun s : ℝ => exp ((1-s) • A) * (B-A) * exp (s • B))
    (fun s _ => (exp_segment A B s).hasDerivWithinAt) hd
  rw [norm_sub_rev]
  simpa only [sub_self, zero_smul, exp_zero, one_smul, one_mul, sub_zero, mul_one, A, B] using h

theorem stability_energy (G H : E →L[ℂ] E) (u v : E)
    {t T M C D δ : ℝ} (ht : |t| ≤ T)
    (hH : ∀ s : ℝ, |s| ≤ T → ‖exp (s • H)‖ ≤ M)
    (hG : ∀ s : ℝ, |s| ≤ T → ‖exp (s • G)‖ ≤ M)
    (hop : ‖H-G‖ ≤ C * δ) (hu : ‖v-u‖ ≤ D * δ) :
    ‖flow H t v - flow G t u‖ ≤ (M * D + M^2 * T * C * ‖u‖) * δ := by
  have hn : 0 ≤ M := (norm_nonneg _).trans (hH t ht)
  have hT := (abs_nonneg t).trans ht
  calc
    _ ≤ ‖flow H t v - flow H t u‖ + ‖flow H t u - flow G t u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖exp (t • H) (v-u)‖ + ‖(exp (t • H) - exp (t • G)) u‖ := by
      simp only [flow, map_sub, sub_apply]
    _ ≤ M * (D * δ) + M^2 * T * (C * δ) * ‖u‖ :=
      add_le_add (((exp (t • H)).le_opNorm _).trans (mul_le_mul (hH t ht) hu (norm_nonneg _) hn))
        (((exp (t • H) - exp (t • G)).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right ((variation H G ht hH hG).trans
            (mul_le_mul_of_nonneg_left hop (by positivity))) (norm_nonneg _)))
    _ = _ := by ring

end Duhamel

namespace Data
variable {ι κ : Type}

def linD (d : Data ι κ) (r T : ℝ) (i : ι) := 4 * T * dErr r (d.kd i) * ‖d.spin i‖
def cubM (d : Data ι κ) (T : ℝ) (D : κ → ℝ) (i : κ) :=
  let M := fieldGrowth T ‖freq (d.km i)‖
  M * D i + M^2 * T * mErr (d.km i) * ‖d.em i‖
def linM (d : Data ι κ) (T : ℝ) (i : κ) := fieldGrowth T ‖freq (d.km i)‖ * ‖d.em i‖

theorem estimateD_linear (d : Data ι κ) (m r : ℝ) (N : ℕ) {t T : ℝ} (ht : |t| ≤ T) (i : ι) :
    ‖d.psiN m r N t i - d.psiAmp m t i‖ ≤ d.linD r T i * meshH N := by
  have h := stability_energy (dGen m (freq (d.kd i)))
    (dGen (massN m r N (d.kd i)) (sid N (d.kd i))) (d.spin i) (d.spin i)
    (D := 0) ht (fun s _ => dirac_exp_bound _ _ s) (fun s _ => dirac_exp_bound _ _ s)
    (d_bound m r N (d.kd i)) (by simp)
  norm_num only [mul_zero, zero_add, show (2:ℝ)^2 = 4 by norm_num] at h
  exact h

theorem estimateM_cubic (d : Data ι κ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ T) (i : κ) :
    ‖d.fieldN N v t i - d.fieldAmp t i‖ ≤ d.cubM T D i * meshH N^2 :=
  stability_energy _ _ _ _ ht
    (fun _ hs => maxwell_exp_bound (sim N (d.km i))
      (fun a => (m_sim_abs N (d.km i) a).trans (m_freq_le _ _)) hs)
    (fun _ hs => maxwell_exp_bound _ (m_freq_le (d.km i)) hs)
    (m_bound N (d.km i)) (h i)

theorem sizeM_linear (d : Data ι κ) {t T : ℝ} (ht : |t| ≤ T) (i : κ) :
    ‖d.fieldAmp t i‖ ≤ d.linM T i :=
  ContinuousLinearMap.opNorm_le_iff (show 0 ≤ fieldGrowth T ‖freq (d.km i)‖ by
    have := (abs_nonneg t).trans ht; unfold fieldGrowth; positivity) |>.mp
    (maxwell_exp_bound _ (m_freq_le (d.km i)) ht) (d.em i)

variable [Fintype ι] [Fintype κ]

theorem polynomial_rates (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ T) (x : X N) :
    Rates N (readState N (d.lattice m r N v (t / meshH N)) x)
      (centeredRead N (d.lattice m r N v (t / meshH N)) x)
      (d.limit m t (physCoord N x)) (d.midTarget m N t (physCoord N x))
      (∑ i, d.linD r T i) (∑ i, d.cubM T D i)
      (rawC d.km (d.cubM T D) (d.linM T)) (recC d.km (d.cubM T D) (d.linM T)) := by
  rw [lattice, read_grid, read_average]
  have hA := link_estimates N d.km (fun i => (d.fieldN N v t i).1)
    (fun i => (d.fieldAmp t i).1) (physCoord N x) (d.cubM T D) (d.linM T)
    (fun i => (norm_fst_le (d.fieldN N v t i - d.fieldAmp t i)).trans
      (d.estimateM_cubic N v D h ht i))
    (fun i => (norm_fst_le (d.fieldAmp t i)).trans (d.sizeM_linear ht i))
  have hE := link_estimates N d.km (fun i => (d.fieldN N v t i).2)
    (fun i => (d.fieldAmp t i).2) (physCoord N x) (d.cubM T D) (d.linM T)
    (fun i => (norm_snd_le (d.fieldN N v t i - d.fieldAmp t i)).trans
      (d.estimateM_cubic N v D h ht i))
    (fun i => (norm_snd_le (d.fieldAmp t i)).trans (d.sizeM_linear ht i))
  exact ⟨spin_nonexpanding d.kd _ _ _ _ _ (d.estimateD_linear m r N ht),
    fun a => (hA a).1, fun a => (hE a).1, fun a => (hA a).2.1, fun a => (hE a).2.1,
    fun a => (hA a).2.2, fun a => (hE a).2.2⟩

end Data

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Zmienna pola magnetycznego i dokładne przeniesienie ewolucji

Dla amplitudy (A,E) wprowadzamy (E,B) z B = p × A, po wyjęciu czynnika i.
Zamknięty układ na parze pól jest izometrią w normie euklidesowej.
To pozwala uniknąć dwu dodatkowych potęg T w oszacowaniu perturbacji.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open scoped RealInnerProductSpace
open NormedSpace

def rotor (p : Y) : Pol →L[ℂ] Pol :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u a => p (a+1) • u (a+2) - p (a+2) • u (a+1)
    map_add' := by
      intro u v
      ext a : 1
      simp only [Pi.add_apply, smul_add]
      abel
    map_smul' := by
      intro c u
      ext a : 1
      simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_comm c] }

theorem rotor_apply (p : Y) (u : Pol) (a : Fin 3) :
    rotor p u a = p (a+1) • u (a+2) - p (a+2) • u (a+1) := rfl

theorem rotor_square (p : Y) (u : Pol) :
    -(rotor p (rotor p u)) = curlSq p u := by
  funext a
  fin_cases a <;> norm_num [rotor_apply, curlSq, Fin.sum_univ_three, Complex.real_smul,
    Fin.add_def] <;> ring

theorem rotor_sub (p q : Y) (u : Pol) :
    rotor p u - rotor q u = rotor (p-q) u := by
  funext a
  simp only [rotor_apply, Pi.sub_apply, sub_smul]
  abel

theorem rotor_bound (p : Y) (u : Pol) {F : ℝ} (hp : ∀ a, |p a| ≤ F) :
    ‖rotor p u‖ ≤ 2 * F * ‖u‖ := by
  have hf := (abs_nonneg _).trans (hp 0)
  rw [two_mul, add_mul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  rw [rotor_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [norm_smul, Real.norm_eq_abs] <;>
    exact mul_le_mul (hp _) (norm_le_pi_norm u _) (norm_nonneg _) hf

def transport (p : Y) : EM →L[ℂ] EM :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => (u.2, rotor p u.1)
    map_add' := by intro x y; simp
    map_smul' := by intro c x; simp }

def ebGen (p : Y) : EM →L[ℂ] EM :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (-(rotor p v.2), -(rotor p v.1))
    map_add' := by intro x y; simp [add_comm]
    map_smul' := by intro c x; simp }

theorem transport_apply (p : Y) (u : EM) : transport p u = (u.2, rotor p u.1) := rfl

theorem ebGen_apply (p : Y) (v : EM) :
    ebGen p v = (-(rotor p v.2), -(rotor p v.1)) := rfl

theorem field_flow (p : Y) (u : EM) (t : ℝ) :
    transport p (flow (mGen p) t u) = flow (ebGen p) t (transport p u) := by
  have h : SemiconjBy (transport p) (t • mGen p) (t • ebGen p) := by
    have hr (w : EM) : transport p (t • w) = t • transport p w :=
      ((transport p).restrictScalars ℝ).map_smul t w
    apply ContinuousLinearMap.ext
    intro v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, smul_apply, hr]
    simp only [transport_apply, mGen_apply, ebGen_apply, mRhs, map_neg, rotor_square]
  let := NormedAlgebra.restrictScalars ℚ ℝ (EM →L[ℂ] EM)
  exact DFunLike.congr_fun h.exp_right.eq u

theorem rotor_skew (p : Y) (u v : Pol) :
    (∑ a, ⟪u a, rotor p v a⟫) + (∑ a, ⟪v a, rotor p u a⟫) = 0 := by
  simp only [rotor_apply, inner_sub_right, real_inner_smul_right]
  conv_lhs =>
    rhs
    arg 2
    ext a
    rw [real_inner_comm (u (a+2)) (v a), real_inner_comm (u (a+1)) (v a)]
  norm_num [Fin.sum_univ_three, Fin.add_def]
  ring

def ebNorm (u : EM) : ℝ := (∑ a, ‖u.1 a‖^2) + ∑ a, ‖u.2 a‖^2

theorem field_isometry (p : Y) (u : EM) (t : ℝ) :
    ebNorm (flow (ebGen p) t u) = ebNorm u := by
  let f (s : ℝ) := flow (ebGen p) s u
  have hd (s : ℝ) : HasDerivAt (fun z => ebNorm (f z)) 0 s := by
    have d := flow_deriv (ebGen p) s u
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      (hasDerivAt_pi.mp (deriv_left d) a).norm_sq).add
      (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
        (hasDerivAt_pi.mp (deriv_right d) a).norm_sq)).congr_deriv ?_
    simp only [ebGen_apply, Pi.neg_apply, inner_neg_right, mul_neg,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    linarith [rotor_skew p (flow (ebGen p) s u).1 (flow (ebGen p) s u).2]
  have hw := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [f, flow_zero] using hw


theorem ebNorm_bounds (u : EM) : ‖u‖^2 ≤ ebNorm u ∧ ebNorm u ≤ 6 * ‖u‖^2 := by
  have one (v : Pol) : ‖v‖^2 ≤ (∑ a, ‖v a‖^2) ∧ (∑ a, ‖v a‖^2) ≤ 3 * ‖v‖^2 := by
    constructor
    · have h := Finset.sum_nonneg (s := Finset.univ) (fun a => fun _ => sq_nonneg ‖v a‖)
      rw [← Real.le_sqrt (norm_nonneg _) h]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
        Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun b => ‖v b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    · have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v a) 2)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] using h
  obtain ⟨hl,hu⟩ := one u.1
  obtain ⟨hl',hu'⟩ := one u.2
  rw [ebNorm, Prod.norm_def]
  rcases le_total ‖u.1‖ ‖u.2‖ with h|h
  · rw [max_eq_right h]; constructor <;> nlinarith [norm_nonneg u.1]
  · rw [max_eq_left h]; constructor <;> nlinarith [norm_nonneg u.2]

theorem eb_exp_bound (p : Y) (t : ℝ) :
    ‖exp (t • ebGen p)‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  change ‖flow (ebGen p) t u‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (ebNorm_bounds _).1.trans ?_
  rw [field_isometry]
  nlinarith [(ebNorm_bounds u).2, sq_nonneg ‖u‖]

theorem transport_bound (p : Y) (u : EM) {F : ℝ} (hp : ∀ a, |p a| ≤ F) :
    ‖transport p u‖ ≤ (1+2*F) * ‖u‖ := by
  have hf := (abs_nonneg _).trans (hp 0)
  rw [transport_apply, Prod.norm_def, max_le_iff, add_mul, one_mul]
  exact ⟨(norm_snd_le u).trans (le_add_of_nonneg_right (by positivity)),
    (rotor_bound _ _ hp).trans ((mul_le_mul_of_nonneg_left (norm_fst_le u)
      (by positivity : 0 ≤ 2*F)).trans (le_add_of_nonneg_left (norm_nonneg _)))⟩

theorem eb_perturb (q p : Y) {δ : ℝ} (h : ∀ a, |q a - p a| ≤ δ) :
    ‖ebGen q - ebGen p‖ ≤ 2 * δ := by
  have hd := (abs_nonneg _).trans (h 0)
  have he (a : Fin 3) : |(q-p) a| ≤ δ := h a
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [sub_apply, ebGen_apply, ebGen_apply, Prod.norm_def, max_le_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, neg_sub_neg]
  rw [norm_sub_rev (rotor p u.2), norm_sub_rev (rotor p u.1), rotor_sub, rotor_sub]
  exact ⟨(rotor_bound _ _ he).trans (mul_le_mul_of_nonneg_left (norm_snd_le u) (by positivity)),
    (rotor_bound _ _ he).trans (mul_le_mul_of_nonneg_left (norm_fst_le u) (by positivity))⟩

theorem eb_init (q p : Y) (u v : EM) {F D U δ : ℝ} (hq : ∀ a, |q a| ≤ F)
    (hu : ∀ a, |q a - p a| ≤ U * δ) (hv : ‖v-u‖ ≤ D * δ) :
    ‖transport q v - transport p u‖ ≤ ((1+2*F) * D + 2 * U * ‖u‖) * δ := by
  have hf := (abs_nonneg _).trans (hq 0)
  have hd := (abs_nonneg _).trans (hu 0)
  have he (a : Fin 3) : |(q-p) a| ≤ U * δ := hu a
  have hi : ‖transport q u - transport p u‖ ≤ 2 * (U * δ) * ‖u‖ := by
    rw [transport_apply, transport_apply, Prod.norm_def, max_le_iff]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, rotor_sub]
    exact ⟨by positivity, (rotor_bound _ _ he).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) (by positivity))⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (transport q u) _).trans ?_
  rw [← map_sub, show ((1+2*F) * D + 2 * U * ‖u‖) * δ =
    (1+2*F) * (D*δ) + 2*(U*δ) * ‖u‖ by ring]
  exact add_le_add ((transport_bound _ _ hq).trans (mul_le_mul_of_nonneg_left hv
    (by positivity))) hi

def ebCost (F U D V T : ℝ) := 3 * ((1+2*F)*D + 2*U*V) + 18*T*U*((1+2*F)*V)

theorem eb_comparison (q p : Y) (u v : EM) {F D U δ t T : ℝ}
    (hp : ∀ a, |p a| ≤ F) (hq : ∀ a, |q a| ≤ F) (hu : ∀ a, |q a - p a| ≤ U * δ)
    (hv : ‖v-u‖ ≤ D * δ) (ht : |t| ≤ T) :
    ‖transport q (flow (mGen q) t v) - transport p (flow (mGen p) t u)‖ ≤
      ebCost F U D ‖u‖ T * δ := by
  rw [field_flow, field_flow]
  have h : ‖ebGen q - ebGen p‖ ≤ 2 * U * δ :=
    (eb_perturb q p hu).trans_eq (mul_assoc 2 U δ).symm
  have hi := stability_energy _ _ _ _ ht (fun s _ => eb_exp_bound q s)
    (fun s _ => eb_exp_bound p s) h (eb_init q p u v hq hu hv)
  have hd := (abs_nonneg _).trans (hu 0)
  have hT := (abs_nonneg _).trans ht
  refine hi.trans ?_
  rw [ebCost, add_mul _ _ δ, add_mul _ _ δ, show 3^2*T*(2*U)*‖transport p u‖*δ =
    18*T*(U*δ)*‖transport p u‖ by ring,
    show 18*T*U*((1+2*F)*‖u‖)*δ = 18*T*(U*δ)*((1+2*F)*‖u‖) by ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (transport_bound p u hp) (by positivity))

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Odtwarzanie potencjału z danych podłużnych i magnetycznych

Aktualny potencjał odzyskujemy używając wyłącznie częstości ciągłej p.
Nie dzielimy przez częstość dyskretną, która może się zerować przez aliasing.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open scoped RealInnerProductSpace
open NormedSpace

def waveSq (p : Y) := ∑ a, p a ^ 2

theorem waveSq_pos {p : Y} (h : p ≠ 0) : 0 < waveSq p := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (sq_pos_of_ne_zero ha)
    (Finset.single_le_sum (f := fun b => p b^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))

theorem resolve_potential (p : Y) (u : Pol) (a : Fin 3) :
    (waveSq p : ℂ) * u a = (p a : ℂ) * longitudinal p u - rotor p (rotor p u) a := by
  have hh := congrFun (rotor_square p u) a
  rw [Pi.neg_apply] at hh
  rw [sub_eq_add_neg, hh, waveSq, longitudinal, curlSq, Complex.ofReal_sum,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [Complex.ofReal_pow]; ring

theorem potential_bound (p : Y) (u : Pol) {F B L : ℝ} (hn : p ≠ 0)
    (hp : ∀ a, |p a| ≤ F) (hb : ‖rotor p u‖ ≤ B) (hl : ‖longitudinal p u‖ ≤ L) :
    ‖u‖ ≤ (F*L + 2*F*B) / waveSq p := by
  have hf := (abs_nonneg _).trans (hp 0)
  have hB := (norm_nonneg _).trans hb
  have hL := (norm_nonneg _).trans hl
  have hw := waveSq_pos hn
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  rw [le_div_iff₀ hw, mul_comm, ← Real.norm_of_nonneg hw.le, ← Complex.norm_real,
    ← norm_mul, resolve_potential]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hp _) hl (norm_nonneg _) hf
  · exact (norm_le_pi_norm _ a).trans ((rotor_bound _ _ hp).trans
      (mul_le_mul_of_nonneg_left hb (by positivity)))

theorem long_affine (p : Y) (u : EM) (t : ℝ) :
    longitudinal p (flow (mGen p) t u).1 =
      longitudinal p u.1 - (t:ℂ) * longitudinal p u.2 := by
  let v (s : ℝ) := flow (mGen p) s u
  have hv (s : ℝ) : HasDerivAt v (mRhs p (v s)) s := flow_deriv (mGen p) s u
  let f (s : ℝ) := longitudinal p (v s).1 + (s:ℂ) * longitudinal p u.2
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hc : longitudinal p (v s).2 = longitudinal p u.2 := by
      rw [longitudinal_conserved p v hv, show v 0 = u from flow_zero _ _]
    have hc' : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 s := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' s).ofReal_comp
    refine ((HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
      (hasDerivAt_pi.mp (deriv_left (hv s)) a).const_mul (p a : ℂ))).add
      (hc'.mul_const (longitudinal p u.2))).congr_deriv ?_
    simp only [mRhs, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, one_mul]
    change -longitudinal p (v s).2 + longitudinal p u.2 = 0
    rw [hc, neg_add_cancel]
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [eq_sub_iff_add_eq]
  simpa only [f, v, flow_zero, Complex.ofReal_zero, zero_mul, add_zero] using h

theorem long_dist (p q : Y) (u v : Pol) {F δ : ℝ}
    (hp : ∀ a, |p a| ≤ F) (hd : ∀ a, |q a - p a| ≤ δ) :
    ‖longitudinal q v - longitudinal p u‖ ≤ 3 * (F * ‖v-u‖ + δ * ‖v‖) := by
  have hf := (abs_nonneg _).trans (hp 0)
  have he := (abs_nonneg _).trans (hd 0)
  have h (a : Fin 3) :
      ‖(q a:ℂ)*v a - (p a:ℂ)*u a‖ ≤ F * ‖v-u‖ + δ * ‖v‖ := by
    rw [show (q a:ℂ)*v a - (p a:ℂ)*u a =
      (p a:ℂ)*(v-u) a + ((q a-p a:ℝ):ℂ)*v a by rw [Pi.sub_apply, Complex.ofReal_sub]; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    · exact mul_le_mul (hp a) (norm_le_pi_norm _ _) (norm_nonneg _) hf
    · exact mul_le_mul (hd a) (norm_le_pi_norm _ _) (norm_nonneg _) he
  rw [longitudinal, longitudinal, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    using Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)

theorem long_sub (p : Y) (u v : Pol) :
    longitudinal p (u-v) = longitudinal p u - longitudinal p v := by
  simp only [longitudinal, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]


/-- Wpływ początkowej różnicy współczynników i pędów na składową podłużną. -/
theorem long_difference (p q : Y) (u v : EM) {F D U V δ t T : ℝ}
    (hp : ∀ a, |p a| ≤ F) (hu : ∀ a, |q a - p a| ≤ U * δ)
    (hv : ‖v-u‖ ≤ D * δ) (hw : ‖v‖ ≤ V) (ht : |t| ≤ T) :
    ‖longitudinal q (flow (mGen q) t v).1 - longitudinal p (flow (mGen p) t u).1‖ ≤
      3 * (F * D + U * V) * (1 + T) * δ := by
  have hf := (abs_nonneg _).trans (hp 0)
  have he := (abs_nonneg _).trans (hu 0)
  have hn := (abs_nonneg _).trans ht
  have h (x y : Pol) (hxy : ‖y-x‖ ≤ D*δ) (hy : ‖y‖ ≤ V) :
      ‖longitudinal q y - longitudinal p x‖ ≤ 3 * (F * D + U * V) * δ := by
    refine (long_dist p q x y hp hu).trans ?_
    rw [show 3 * (F * D + U * V) * δ = 3 * (F * (D*δ) + U*δ*V) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hxy hf)
      (mul_le_mul_of_nonneg_left hy he)) (by norm_num)
  rw [long_affine, long_affine, sub_sub_sub_comm, ← mul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show 3 * (F * D + U * V) * (1 + T) * δ =
    3 * (F * D + U * V) * δ + T * (3 * (F * D + U * V) * δ) by ring]
  exact add_le_add (h _ _ ((norm_fst_le (v-u)).trans hv) ((norm_fst_le v).trans hw))
    (mul_le_mul ht (h _ _ ((norm_snd_le (v-u)).trans hv) ((norm_snd_le v).trans hw))
      (norm_nonneg _) hn)

theorem reconstruction_errors (p q : Y) (u v : Pol) {F U δ A B L : ℝ}
    (hu : ∀ a, |q a - p a| ≤ U * δ)
    (hp : ∀ a, |p a| ≤ F) (hv : ‖v‖ ≤ A)
    (hb : ‖rotor q v - rotor p u‖ ≤ B) (hl : ‖longitudinal q v - longitudinal p u‖ ≤ L)
    (hn : p ≠ 0) :
    ‖v-u‖ ≤ (F * (3 * (U*δ) * A + L) + 2*F * (2 * (U*δ) * A + B)) / waveSq p := by
  have he := (abs_nonneg _).trans (hu 0)
  refine potential_bound p (v-u) hn hp ?_ ?_
  · rw [map_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (rotor q v) _).trans (add_le_add ?_ hb)
    rw [norm_sub_rev, rotor_sub]
    exact (rotor_bound _ _ (show ∀ a, |(q-p) a| ≤ U*δ from hu)).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
  · rw [long_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (longitudinal q v) _).trans (add_le_add ?_ hl)
    rw [norm_sub_rev]
    have h := long_dist p q v v hp hu
    rw [sub_self, norm_zero, mul_zero, zero_add, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv (by positivity))

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Jawna granica błędu potencjału i pola liniowa w czasie

Dla p = ω(k), q = 2 sin(hp/2)/h błędy są ograniczone przez C (1+T) h²
bez założenia poprzeczności. Używamy rozkładu potencjału na składowe
podłużną i poprzeczną oraz liniowego układu dla E i p × A.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open scoped RealInnerProductSpace
open NormedSpace

def amplification (F : ℝ) := 1 + Real.sqrt (3+18*F^2)

theorem flow_max (p : Y) (v : EM) {F t T V : ℝ} (hp : ∀ a, |p a| ≤ F)
    (ht : |t| ≤ T) (hv : ‖v‖ ≤ V) :
    ‖flow (mGen p) t v‖ ≤ amplification F * V * (1+T) := by
  have hn := (abs_nonneg _).trans ht
  have h : ‖exp (t • mGen p)‖ ≤ amplification F * (1+T) := by
    refine (maxwell_exp_bound p hp ht).trans ?_
    unfold fieldGrowth amplification
    linarith
  rw [mul_right_comm]
  exact ((exp (t • mGen p)).le_opNorm v).trans
    (mul_le_mul h hv (norm_nonneg _) (by unfold amplification; positivity))

/-- Stała dla pojedynczej pary amplitud. -/
def ebSlope (F U D V : ℝ) := ebCost F U D V 1

theorem ebSlope_bound {F U D V T : ℝ} (hf : 0 ≤ F) (hu : 0 ≤ U) (hd : 0 ≤ D)
    (hv : 0 ≤ V) (ht : 0 ≤ T) :
    ebCost F U D V T ≤ ebSlope F U D V * (1+T) := by
  unfold ebSlope ebCost
  have ha : 0 ≤ 3 * ((1+2*F)*D + 2*U*V) * T := by positivity
  have hb : 0 ≤ 18*U*((1+2*F)*V) := by positivity
  linarith

def aSlope (p : Y) (F U D V : ℝ) :=
  let Z := amplification F * (V+D)
  let L := 3 * (F*D + U * (V+D))
  (F * (3*U*Z + L) + 2*F * (2*U*Z + ebSlope F U D V)) / waveSq p

/-- Osobne oszacowanie dla zerowego wektora fali. -/
def mSlope (p : Y) (F U D V : ℝ) :=
  if p = 0 then amplification F * D else max (aSlope p F U D V) (ebSlope F U D V)

theorem nonzero_error (p q : Y) (u v : EM) {F D U δ t T : ℝ}
    (hn : p ≠ 0) (hp : ∀ a, |p a| ≤ F) (hq : ∀ a, |q a| ≤ F)
    (hu : ∀ a, |q a - p a| ≤ U * δ)
    (hv : ‖v-u‖ ≤ D * δ) (ht : |t| ≤ T) (hd : 0 ≤ D) (hw : 0 ≤ U)
    (hδ : 0 ≤ δ) (hb : δ ≤ 1) :
    ‖flow (mGen q) t v - flow (mGen p) t u‖ ≤
      mSlope p F U D ‖u‖ * (1+T) * δ := by
  have hf := (abs_nonneg _).trans (hp 0)
  have he := (abs_nonneg _).trans ht
  have hV : ‖v‖ ≤ ‖u‖ + D := (norm_le_norm_sub_add v u).trans
    (by linarith [hv.trans (mul_le_of_le_one_right hd hb)])
  have ht' := eb_comparison q p u v hp hq hu hv ht
  have hs := ht'.trans (mul_le_mul_of_nonneg_right
    (ebSlope_bound hf hw hd (norm_nonneg u) he) hδ)
  rw [mSlope, ite_eq_right hn, max_mul_of_nonneg _ _ (by positivity : 0 ≤ 1+T),
    max_mul_of_nonneg _ _ hδ, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  refine max_le_max ?_ ((norm_fst_le _).trans hs)
  have hA := (norm_fst_le _).trans (flow_max q v hq ht hV)
  have hB := (norm_snd_le _).trans hs
  have hL := long_difference p q u v hp hu hv hV ht
  refine (reconstruction_errors p q _ _ hu hp hA hB hL hn).trans_eq ?_
  unfold aSlope
  ring

def meshDrift (k : K) := ‖freq k‖ ^ 3 / 24

def linearM (k : K) (u : EM) (D : ℝ) :=
  mSlope (freq k) ‖freq k‖ (meshDrift k) D ‖u‖

theorem maxwell_linear_time (N : ℕ) (k : K) (u v : EM) {D t T : ℝ}
    (hv : ‖v-u‖ ≤ D * meshH N ^ 2) (ht : |t| ≤ T) :
    ‖flow (mGen (sim N k)) t v - flow (mGen (freq k)) t u‖ ≤
      linearM k u D * (1+T) * meshH N ^ 2 := by
  have hh := hpos N
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hv) (by positivity)
  have hq (a : Fin 3) : |sim N k a| ≤ ‖freq k‖ :=
    (m_sim_abs N k a).trans (m_freq_le _ _)
  by_cases hn : freq k = 0
  · have hz : sim N k = freq k := by
      funext a
      simp only [sim, angle, hn, Pi.zero_apply, mul_zero, zero_div, Real.sin_zero]
    rw [hz, linearM, mSlope, ite_eq_left hn, flow, flow, ← map_sub]
    refine (flow_max (freq k) (v-u) (m_freq_le k) ht hv).trans_eq ?_
    ring
  · exact nonzero_error _ _ _ _ hn (m_freq_le k) hq (m_sim_sub N k) hv ht hd
      (show 0 ≤ ‖freq k‖ ^ 3 / 24 by positivity) (sq_nonneg _) (pow_le_one₀ hh.le (hle N))

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Jednostajna zbieżność również na przedziałach rosnących z N

Pierwotny odczyt L6 działa przy T(N) h → 0. Dla samych pól Maxwella na
środkach łączy lub po centrowaniu wystarcza T(N) h² → 0. Tak długo działa
również pełny odczyt centrowany przy zerowym współczynniku Wilsona.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open Filter Topology
open SeedCore.L4_DiracWilsonWellPosed (State)

def Window (T : ℕ → ℝ) (read : (N : ℕ) → State (uniformDims N) → X N → Sample)
    (f : (N : ℕ) → ℝ → State (uniformDims N)) (g : ℝ → Y → Sample) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ N ≥ j, ∀ t : ℝ, |t| ≤ T N →
    ∀ x : X N, dist (read N (f N (t/meshH N)) x) (g t (physCoord N x)) < ε

namespace Data
variable {ι κ : Type}

def linField (d : Data ι κ) (D : κ → ℝ) (i : κ) :=
  linearM (d.km i) (d.em i) (D i)
def baseAmp (d : Data ι κ) (i : κ) :=
  amplification ‖freq (d.km i)‖ * ‖d.em i‖
def baseSpin (d : Data ι κ) (r : ℝ) (i : ι) := d.linD r 1 i

theorem linD_estimate (d : Data ι κ) (m r : ℝ) (N : ℕ) {t T : ℝ} (ht : |t| ≤ T) (i : ι) :
    ‖d.psiN m r N t i - d.psiAmp m t i‖ ≤ d.baseSpin r i * (1+T) * meshH N := by
  refine (d.estimateD_linear m r N ht i).trans (mul_le_mul_of_nonneg_right ?_ (hpos N).le)
  unfold baseSpin linD
  have hh := mul_nonneg (dErr_nonneg r (d.kd i)) (norm_nonneg (d.spin i))
  linarith

theorem linD_zero (d : Data ι κ) (m : ℝ) (N : ℕ) {t T : ℝ} (ht : |t| ≤ T) (i : ι) :
    ‖d.psiN m 0 N t i - d.psiAmp m t i‖ ≤ d.baseSpin 0 i * (1+T) * meshH N ^ 2 := by
  have hd := d_bound_split m 0 N (d.kd i)
  simp only [DSwilsonErr, abs_zero, zero_mul, add_zero] at hd
  have h := stability_energy _ _ (d.spin i) (d.spin i) (D := 0) ht
    (fun s _ => dirac_exp_bound _ _ s) (fun s _ => dirac_exp_bound _ _ s) hd (by simp)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  simp only [baseSpin, linD, dErr, DSwilsonErr, abs_zero, zero_mul, add_zero, mul_zero, zero_add]
  have h₀ : 0 ≤ DSkinErr (d.kd i) * ‖d.spin i‖ := by unfold DSkinErr; positivity
  linarith

variable [Fintype ι] [Fintype κ]

theorem time_rates (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ T) (x : X N) :
    Rates N (readState N (d.lattice m r N v (t / meshH N)) x)
      (centeredRead N (d.lattice m r N v (t / meshH N)) x)
      (d.limit m t (physCoord N x)) (d.midTarget m N t (physCoord N x))
      ((∑ i, d.baseSpin r i) * (1+T)) ((∑ i, d.linField D i) * (1+T))
      (rawC d.km (d.linField D) d.baseAmp * (1+T))
      (recC d.km (d.linField D) d.baseAmp * (1+T)) := by
  rw [lattice, read_grid, read_average]
  have hm (i : κ) : ‖d.fieldN N v t i - d.fieldAmp t i‖ ≤ d.linField D i * (1+T) * meshH N ^ 2 :=
    maxwell_linear_time N (d.km i) (d.em i) (v i) (h i) ht
  have hb (i : κ) : ‖d.fieldAmp t i‖ ≤ d.baseAmp i * (1+T) :=
    flow_max _ (d.em i) (m_freq_le (d.km i)) ht le_rfl
  let c := fun i => d.linField D i * (1+T)
  let b := fun i => d.baseAmp i * (1+T)
  have hc : rawC d.km (d.linField D) d.baseAmp * (1+T) = rawC d.km c b := by
    simp only [rawC, c, b, Finset.sum_mul, add_mul, mul_assoc]
  have hca : recC d.km (d.linField D) d.baseAmp * (1+T) = recC d.km c b := by
    simp only [recC, c, b, Finset.sum_mul, add_mul, mul_assoc]
  have hA := link_estimates N d.km (fun i => (d.fieldN N v t i).1)
    (fun i => (d.fieldAmp t i).1) (physCoord N x) c b
    (fun i => (norm_fst_le (d.fieldN N v t i - d.fieldAmp t i)).trans (hm i))
    (fun i => (norm_fst_le (d.fieldAmp t i)).trans (hb i))
  have hE := link_estimates N d.km (fun i => (d.fieldN N v t i).2)
    (fun i => (d.fieldAmp t i).2) (physCoord N x) c b
    (fun i => (norm_snd_le (d.fieldN N v t i - d.fieldAmp t i)).trans (hm i))
    (fun i => (norm_snd_le (d.fieldAmp t i)).trans (hb i))
  rw [hc, hca, Finset.sum_mul, Finset.sum_mul]
  exact ⟨spin_nonexpanding d.kd _ _ _ (fun i => d.baseSpin r i * (1+T)) _
    (d.linD_estimate m r N ht), fun a => (hA a).1, fun a => (hE a).1,
    fun a => (hA a).2.1, fun a => (hE a).2.1, fun a => (hA a).2.2, fun a => (hE a).2.2⟩

end Data

theorem small_window {T δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto (fun n => T n * δ n) atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun N => C * (1+T N) * δ N) atTop (𝓝 0) := by
  have hh := (hd.add ht).const_mul C
  simp only [add_zero, mul_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n => by ring)

theorem hlim_sq : Tendsto (fun n => meshH n ^ 2) atTop (𝓝 0) := by
  simpa using hlim.pow 2

namespace Data
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem growing (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T : ℕ → ℝ) (ht : Tendsto (fun N => T N * meshH N) atTop (𝓝 0)) :
    Window T readState (fun N => d.lattice m r N (v N)) (d.limit m) := by
  intro ε he
  let c := max (∑ i, d.baseSpin r i) (rawC d.km (d.linField D) d.baseAmp)
  obtain ⟨j,hj⟩ := eventually_atTop.1
    (h.and ((small_window hlim ht c).eventually (gt_mem_nhds he)))
  refine ⟨j,fun N hN t hut x => ?_⟩
  have hr := (d.time_rates m r N (v N) D (hj N hN).1 hut x).total
  rw [← max_mul_of_nonneg _ _ (by linarith [(abs_nonneg t).trans hut] : 0 ≤ 1+T N)] at hr
  exact hr.trans_lt (hj N hN).2

theorem growing_maxwell (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T : ℕ → ℝ) (ht : Tendsto (fun N => T N * meshH N^2) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ N ≥ j, ∀ t : ℝ, |t| ≤ T N → ∀ x : X N,
      dist (readState N (d.lattice m r N (v N) (t/meshH N)) x).2
        (d.midTarget m N t (physCoord N x)) < ε ∧
      dist (centeredRead N (d.lattice m r N (v N) (t/meshH N)) x).2
        (d.limit m t (physCoord N x)).2 < ε := by
  intro ε he
  have hm := small_window hlim_sq ht (∑ i, d.linField D i)
  have ha := small_window hlim_sq ht (recC d.km (d.linField D) d.baseAmp)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (h.and
    ((hm.eventually (gt_mem_nhds he)).and (ha.eventually (gt_mem_nhds he))))
  refine ⟨j,fun N hN t hut x => ?_⟩
  have hr := (d.time_rates m r N (v N) D (hj N hN).1 hut x).maxwell
  exact ⟨hr.1.trans_lt (hj N hN).2.1, hr.2.1.trans_lt (hj N hN).2.2⟩

theorem growing_centered_zero (d : Data ι κ) (m : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T : ℕ → ℝ) (ht : Tendsto (fun N => T N * meshH N^2) atTop (𝓝 0)) :
    Window T centeredRead (fun N => d.lattice m 0 N (v N)) (d.limit m) := by
  intro ε he
  have hc := small_window hlim_sq ht (∑ i, d.baseSpin 0 i)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds he))
  obtain ⟨l,hl⟩ := d.growing_maxwell m 0 v D h T ht ε he
  refine ⟨max l j,fun N hN t hut x => ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  obtain ⟨hNl,hNj⟩ := max_le_iff.mp hN
  refine ⟨lt_of_le_of_lt ?_ (show (∑ i, d.baseSpin 0 i) * (1+T N) * meshH N^2 < ε from hj N hNj),
    (hl N hNl t hut x).2⟩
  change dist (centeredRead N (d.lattice m 0 N (v N) (t/meshH N)) x).1
    (d.limit m t (physCoord N x)).1 ≤ (∑ i, d.baseSpin 0 i) * (1+T N) * meshH N^2
  rw [lattice, read_average, Finset.sum_mul]
  exact spin_nonexpanding d.kd _ _ _ (fun i => d.baseSpin 0 i * (1+T N)) _
    (d.linD_zero m N hut)

end Data

end SeedCore.L6_LinearContinuum.Fourier
end

/-! ## Jednostajna rekonstrukcja komórkowa na torusie -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State diracMaxwell_global_well_posed)
open Filter Topology

def wrap (y : Y) : Y := fun a => Int.fract (y a)

theorem wrap_mem (y : Y) : Cell (wrap y) :=
  fun a => ⟨Int.fract_nonneg (y a), Int.fract_lt_one (y a)⟩

theorem wrap_periodic {Z : Type} (f : Y → Z)
    (h : ∀ y a, f (Function.update y a (y a+1)) = f y) (y : Y) :
    f (wrap y) = f y := by
  have H (z : Y) (a : Fin 3) : f (Function.update z a (Int.fract (z a))) = f z := by
    have hp : Function.Periodic (fun s => f (Function.update z a s)) 1 := by
      intro s
      simpa only [Function.update_self, Function.update_idem] using h (Function.update z a s) a
    have hf := (hp.int_mul ⌊z a⌋).sub_eq (z a)
    simpa only [mul_one, Function.update_eq_self, Int.fract] using hf
  let z₀ := Function.update y 0 (Int.fract (y 0))
  let z₁ := Function.update z₀ 1 (Int.fract (z₀ 1))
  have hw : wrap y = Function.update z₁ 2 (Int.fract (z₁ 2)) := by
    funext a
    fin_cases a <;> simp [wrap,z₀,z₁]
  exact (congrArg f hw).trans ((H z₁ 2).trans ((H z₀ 1).trans (H y 0)))

def reconstructT (f : (N : ℕ) → ℝ → State (uniformDims N)) (N : ℕ) (t : ℝ) (y : Y) : Sample :=
  readState N (f N (t/meshH N)) (cellNode N (wrap y) (wrap_mem y))

theorem AllNodes.torus {f : (N : ℕ) → ℝ → State (uniformDims N)} {g : ℝ → Y → Sample}
    (h : AllNodes f g) (hj : Continuous (fun z : ℝ × Y => g z.1 z.2))
    (hp : ∀ t y a, g t (Function.update y a (y a+1)) = g t y)
    (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ j : ℕ, ∀ N ≥ j, ∀ t : ℝ, |t| ≤ T → ∀ y, dist (reconstructT f N t y) (g t y) < ε := by
  have hc : IsCompact (Set.Icc (-T) T ×ˢ Set.Icc (0:Y) (1:Y)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hj.continuousOn) (ε/2) (half_pos hε)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hd))
  obtain ⟨l,hl⟩ := h T (ε/2) hT (half_pos hε)
  refine ⟨max k l,fun N hN t ht y => ?_⟩
  let x := cellNode N (wrap y) (wrap_mem y)
  have hy := wrap_mem y
  have hxy := cellNode_dist N (wrap y) hy
  obtain ⟨hNk,hNl⟩ := max_le_iff.mp hN
  have hu := hδ (t,physCoord N x) ⟨abs_le.mp ht, node_bounds N x⟩ (t,wrap y)
    ⟨abs_le.mp ht, fun a => (hy a).1,fun a => (hy a).2.le⟩
    (by rw [Prod.dist_eq, dist_self];exact max_lt hd (hxy.trans_lt (hk N hNk)))
  rw [← wrap_periodic (g t) (hp t) y]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hl N hNl t ht x) hu).trans_eq (add_halves ε))

namespace Data
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem limit_periodic (d : Data ι κ) (m t : ℝ) (y : Y) (a : Fin 3) :
    d.limit m t (Function.update y a (y a+1)) = d.limit m t y := by
  have h := d.pde m
  exact Prod.ext (h.periodic_psi t y a) (Prod.ext (funext fun b => h.periodic_A t b y a)
    (funext fun b => h.periodic_E t b y a))

theorem uniform_torus (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ j : ℕ, ∀ N ≥ j, ∀ t : ℝ, |t| ≤ T → ∀ y,
      dist (reconstructT (fun n => d.lattice m r n (v n)) N t y) (d.limit m t y) < ε :=
  (d.uniform m r v D h).torus (d.pde m).joint (d.limit_periodic m) T ε hT hε

end Data

end SeedCore.L6_LinearContinuum.Fourier
end

namespace SeedCore.L6_LinearContinuum

/-! ## Audyt zależności -/

#print axioms Fourier.exp_bound
#print axioms Fourier.exp_segment
#print axioms Fourier.exp_difference
#print axioms Fourier.flow
#print axioms Fourier.flow_zero
#print axioms Fourier.flow_deriv
#print axioms Fourier.flow_continuous
#print axioms Fourier.flow_add
#print axioms Fourier.flow_size
#print axioms Fourier.stability
#print axioms Fourier.flow_stability
#print axioms Fourier.hle
#print axioms Fourier.hlim
#print axioms Fourier.norm_rot_one
#print axioms Fourier.phase_norm
#print axioms Fourier.phase_shift
#print axioms Fourier.phase_period
#print axioms Fourier.phase_mid
#print axioms Fourier.phase_deriv
#print axioms Fourier.phase_continuous
#print axioms Fourier.sample_angle
#print axioms Fourier.sample_phase
#print axioms Fourier.wave_preceding
#print axioms Fourier.gridSpin_eval
#print axioms Fourier.gridLink_eval
#print axioms Fourier.adjacent_average
#print axioms Fourier.cos_quadratic
#print axioms Fourier.rot_linear
#print axioms Fourier.deriv_left
#print axioms Fourier.deriv_right
#print axioms Fourier.deriv_real
#print axioms Fourier.freeH
#print axioms Fourier.freeH_seed
#print axioms Fourier.pauli_superpose
#print axioms Fourier.freeH_sum
#print axioms Fourier.dSpin
#print axioms Fourier.dLink
#print axioms Fourier.dFlux
#print axioms Fourier.atSpin_spatial
#print axioms Fourier.atLink_spatial
#print axioms Fourier.dFlux_spatial
#print axioms Fourier.atSpin_mode
#print axioms Fourier.atLink_mode
#print axioms Fourier.atSpin_time
#print axioms Fourier.atLink_time
#print axioms Fourier.FreePDE
#print axioms Fourier.sumSpin
#print axioms Fourier.sumLink
#print axioms Fourier.sumDSpin
#print axioms Fourier.sumDLink
#print axioms Fourier.sumDFlux
#print axioms Fourier.finite_fourier_pde
#print axioms Fourier.longitudinal
#print axioms Fourier.longitudinal_curl
#print axioms Fourier.longitudinal_conserved
#print axioms Fourier.divLink
#print axioms Fourier.divLink_eq
#print axioms Fourier.div_continuum
#print axioms Fourier.spinScale
#print axioms Fourier.onSpin
#print axioms Fourier.onLink
#print axioms Fourier.gridState
#print axioms Fourier.magnetic_scale
#print axioms Fourier.magnetic_sum
#print axioms Fourier.dirac_sum
#print axioms Fourier.gridSpin_deriv
#print axioms Fourier.gridLink_deriv
#print axioms Fourier.onSpin_deriv
#print axioms Fourier.onA_deriv
#print axioms Fourier.onE_deriv
#print axioms Fourier.finite_fourier_grid
#print axioms Fourier.grid_unique
#print axioms Fourier.grid_div_constant
#print axioms Fourier.atNode
#print axioms Fourier.across
#print axioms Fourier.averaged
#print axioms Fourier.centeredRead
#print axioms Fourier.readSpin
#print axioms Fourier.readLink
#print axioms Fourier.averageLink
#print axioms Fourier.read_grid
#print axioms Fourier.read_average
#print axioms Fourier.spin_nonexpanding
#print axioms Fourier.link_size
#print axioms Fourier.link_nonexpanding
#print axioms Fourier.link_mid_shift
#print axioms Fourier.link_avg_shift
#print axioms Fourier.rawC
#print axioms Fourier.recC
#print axioms Fourier.link_estimates
#print axioms Fourier.Data
#print axioms Fourier.Data.psiAmp
#print axioms Fourier.Data.fieldAmp
#print axioms Fourier.Data.psiN
#print axioms Fourier.Data.fieldN
#print axioms Fourier.Data.psiAmp_ode
#print axioms Fourier.Data.fieldAmp_ode
#print axioms Fourier.Data.fieldN_ode
#print axioms Fourier.Data.coeffD
#print axioms Fourier.Data.coeffM
#print axioms Fourier.Data.sizeM
#print axioms Fourier.Data.estimateD
#print axioms Fourier.Data.estimateD_zero
#print axioms Fourier.Data.estimateM
#print axioms Fourier.Data.estimateSize
#print axioms Fourier.Data.psiAmp_zero
#print axioms Fourier.Data.fieldAmp_zero
#print axioms Fourier.Data.psiN_zero
#print axioms Fourier.Data.fieldN_zero
#print axioms Fourier.Data.limit
#print axioms Fourier.Data.lattice
#print axioms Fourier.Data.pde
#print axioms Fourier.Data.solves
#print axioms Fourier.Data.limit_init
#print axioms Fourier.Data.lattice_init
#print axioms Fourier.Data.unique
#print axioms Fourier.Data.exact_probe
#print axioms Fourier.Data.div_fixed
#print axioms Fourier.flow_analytic
#print axioms Fourier.phase_analytic
#print axioms Fourier.Data.analytic
#print axioms Fourier.Data.smooth
#print axioms Fourier.Rates
#print axioms Fourier.pair_dist
#print axioms Fourier.Rates.maxwell
#print axioms Fourier.Rates.total
#print axioms Fourier.AllNodes
#print axioms Fourier.Data.midTarget
#print axioms Fourier.Data.CD
#print axioms Fourier.Data.CM
#print axioms Fourier.Data.CR
#print axioms Fourier.Data.CA
#print axioms Fourier.Data.rates
#print axioms Fourier.Data.no_wilson
#print axioms Fourier.Data.uniform
#print axioms Fourier.Data.uniform_exact
#print axioms Fourier.Data.rates_exact
#print axioms Fourier.pair_deriv
#print axioms Fourier.dirac_isometry
#print axioms Fourier.dirac_norm
#print axioms Fourier.spin_norm_compare
#print axioms Fourier.dirac_exp_bound
#print axioms Fourier.curlPair
#print axioms Fourier.fieldEnergy
#print axioms Fourier.curlPair_skew
#print axioms Fourier.curl_weak
#print axioms Fourier.curlPair_deriv
#print axioms Fourier.fieldEnergy_deriv
#print axioms Fourier.fieldEnergy_conserved
#print axioms Fourier.fieldEnergy_bounds
#print axioms Fourier.fieldGrowth
#print axioms Fourier.maxwell_exp_bound
#print axioms Fourier.variation
#print axioms Fourier.stability_energy
#print axioms Fourier.Data.linD
#print axioms Fourier.Data.cubM
#print axioms Fourier.Data.linM
#print axioms Fourier.Data.estimateD_linear
#print axioms Fourier.Data.estimateM_cubic
#print axioms Fourier.Data.sizeM_linear
#print axioms Fourier.Data.polynomial_rates
#print axioms Fourier.rotor
#print axioms Fourier.rotor_apply
#print axioms Fourier.rotor_square
#print axioms Fourier.rotor_sub
#print axioms Fourier.rotor_bound
#print axioms Fourier.transport
#print axioms Fourier.ebGen
#print axioms Fourier.transport_apply
#print axioms Fourier.ebGen_apply
#print axioms Fourier.field_flow
#print axioms Fourier.rotor_skew
#print axioms Fourier.ebNorm
#print axioms Fourier.field_isometry
#print axioms Fourier.ebNorm_bounds
#print axioms Fourier.eb_exp_bound
#print axioms Fourier.transport_bound
#print axioms Fourier.eb_perturb
#print axioms Fourier.eb_init
#print axioms Fourier.ebCost
#print axioms Fourier.eb_comparison
#print axioms Fourier.waveSq
#print axioms Fourier.waveSq_pos
#print axioms Fourier.resolve_potential
#print axioms Fourier.potential_bound
#print axioms Fourier.long_affine
#print axioms Fourier.long_dist
#print axioms Fourier.long_sub
#print axioms Fourier.long_difference
#print axioms Fourier.reconstruction_errors
#print axioms Fourier.amplification
#print axioms Fourier.flow_max
#print axioms Fourier.ebSlope
#print axioms Fourier.ebSlope_bound
#print axioms Fourier.aSlope
#print axioms Fourier.mSlope
#print axioms Fourier.nonzero_error
#print axioms Fourier.meshDrift
#print axioms Fourier.linearM
#print axioms Fourier.maxwell_linear_time
#print axioms Fourier.Window
#print axioms Fourier.Data.linField
#print axioms Fourier.Data.baseAmp
#print axioms Fourier.Data.baseSpin
#print axioms Fourier.Data.linD_estimate
#print axioms Fourier.Data.linD_zero
#print axioms Fourier.Data.time_rates
#print axioms Fourier.small_window
#print axioms Fourier.hlim_sq
#print axioms Fourier.Data.growing
#print axioms Fourier.Data.growing_maxwell
#print axioms Fourier.Data.growing_centered_zero
#print axioms Fourier.wrap
#print axioms Fourier.wrap_mem
#print axioms Fourier.wrap_periodic
#print axioms Fourier.reconstructT
#print axioms Fourier.AllNodes.torus
#print axioms Fourier.Data.limit_periodic
#print axioms Fourier.Data.uniform_torus

end SeedCore.L6_LinearContinuum
