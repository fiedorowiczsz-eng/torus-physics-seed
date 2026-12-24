import SeedCore.L6_LinearContinuum

/-! # Próbkowanie zachowujące dywergencję

Na dostatecznie drobnej siatce dzielimy amplitudę Eₐ przez sinc(hωₐ/2).
Wówczas dyskretna dywergencja jest dokładnie próbką ciągłej, po uwzględnieniu h³.
Wniosek obejmuje kasowanie modów przy rzeczywistym odczycie, bez wymagania
zespolonej poprzeczności każdej amplitudy osobno. Na zbyt grubych siatkach
nie dzielimy przez małe lub zerowe mianowniki. Wybieramy E = 0 dla całej sumy.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LinearGauss.Fourier
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open Filter Topology

/-- Dolne oszacowanie sinc oraz kwadratowy deficyt względem jedności. -/
theorem sinc_control (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) :
    5 / 6 ≤ Real.sinc x ∧ 1 - Real.sinc x ≤ x ^ 2 / 6 := by
  have h : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
    rw [Real.sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
    linarith only [Real.sin_ge_sub_cube hx.le]
  have hs : x ^ 2 ≤ 1 := by nlinarith
  constructor <;> linarith

/-- Prawo Gaussa z jawnym ładunkiem q, w tej samej konwencji znaków co `gaussDW`. -/
def GaussQ (q : ℝ) (ψ : Y → DiracSpinor) (e : Fin 3 → Y → ℝ) (b : Y → ℝ) : Prop :=
  ∀ y, ∃ d : Fin 3 → ℝ,
    (∀ a, HasDerivAt (fun s => e a (Function.update y a s)) (d a) (y a)) ∧
    ∑ a, d a = q * (diracDensity (ψ y) - b y)

theorem sinc_control_abs (x : ℝ) (hx : |x| ≤ 1) :
    5/6 ≤ Real.sinc x ∧ 1 - Real.sinc x ≤ x^2/6 := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [abs_of_neg h] at hx
    simpa only [Real.sinc_neg, neg_sq] using sinc_control (-x) (neg_pos.mpr h) hx
  · subst x; norm_num
  · rw [abs_of_pos h] at hx
    exact sinc_control x h hx

theorem inv_sinc_close (x : ℝ) (hx : |x| ≤ 1) :
    |(Real.sinc x)⁻¹ - 1| ≤ x^2/5 := by
  obtain ⟨hl,hu⟩ := sinc_control_abs x hx
  have hp : 0 < Real.sinc x := by linarith
  rw [show (Real.sinc x)⁻¹ - 1 = (1-Real.sinc x) / Real.sinc x by field_simp,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.sinc_le_one x)) hp.le), div_le_iff₀ hp]
  exact hu.trans (by nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg x)])

theorem sim_sinc (N : ℕ) (k : K) (a : Fin 3) :
    sim N k a = freq k a * Real.sinc (angle N k a / 2) := by
  have hh := hpos N
  by_cases hz : freq k a = 0
  · simp [sim, angle, hz]
  rw [sim, Real.sinc_of_ne_zero (by unfold angle; exact div_ne_zero (mul_ne_zero hh.ne' hz) (by norm_num))]
  unfold angle
  field_simp

def adjustE (N : ℕ) (k : K) (e : Pol) (a : Fin 3) : ℂ :=
  ((Real.sinc (angle N k a / 2))⁻¹ : ℝ) • e a

theorem adjusted_div (N : ℕ) (k : K) (e : Pol) (h : ∀ a, |angle N k a/2| ≤ 1) :
    longitudinal (sim N k) (adjustE N k e) = longitudinal (freq k) e := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : 0 < Real.sinc (angle N k a/2) := by
    linarith [(sinc_control_abs _ (h a)).1]
  rw [sim_sinc, adjustE, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

def adjustC (k : K) (e : Pol) := ‖freq k‖ ^ 2 / 20 * ‖e‖

theorem adjusted_norm (N : ℕ) (k : K) (e : Pol) (h : ∀ a, |angle N k a/2| ≤ 1) :
    ‖adjustE N k e - e‖ ≤ adjustC k e * meshH N^2 := by
  unfold adjustC
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  have hh (c : ℝ) : c • e a - e a = (c-1) • e a := by rw [sub_smul, one_smul]
  rw [Pi.sub_apply, adjustE, hh, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (angle N k a / 2)^2 / 5 * ‖e‖ :=
      mul_le_mul (inv_sinc_close _ (h a)) (norm_le_pi_norm e a) (norm_nonneg _) (by positivity)
    _ = |freq k a| ^ 2 / 20 * ‖e‖ * meshH N ^ 2 := by rw [sq_abs, angle]; ring
    _ ≤ _ := by gcongr; exact m_freq_le k a

variable {ι κ : Type} [Fintype κ]

def Resolved (N : ℕ) (k : κ → K) : Prop := ∀ i a, |angle N (k i) a / 2| ≤ 1

theorem eventually_resolved (k : κ → K) : ∀ᶠ N in atTop, Resolved N k := by
  unfold Resolved
  refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
  have hh : Tendsto (fun N => |angle N (k i) a/2|) atTop (𝓝 0) := by
    simpa only [angle, zero_mul, zero_div, abs_zero] using
      ((hlim.mul_const (freq (k i) a)).div_const 2).abs
  exact hh.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))

theorem onLink_divergence (N : ℕ) (k : κ → K) (e : κ → Pol) (x : X N) :
    divergence (onLink N (meshH N^2) k e) x = meshH N ^ 3 *
      ∑ i, (Complex.I * longitudinal (sim N (k i)) (e i) * planeWave (k i) x).re := by
  have hsum : divergence (onLink N (meshH N^2) k e) x =
      meshH N ^ 2 * ∑ i, divergence (gridLinkMode N (k i) (e i)) x := by
    simp only [onLink, divergence, diff, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum]
  simp only [m_div, ← Finset.mul_sum, longitudinal, ← mul_assoc, ← pow_succ]

theorem continuum_gauss_iff (k : κ → K) (e : κ → Pol) (ψ : Y → DiracSpinor) (b : Y → ℝ) :
    GaussQ 0 ψ (sumLink k e) b ↔ ∀ y, divLink k e y = 0 := by
  have he (y : Y) (a : Fin 3) : HasDerivAt (fun s => sumLink k e a (Function.update y a s))
      (sumDLink k e a a y) (y a) :=
    HasDerivAt.fun_sum fun i _ => atLink_spatial (k i) (e i) a a y
  constructor
  · intro h y
    obtain ⟨f,hf,hs⟩ := h y
    have hh : (fun a => sumDLink k e a a y) = f := funext fun a => (he y a).unique (hf a)
    unfold divLink
    simpa only [← hh, zero_mul] using hs
  · intro h y
    exact ⟨fun a => sumDLink k e a a y, he y, by rw [zero_mul]; exact h y⟩

namespace Data
open SeedCore.L6_LinearContinuum.Fourier.Data
open scoped Classical

def prepared (d : Data ι κ) (N : ℕ) (i : κ) : EM :=
  ((d.em i).1, if Resolved N d.km then adjustE N (d.km i) (d.em i).2 else 0)

def adjustment (d : Data ι κ) (i : κ) := adjustC (d.km i) (d.em i).2

omit [Fintype κ] in
theorem prepared_bound (d : Data ι κ) (N : ℕ) (hr : Resolved N d.km) (i : κ) :
    ‖prepared d N i - d.em i‖ ≤ adjustment d i * meshH N^2 := by
  have h := adjusted_norm N (d.km i) (d.em i).2 (hr i)
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, prepared, ite_eq_left hr, sub_self,
    norm_zero, max_eq_right (norm_nonneg _)]
  exact h

variable [Fintype ι]

theorem prepared_uniform (d : Data ι κ) (m r : ℝ) :
    AllNodes (fun N => d.lattice m r N (prepared d N)) (d.limit m) :=
  d.uniform m r (prepared d) (adjustment d)
    ((eventually_resolved d.km).mono fun N hr => prepared_bound d N hr)

theorem divergence_exact (d : Data ι κ) (m r : ℝ) (N : ℕ) (t : ℝ) (x : X N) :
    divergence (d.lattice m r N (prepared d N) (t / meshH N)).2.2 x =
      if Resolved N d.km then meshH N ^ 3 *
        divLink d.km (fun i => (d.fieldAmp t i).2) (physCoord N x) else 0 := by
  rw [grid_div_constant N m r _ (d.solves m r N (prepared d N)), lattice_init,
    div_fixed, divLink_eq, onLink_divergence]
  split
  next h =>
    simp only [prepared, ite_eq_left h, sample_phase, adjusted_div N _ _ (h _)]
  next h =>
    simp [prepared, h, longitudinal]

theorem gauss_free (d : Data ι κ) (m r : ℝ)
    (h : ∀ y, divLink d.km (fun i => (d.em i).2) y = 0) :
    (∀ t b, GaussQ 0 (fun y => (d.limit m t y).1)
        (fun a y => (d.limit m t y).2.2 a) b) ∧
    ∀ N s b, gaussDW 0 b (d.lattice m r N (prepared d N) s).1
      (d.lattice m r N (prepared d N) s).2.2 = 0 := by
  constructor
  · intro t b
    apply (continuum_gauss_iff d.km (fun i => (d.fieldAmp t i).2) _ b).mpr
    intro y
    rw [div_fixed, h]
  · intro N s b
    funext x
    rw [gaussDW, zero_mul, sub_zero, ← mul_div_cancel_right₀ s (hpos N).ne',
      divergence_exact, div_fixed, h, mul_zero, ite_self, Pi.zero_apply]

end Data

end SeedCore.L6_LinearGauss.Fourier
end

namespace SeedCore.L6_LinearGauss

/-! ## Audyt zależności -/

#print axioms Fourier.sinc_control
#print axioms Fourier.GaussQ
#print axioms Fourier.sinc_control_abs
#print axioms Fourier.inv_sinc_close
#print axioms Fourier.sim_sinc
#print axioms Fourier.adjustE
#print axioms Fourier.adjusted_div
#print axioms Fourier.adjustC
#print axioms Fourier.adjusted_norm
#print axioms Fourier.Resolved
#print axioms Fourier.eventually_resolved
#print axioms Fourier.onLink_divergence
#print axioms Fourier.continuum_gauss_iff
#print axioms Fourier.Data.prepared
#print axioms Fourier.Data.adjustment
#print axioms Fourier.Data.prepared_bound
#print axioms Fourier.Data.prepared_uniform
#print axioms Fourier.Data.divergence_exact
#print axioms Fourier.Data.gauss_free

end SeedCore.L6_LinearGauss
