import SeedCore.V5.Charge.ChargeCFundamental
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Charakter ciągły grupy addytywnej

Z ciągłości i prawa grupowego wyprowadzamy różniczkowalność. Dla
F(t) = ∫₀ᵗ f wybieramy a z F(a) ≠ 0, co jest możliwe, bo F'(0)=1.
Zatem f(t) = (F(t+a)−F(t))/F(a). Unitarność wymusza czysto urojoną
pochodną w zerze, a równanie liniowe wyznacza całe działanie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.L4_DiracWilsonConservation (hasDerivAt_rot)

structure Character (f : ℝ → ℂ) : Prop where
  start : f 0 = 1
  add : ∀ t s, f (t+s) = f t * f s
  unitary : ∀ t, star (f t) * f t = 1
  cont : Continuous f

/-- Faza dokładnie w konwencji gaugeSpinor. -/
def phase (q t : ℝ) : ℂ := fourierPhase (q*t)

theorem phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase, fourierPhase_eq, rot]

theorem phase_rate (q t : ℝ) :
    HasDerivAt (phase q) (Complex.I * (q : ℂ) * phase q t) t := by
  have he : phase q = fun u => rot (q*u) := funext fun _ => fourierPhase_eq _
  rw [he]
  refine ((hasDerivAt_rot (q*t)).scomp t ((hasDerivAt_id' t).const_mul q)).congr_deriv ?_
  rw [Complex.real_smul]
  ring

theorem phase_character (q : ℝ) : Character (phase q) where
  start := by simp [phase, fourierPhase_eq, rot]
  add t s := by rw [phase, phase, phase, mul_add, SeedAlternatives.phase_add]
  unitary t := by rw [phase, fourierPhase_eq]; exact rot_star_mul_self _
  cont := continuous_iff_continuousAt.mpr fun t => (phase_rate q t).continuousAt

theorem phase_negate (q t : ℝ) : phase (-q) t = star (phase q t) := by
  rw [phase, phase, neg_mul, phase_neg]

theorem phase_unique {q d : ℝ} (h : ∀ t, phase q t = phase d t) : q = d := by
  have hd := phase_rate q 0
  rw [funext h] at hd
  have he := hd.unique (phase_rate d 0)
  rw [(phase_character d).start, mul_one, mul_one] at he
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero he)

variable {f : ℝ → ℂ}

/-- Automatyczna różniczkowalność bez przyjętego z góry generatora. -/
theorem Character.rate (h : Character f) :
    ∃ k : ℂ, ∀ t, HasDerivAt f (f t * k) t := by
  let F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (h.cont.intervalIntegrable _ _)
      h.cont.aestronglyMeasurable.stronglyMeasurableAtFilter h.cont.continuousAt
  have hz : F 0 = 0 := by simp [F]
  have hx : ∃ a : ℝ, F a ≠ 0 := by
    by_contra! hzero
    have d := hF 0
    rw [funext hzero, h.start] at d
    exact one_ne_zero (d.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
  obtain ⟨a,ha⟩ := hx
  have he : f = fun t => (F (t+a) - F t) / F a := by
    funext t
    have hd (s : ℝ) : HasDerivAt (fun u => F (t+u) - f t * F u) 0 s := by
      refine (((hF (t+s)).scomp s ((hasDerivAt_id' s).const_add t)).sub
        ((hF s).const_mul (f t))).congr_deriv ?_
      rw [one_smul, h.add, sub_self]
    have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) a 0
    simp only [add_zero, hz, mul_zero, sub_zero] at e
    apply (eq_div_iff ha).mpr
    linear_combination -e
  refine ⟨(f a - 1) / F a, fun t => ?_⟩
  have d := (((hF (t+a)).scomp t ((hasDerivAt_id' t).add_const a)).sub (hF t)).div_const (F a)
  have d' : HasDerivAt (fun u => (F (u+a) - F u) / F a) (f t * ((f a - 1) / F a)) t := by
    refine d.congr_deriv ?_
    rw [one_smul, h.add]
    ring
  rwa [← he] at d'

theorem Character.real_generator (h : Character f) :
    ∃ q : ℝ, ∀ t, HasDerivAt f (Complex.I * (q : ℂ) * f t) t := by
  obtain ⟨k,hk⟩ := h.rate
  have d := (hk 0).star.mul (hk 0)
  have e : (fun t => star (f t) * f t) = fun _ => 1 := funext h.unitary
  change HasDerivAt (fun t => star (f t) * f t) _ 0 at d
  rw [e] at d
  have he := congrArg Complex.re (d.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ)))
  simp [h.start] at he
  have hi : Complex.I * (k.im : ℂ) = k := by
    apply Complex.ext
    · simp
      linarith
    · simp
  refine ⟨k.im,fun t => ?_⟩
  rw [hi, mul_comm k]
  exact hk t

/-- Klasyfikacja wszystkich ciągłych unitarnych charakterów rzeczywistych. -/
theorem Character.classify (h : Character f) : ∃! q : ℝ, ∀ t, f t = phase q t := by
  obtain ⟨q,hq⟩ := h.real_generator
  have hd (t : ℝ) : HasDerivAt (fun s => phase (-q) s * f s) 0 t := by
    refine ((phase_rate (-q) t).mul (hq t)).congr_deriv ?_
    rw [Complex.ofReal_neg]
    ring
  have he (t : ℝ) : f t = phase q t := by
    have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [(phase_character (-q)).start, h.start, one_mul, phase_negate] at e
    have hu := (phase_character q).unitary t
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hu) (e.trans hu.symm)
  exact ⟨q,he,fun d hd' => phase_unique fun t => (hd' t).symm.trans (he t)⟩

end SeedCore.V5.ChargeC
