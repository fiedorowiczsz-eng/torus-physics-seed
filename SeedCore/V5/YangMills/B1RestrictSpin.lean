import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Wariacja fermionowa

Równanie czasowe wynika z różniczki energii JR względem całego dubletu.
Dopuszczamy dowolne łącza, a pole Higgsa musi być hermitowskie.
Wariacje mają rzeczywisty parametr i dowolny zespolony kierunek.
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

variable {n : Fin 3 → ℕ}

/-- Droga o z góry zadanym wektorze stycznym. -/
theorem affine_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x v : X) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul, zero_add] using
    (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).smul_const v)

def spinPair (V W : DoubletField n) : ℝ := ∑ x, (jrInner (V x) (W x)).re

theorem spinPair_self (V : DoubletField n) : spinPair V V = 0 ↔ V = 0 := by
  simp only [spinPair, jrInner_self, Complex.ofReal_re, jrDensity]
  rw [Finset.sum_comm]
  constructor
  · intro h
    have hp (i : Fin 2) (x : Sites n) : 0 ≤ diracDensity (V x i) := by
      unfold diracDensity normSq
      positivity
    funext x i
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun y _ => hp j y)).mp h i (Finset.mem_univ _)
    have hb := field_bound (fun y => V y i)
    have hz : (fun y => V y i) = 0 := by
      rw [he, Real.sqrt_zero] at hb
      exact norm_le_zero_iff.mp hb
    exact congrFun hz x
  · rintro rfl
    simp [diracDensity, normSq]

theorem spinPair_separates {P D : DoubletField n}
    (h : ∀ V, spinPair V P = spinPair V D) : P = D := by
  apply sub_eq_zero.mp
  apply (spinPair_self _).mp
  have he (V : DoubletField n) : spinPair V (P - D) = spinPair V P - spinPair V D := by
    have hi (X Y Z : IsoSpinor) : jrInner X (Y - Z) = jrInner X Y - jrInner X Z := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ Z, jrInner_add, jrInner_smul, neg_one_mul,
        sub_eq_add_neg]
    simp only [spinPair, Pi.sub_apply, hi, Complex.sub_re, Finset.sum_sub_distrib]
  rw [he, h, sub_self]

theorem isoDeriv_vector {P : ℝ → DoubletField n} {v : DoubletField n} {t : ℝ} :
    (∀ x, IsoDeriv (fun s => P s x) (v x) t) ↔ HasDerivAt P v t := by
  constructor
  · intro h
    exact hasDerivAt_pi.mpr fun x =>
      hasDerivAt_pi.mpr fun i => SpinDeriv.iff_vector.mp (h x i)
  · intro h x i
    exact SpinDeriv.iff_vector.mpr (hasDerivAt_pi.mp (hasDerivAt_pi.mp h x) i)

variable [∀ a, NeZero (n a)]

/-- Różniczka wzdłuż dowolnej drogi przy ustalonych U i Φ. -/
theorem jrEnergy_spin_rate (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    {P : ℝ → DoubletField n} {v : DoubletField n} {t : ℝ} (h : HasDerivAt P v t) :
    HasDerivAt (fun s => jrEnergy m r gY U Φ (P s))
      (2 * spinPair v (jrDiracH m r gY U Φ (P t))) t := by
  let H := jrDiracH m r gY U Φ
  have hv := isoDeriv_vector.mpr h
  have hs : HasDerivAt (fun s => ∑ x, jrInner (P s x) (H (P s) x))
      (∑ x, (jrInner (v x) (H (P t) x) + jrInner (P t x) (H v x))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (hv x).inner (jrDeriv_frozen m r gY U Φ hv x)
  have hh : (∑ x, jrInner (P t x) (H v x)) = ∑ x, jrInner (H (P t) x) (v x) :=
    jrDiracH_hermitian m r gY U Φ hΦ (P t) v
  rw [Finset.sum_add_distrib, hh, ← Finset.sum_add_distrib] at hs
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hs
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.re_sum] at hr
  refine hr.congr_deriv ?_
  rw [spinPair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.add_re, ← jrInner_conj (v x) (H (P t) x),
    Complex.star_def, Complex.conj_re, two_mul]

theorem jrEnergy_spin_derivative (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (P V : DoubletField n) :
    HasDerivAt (fun s : ℝ => jrEnergy m r gY U Φ (P + s • V))
      (2 * spinPair V (jrDiracH m r gY U Φ P)) 0 := by
  simpa only [zero_smul, add_zero] using
    jrEnergy_spin_rate m r gY U Φ hΦ (affine_derivative P V 0)

/-- Postać symplektyczna na dublecie w konwencji i Ψ' = H Ψ. -/
def spinHamilton (W : DoubletField n → ℝ) (P v : DoubletField n) : Prop :=
  ∀ V : DoubletField n, HasDerivAt (fun s : ℝ => W (P + s • V))
    (2 * spinPair V (Complex.I • v)) 0

/-- Równoważność, bez zakładania równania Diraca w definicji wariacji. -/
theorem spinHamilton_iff (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (B : ℝ) (P v : DoubletField n) :
    spinHamilton (fun X => B + jrEnergy m r gY U Φ X) P v ↔
      v = (-Complex.I) • jrDiracH m r gY U Φ P := by
  have h (V : DoubletField n) := (jrEnergy_spin_derivative m r gY U Φ hΦ P V).const_add B
  constructor
  · intro he
    have hv : Complex.I • v = jrDiracH m r gY U Φ P := by
      apply spinPair_separates
      intro V
      exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ((he V).unique (h V))
    rw [← hv, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  · rintro rfl V
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact h V

end SeedCore.V5.B1Restrict
