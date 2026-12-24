import SeedCore.L0_Abstract
import SeedCore.L0_SpinorLorentz
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Charakterystyka SU(2) z formy zespolonej i dwóch norm

Zachowanie Ω samo wymusza liniowość. Do wybrania SU(2) wystarczy jeszcze suma
kwadratów norm dwóch kolumn. Kolejność argumentów `linearStep` to `a b c d`,
więc pierwsza kolumna ma współrzędne `(a,c)`. Symetria wymiany wybiera `Q θ`.
Macierze i ich działanie pochodzą wyłącznie z warstwy L0.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.L0_SU2Characterization

open SeedCore.L0_Abstract
open SeedCore.L0_Seed (SeedPair normSq canonicalWedge Q)
open SeedCore.L0_SpinorLorentz (Mat2 spinorAct)
open Matrix

/-- Dwa przekroje klina wystarczają do odtworzenia liniowości nad pierścieniem przemiennym. -/
theorem reconstruction {R : Type*} [CommRing R] (F : Pair R → Pair R)
    (hx : ∀ u, wedge (F u) (F (0,1)) = u.1)
    (hy : ∀ u, wedge (F (1,0)) (F u) = u.2) :
    F = linearStep (F (1,0)).1 (F (0,1)).1 (F (1,0)).2 (F (0,1)).2 := by
  let p := F (1,0)
  let q := F (0,1)
  have he : p.1*q.2 - p.2*q.1 = 1 := hx (1,0)
  funext u
  have ha : (F u).1*q.2 - (F u).2*q.1 = u.1 := hx u
  have hb : p.1*(F u).2 - p.2*(F u).1 = u.2 := hy u
  apply Prod.ext
  · change (F u).1 = p.1*u.1 + q.1*u.2
    linear_combination p.1 * ha + q.1 * hb - (F u).1 * he
  · change (F u).2 = p.2*u.1 + q.2*u.2
    linear_combination p.2 * ha + q.2 * hb - (F u).2 * he

theorem columns (a b c d : ℂ) (hd : a*d - c*b = 1)
    (hs : ‖a‖^2 + ‖c‖^2 + (‖b‖^2 + ‖d‖^2) = 2) :
    b = -star c ∧ d = star a ∧ a * star a + c * star c = 1 := by
  have he : ‖b + star c‖^2 + ‖d - star a‖^2 = 0 := by
    have hr := congrArg Complex.re hd
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re,Complex.conj_im,Complex.one_re] at hs hr ⊢
    linarith
  have hb : b = -star c := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp
    (by nlinarith [sq_nonneg ‖d - star a‖] : ‖b + star c‖ = 0))
  have hd' : d = star a := sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith [sq_nonneg ‖b + star c‖] : ‖d - star a‖ = 0))
  refine ⟨hb,hd',?_⟩
  rwa [hb,hd',mul_neg,sub_neg_eq_add] at hd

def U (a c : ℂ) : Mat2 := !![a, -star c; c, star a]

theorem matrix_ok {a c : ℂ} (h : a * star a + c * star c = 1) :
    (U a c)ᴴ * U a c = 1 ∧ U a c * (U a c)ᴴ = 1 ∧ (U a c).det = 1 := by
  simp only [Complex.star_def] at h
  refine ⟨?_,?_,?_⟩
  · ext i j : 2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [U] <;> first | ring1 | linear_combination h
  · ext i j : 2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [U] <;> first | ring1 | linear_combination h
  · simp [U, det_fin_two]
    linear_combination h

theorem step (a c : ℂ) : su2Step a c = spinorAct (U a c) := rfl

/-- Pełna zespolona forma Ω i jeden rzeczywisty warunek na obrazy bazy. -/
def Tests (F : SeedPair → SeedPair) : Prop :=
  (∀ u v, canonicalWedge (F u) (F v) = canonicalWedge u v) ∧
  normSq (F (1,0)) + normSq (F (0,1)) = 2

/-- Bez założenia liniowości, ciągłości ani bijektywności `F`. -/
theorem stronger_E140 (F : SeedPair → SeedPair) :
    Tests F ↔ ∃ a c : ℂ, a * star a + c * star c = 1 ∧ F = su2Step a c := by
  constructor
  · rintro ⟨h,hs⟩
    have hl := reconstruction F (fun u => by
      change canonicalWedge (F u) (F (0,1)) = u.1
      rw [h]; simp [canonicalWedge]) (fun u => by
      change canonicalWedge (F (1,0)) (F u) = u.2
      rw [h]; simp [canonicalWedge])
    have hd := h (1,0) (0,1)
    rw [show canonicalWedge (1,0) (0,1) = 1 by simp [canonicalWedge]] at hd
    obtain ⟨hb,hd',hu⟩ := columns (F (1,0)).1 (F (0,1)).1 (F (1,0)).2 (F (0,1)).2 hd hs
    exact ⟨_,_,hu,hl.trans (by rw [hb,hd']; rfl)⟩
  · rintro ⟨a,c,hu,rfl⟩
    refine ⟨unimodular_preserves_wedge ((su2_det a c).trans hu),?_⟩
    have hn (u : SeedPair) : normSq (su2Step a c u) = normSq u := by
      apply Complex.ofReal_injective
      rw [← complex_hermNormSq_eq, ← complex_hermNormSq_eq, su2_preserves_hermNormSq hu]
    rw [hn,hn]
    norm_num [normSq]

theorem su2_iff (F : SeedPair → SeedPair) :
    Tests F ↔ ∃ a c : ℂ, ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 ∧ F = su2Step a c := by
  rw [stronger_E140]
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_add, Complex.ofReal_eq_one]

theorem from_seed_to_matrix (F : SeedPair → SeedPair) (h : Tests F) :
    ∃ V : Mat2, (Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ V.det = 1) ∧ F = spinorAct V := by
  obtain ⟨a,c,hu,rfl⟩ := (stronger_E140 F).mp h
  exact ⟨U a c,matrix_ok hu,step a c⟩

theorem exchange (F : SeedPair → SeedPair) (h : Tests F)
    (hs : F (0,1) = (F (1,0)).swap) : ∃ θ : ℝ, F = Q θ := by
  obtain ⟨a,c,hu,rfl⟩ := (stronger_E140 F).mp h
  have he : -star c = c ∧ star a = a := by simpa [su2Step,linearStep] using hs
  have hac : a.im = 0 := by
    have hh := congrArg Complex.im he.2
    simp at hh
    linarith
  have hcr : c.re = 0 := by
    have hh := congrArg Complex.re he.1
    simp at hh
    linarith
  let z : ℂ := ⟨a.re,c.im⟩
  have hz : ‖z‖^2 = 1 := by
    have hr := congrArg Complex.re hu
    simp [hac,hcr] at hr
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change a.re*a.re + c.im*c.im = _
    linarith
  have hz1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
  refine ⟨z.arg, ?_⟩
  funext u
  rw [complex_Q_eq_su2Step, Complex.cos_arg hz0, Complex.sin_arg, hz1, div_one, div_one]
  have ha : (z.re : ℂ) = a := by apply Complex.ext <;> simp [z,hac]
  have hc : Complex.I * (z.im : ℂ) = c := by apply Complex.ext <;> simp [z,hcr]
  rw [ha,hc]

theorem exchange_iff (F : SeedPair → SeedPair) :
    (Tests F ∧ F (0,1) = (F (1,0)).swap) ↔ ∃ θ : ℝ, F = Q θ := by
  refine ⟨fun h => exchange F h.1 h.2, ?_⟩
  rintro ⟨θ,rfl⟩
  refine ⟨⟨L0_Seed.Q_preserves_wedge θ, ?_⟩, ?_⟩
  · rw [L0_Seed.Q_preserves_normSq, L0_Seed.Q_preserves_normSq]
    norm_num [normSq]
  · simp [Q]

/-- Jedyna unormowana, alternująca forma dwuliniowa na `R²`. -/
theorem canonicalWedge_rigidity {R : Type*} [CommRing R] (Ω : R × R → R × R → R)
    (hl : ∀ u v w, Ω (u + v) w = Ω u w + Ω v w)
    (hr : ∀ u v w, Ω u (v + w) = Ω u v + Ω u w)
    (hsl : ∀ (c : R) u v, Ω (c * u.1, c * u.2) v = c * Ω u v)
    (hsr : ∀ (c : R) u v, Ω u (c * v.1, c * v.2) = c * Ω u v)
    (hd : ∀ u, Ω u u = 0) (hn : Ω (1, 0) (0, 1) = 1) :
    Ω = wedge := by
  have h21 : Ω (0,1) (1,0) = -1 := by
    have h := hd ((1,0) + (0,1))
    rw [hl, hr, hr, hd, hd, hn, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have left (u v : R × R) :
      Ω u v = u.1 * Ω (1,0) v + u.2 * Ω (0,1) v := by
    rw [← hsl, ← hsl, ← hl]
    simp
  have right (u v : R × R) :
      Ω u v = v.1 * Ω u (1,0) + v.2 * Ω u (0,1) := by
    rw [← hsr, ← hsr, ← hr]
    simp
  funext u v
  rw [left, right (1,0) v, right (0,1) v, hd, hd, hn, h21]
  unfold wedge
  ring

/-- Kąt wymiernego kroku Cayleya z L0. -/
theorem cayley_angle (a : ℝ) : L0_Seed.cayleyQ a = Q (2 * Real.arctan a) := by
  have hc : Real.cos (2 * Real.arctan a) = (1 - a ^ 2) / (1 + a ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    have hp : 0 < 1 + a ^ 2 := by positivity
    field_simp
    ring
  have ht : Real.sin (Real.arctan a) = a * Real.cos (Real.arctan a) := by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  have hs : Real.sin (2 * Real.arctan a) = 2 * a / (1 + a ^ 2) := by
    rw [Real.sin_two_mul, ht]
    calc
      _ = 2 * a * Real.cos (Real.arctan a) ^ 2 := by ring
      _ = _ := by rw [Real.cos_sq_arctan]; ring
  funext u
  unfold L0_Seed.cayleyQ Q
  rw [hc, hs, Complex.ofReal_div, Complex.ofReal_div]
  refine Prod.ext ?_ ?_ <;> ring

#print axioms reconstruction
#print axioms columns
#print axioms matrix_ok
#print axioms step
#print axioms stronger_E140
#print axioms su2_iff
#print axioms from_seed_to_matrix
#print axioms exchange
#print axioms exchange_iff
#print axioms canonicalWedge_rigidity
#print axioms cayley_angle

end SeedCore.L0_SU2Characterization
