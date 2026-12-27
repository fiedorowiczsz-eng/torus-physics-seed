import SeedCore.V5.Optics.B5ShapiroScatter
import SeedCore.V5.Optics.B5ShapiroSmooth

/-!
Regularne współrzędne w pobliżu częstości zerowej. Druga składowa
reprezentuje J/w dla w ≠ 0. Zredukowana komórka nie ma dzielenia przez w.
Nie linearyzujemy współczynników elektrycznych ani magnetycznych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open ComplexConjugate

def restoreFlux (w : ℝ) (u : ℂ × ℂ) : ℂ × ℂ := (u.1, (w : ℂ) * u.2)

def lowRun (w : ℝ) : List (ℝ × ℝ) → ℂ × ℂ → ℂ × ℂ
  | [], u => u
  | (e, p) :: L, u =>
    let q := u.2 - (e : ℂ) * (w : ℂ) * u.1
    lowRun w L (u.1 + (p : ℂ) * (w : ℂ) * q, q)

theorem lowRun_restored (w : ℝ) (L : List (ℝ × ℝ)) (u : ℂ × ℂ) :
    run w L (restoreFlux w u) = restoreFlux w (lowRun w L u) := by
  induction L generalizing u with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨e, p⟩ := z
    let q := u.2 - (e : ℂ) * (w : ℂ) * u.1
    have hc : cell (w : ℂ) e p (restoreFlux w u) =
        restoreFlux w (u.1 + (p : ℂ) * (w : ℂ) * q, q) := by
      apply Prod.ext <;> simp only [restoreFlux, cell, q] <;> ring
    rw [run_cons, hc, ih]
    rfl

theorem lowRun_zero (L : List (ℝ × ℝ)) (u : ℂ × ℂ) : lowRun 0 L u = u := by
  induction L generalizing u with
  | nil => rfl
  | cons z L ih => cases z; simp [lowRun, ih]

theorem lowRun_smooth (L : List (ℝ × ℝ)) (f g : ℝ → ℂ)
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    ContDiffAt ℝ 2 (fun w => lowRun w L (f w, g w)) 0 := by
  induction L generalizing f g with
  | nil => exact hf.prodMk hg
  | cons z L ih =>
    obtain ⟨e, p⟩ := z
    have hw : ContDiffAt ℝ 2 (fun w : ℝ => (w : ℂ)) 0 := Complex.ofRealCLM.contDiff.contDiffAt
    have hm (a : ℂ) : ContDiffAt ℝ 2 (fun w : ℝ => a * (w : ℂ)) 0 :=
      contDiffAt_const.mul hw
    have hq := hg.sub ((hm e).mul hf)
    have hv := hf.add ((hm p).mul hq)
    exact ih _ _ hv hq

theorem lowRun_derivative (L : List (ℝ × ℝ)) (f g : ℝ → ℂ) {a b : ℂ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun w => (lowRun w L (f w, g w)).1)
      (a + ((L.map Prod.snd).sum : ℝ) * g 0) 0 ∧
    HasDerivAt (fun w => (lowRun w L (f w, g w)).2)
      (b - ((L.map Prod.fst).sum : ℝ) * f 0) 0 := by
  induction L generalizing f g a b with
  | nil => simpa [lowRun] using And.intro hf hg
  | cons z L ih =>
    obtain ⟨e, p⟩ := z
    have hw : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
    have hq := hg.sub ((hw.const_mul (e : ℂ)).mul hf)
    have hv := hf.add ((hw.const_mul (p : ℂ)).mul hq)
    obtain ⟨h₁, h₂⟩ := ih _ _ hv hq
    refine ⟨h₁.congr_deriv ?_, h₂.congr_deriv ?_⟩ <;>
      simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, Complex.ofReal_zero,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply, mul_one, mul_zero, zero_mul, add_zero,
        sub_zero] <;> ring

def lowFlux (w : ℝ) : ℂ := (w : ℂ) / 2 + Complex.I * (clockCos 1 w : ℂ)

theorem lowFlux_restored (w : ℝ) : unitFlux w = (w : ℂ) * lowFlux w := by
  unfold unitFlux lowFlux
  ring

theorem lowFlux_zero : lowFlux 0 = Complex.I := by simp [lowFlux, clockCos_eq]

theorem lowFlux_gap : lowFlux 0 - conj (lowFlux 0) ≠ 0 := by
  rw [lowFlux_zero, Complex.conj_I, sub_neg_eq_add, ← two_mul]
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero

theorem lowFlux_smooth : ContDiffAt ℝ 2 lowFlux 0 := by
  have hc : ContDiffAt ℝ 2 (clockCos 1) 0 := by
    change ContDiffAt ℝ 2 (fun w => clockCos 1 w) 0
    simp_rw [clockCos_eq]
    exact ContDiffAt.sqrt (by fun_prop) (by norm_num)
  have hw : ContDiffAt ℝ 2 (fun w : ℝ => (w : ℂ)) 0 := Complex.ofRealCLM.contDiff.contDiffAt
  have h := Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hc
  exact (hw.div_const 2).add (contDiffAt_const.mul h)

def lowAlpha (L : List (ℝ × ℝ)) (w : ℝ) : ℂ :=
  let v := lowRun w L (1, lowFlux w)
  (v.2 - conj (lowFlux w) * v.1) / (lowFlux w - conj (lowFlux w))

theorem lowAlpha_zero (L : List (ℝ × ℝ)) : lowAlpha L 0 = 1 := by
  simp only [lowAlpha, lowRun_zero, mul_one, div_self lowFlux_gap]

theorem lowAlpha_eq {w : ℝ} (hw : w ≠ 0) (L : List (ℝ × ℝ)) :
    (scatter w L).1 = lowAlpha L w := by
  have hu : ((1 : ℂ), unitFlux w) = restoreFlux w (1, lowFlux w) := by
    rw [lowFlux_restored]
    rfl
  rw [scatter, hu, lowRun_restored]
  simp only [amplitudes, restoreFlux, lowAlpha, lowFlux_restored, map_mul, Complex.conj_ofReal]
  rw [mul_assoc (w : ℂ) (conj (lowFlux w)), ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hw)]

theorem lowAlpha_smooth (L : List (ℝ × ℝ)) : ContDiffAt ℝ 2 (lowAlpha L) 0 := by
  have hv := lowRun_smooth L (fun _ => 1) lowFlux contDiffAt_const lowFlux_smooth
  have hc := Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp 0 lowFlux_smooth
  have h := (hv.snd.sub (hc.mul hv.fst)).mul ((lowFlux_smooth.sub hc).inv lowFlux_gap)
  unfold lowAlpha
  simp only [div_eq_mul_inv]
  exact h

end SeedCore.V5.B5Shapiro
