import SeedCore.V5.EYMH.B4EYContinuity
import SeedCore.V5.EYMH.B4EYC1
import SeedCore.V5.EYMH.B4EYParametric

/-! # Pierwsza wariacja działania przed całkowaniem przez części -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set MeasureTheory

variable {a b : ℝ} {f v : Fields}

/-- Rzeczywista całkowalność gęstości w dziedzinie twierdzenia. -/
theorem density_integrable (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b) (hf : Regular a b f) :
    IntervalIntegrable (fun r => lagrangian αG lam r (jet f r)) volume a b :=
  (hf.jet_continuous.lagr (r := id) continuousOn_id (fun _ hr => radial_ne ha hr)
    αG lam).intervalIntegrable_of_Icc hab

theorem form_integrable (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hf : Regular a b f) (hv : Regular a b v) :
    IntervalIntegrable (fun r => firstForm αG lam r (jet f r) (jet v r)) volume a b :=
  (hf.jet_continuous.form hv.jet_continuous (r := id) continuousOn_id
    (fun _ hr => radial_ne ha hr) αG lam).intervalIntegrable_of_Icc hab

theorem action_on_line (αG lam t : ℝ) (hab : a ≤ b) (hf : Regular a b f) (hv : Regular a b v) :
    action αG lam a b (vary f v t) =
      ∫ r in a..b, lagrangian αG lam r (shift (jet f r) (jet v r) t) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro r hr
  exact congrArg (lagrangian αG lam r) (jet_vary hf hv t hr)

/-- Wszystkie cztery kierunki mogą być niezerowe jednocześnie.
Wariacji nie ograniczamy tu na końcach przedziału. -/
theorem first_variation (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hf : Regular a b f) (hv : Regular a b v) :
    HasDerivAt (fun t => action αG lam a b (vary f v t))
      (∫ r in a..b, firstForm αG lam r (jet f r) (jet v r)) 0 := by
  let F : ℝ → ℝ → ℝ := fun t r => lagrangian αG lam r (shift (jet f r) (jet v r) t)
  let D : ℝ → ℝ → ℝ := fun t r => firstForm αG lam r (shift (jet f r) (jet v r) t) (jet v r)
  have hF : ∀ t, ContinuousOn (F t) (Icc a b) := fun t =>
    (hf.jet_continuous.shifted hv.jet_continuous (continuousOn_const (c := t))).lagr
      (r := id) continuousOn_id (fun _ hr => radial_ne ha hr) αG lam
  have hD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc (-1) 1 ×ˢ Icc a b) := by
    have hm : MapsTo Prod.snd (Icc (-1 : ℝ) 1 ×ˢ Icc a b) (Icc a b) := fun _ h => h.2
    have hz := hf.jet_continuous.comp continuous_snd.continuousOn hm
    have hu := hv.jet_continuous.comp continuous_snd.continuousOn hm
    exact (hz.shifted hu continuous_fst.continuousOn).form hu
      (r := Prod.snd) continuous_snd.continuousOn (fun _ h => radial_ne ha h.2) αG lam
  have hd : ∀ r ∈ Icc a b, ∀ t, HasDerivAt (fun s => F s r) (D t r) t :=
    fun r hr t => lagrangian_derivative (jet f r) (jet v r) αG lam t (radial_ne ha hr)
  have he : (fun t => action αG lam a b (vary f v t)) =
      (fun t => ∫ r in a..b, F t r) := funext fun t => action_on_line αG lam t hab hf hv
  rw [he]
  simpa only [D, shift_zero] using differentiate_integral hab F D hF hD hd

end SeedCore.V5.B4EY
