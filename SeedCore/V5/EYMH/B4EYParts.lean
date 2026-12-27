import SeedCore.V5.EYMH.B4EYComponents
import SeedCore.V5.EYMH.B4EYWeak

/-! # Pełna pierwsza wariacja z wyrazem brzegowym -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord MeasureTheory

variable {a b : ℝ} {f v : Fields}

theorem ClassicalData.momentum_c1 (hf : ClassicalData a b f) (ha : 0 < a) (αG : ℝ) (i : Coord) :
    C1 a b (radialMomentum αG f i) := by
  have hA := hf.reg.lapse_c1
  have hAN := hA.mul (hf.reg.metric_c1 ha)
  cases i with
  | mass => exact hA
  | logA => exact C1.const a b 0
  | yangMills => exact (C1.const a b (-2 * αG)).mul (hAN.mul hf.yangMills₂)
  | higgs => exact (C1.const a b (-αG)).mul ((hAN.mul (C1.id a b).square).mul hf.higgs₂)

/-- Obliczona reszta równania, ze znakiem `∂L/∂q - d(∂L/∂q')/dr`. -/
def residual (αG lam : ℝ) (f : Fields) (i : Coord) (r : ℝ) : ℝ :=
  radialForce αG lam f i r - deriv (radialMomentum αG f i) r

def boundary (αG : ℝ) (f v : Fields) (r : ℝ) : ℝ :=
  pair (momentum αG r (jet f r)) (jet v r).q

def bulk (αG lam : ℝ) (f v : Fields) (r : ℝ) : ℝ :=
  pair (fun i => residual αG lam f i r) (jet v r).q

theorem boundary_explicit (αG : ℝ) (f v : Fields) (r : ℝ) :
    boundary αG f v r = Real.exp (f logA r) *
      (v mass r - αG * metricN r (f mass r) *
        (2 * deriv (f yangMills) r * v yangMills r + r ^ 2 * deriv (f higgs) r * v higgs r)) := by
  simp only [boundary, pair, momentum, jet]
  ring

theorem ClassicalData.cont_residual (hf : ClassicalData a b f) (ha : 0 < a)
    (αG lam : ℝ) (i : Coord) : ContinuousOn (residual αG lam f i) (Icc a b) :=
  (hf.reg.cont_force ha αG lam i).sub (hf.momentum_c1 ha αG i).contDeriv

theorem residual_zero_iff (αG lam : ℝ) (ha : 0 < a) (hf : ClassicalData a b f)
    {r : ℝ} (hr : r ∈ Icc a b) (i : Coord) :
    residual αG lam f i r = 0 ↔ EulerComponent αG lam f r i := by
  rw [euler_component_iff αG lam f (radial_ne ha hr), residual, sub_eq_zero]
  have hd := ((hf.momentum_c1 ha αG i).diff r hr).hasDerivAt
  exact ⟨fun h => hd.congr_deriv h.symm, fun h => h.deriv.symm⟩

theorem parts_component (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b) (hf : ClassicalData a b f)
    (i : Coord) {φ : ℝ → ℝ} (hv : C1 a b φ) :
    (∫ r in a..b, radialForce αG lam f i r * φ r + radialMomentum αG f i r * deriv φ r) =
      radialMomentum αG f i b * φ b - radialMomentum αG f i a * φ a +
        ∫ r in a..b, residual αG lam f i r * φ r := by
  have hp := hf.momentum_c1 ha αG i
  exact parts_scalar hab hp.cont (hf.reg.cont_force ha αG lam i) hp.contDeriv
    (fun r hr => (hp.diff r (mem_Icc_of_Ioo hr)).hasDerivAt) hv

/-- Przeniesienie pochodnych ze wszystkich wariacji. W szczególności nie
odrzucamy wyrazu brzegowego przy nieustalonych końcach. -/
theorem first_variation_parts (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hf : ClassicalData a b f) (hv : Regular a b v) :
    HasDerivAt (fun t => action αG lam a b (vary f v t))
      (boundary αG f v b - boundary αG f v a + ∫ r in a..b, bulk αG lam f v r) 0 := by
  let g : Fields := fun i r => residual αG lam f i r * v i r
  have hi : ∀ i, IntervalIntegrable (g i) volume a b := fun i =>
    ((hf.cont_residual ha αG lam i).mul (hv i).cont).intervalIntegrable_of_Icc hab
  have he : (∫ r in a..b, bulk αG lam f v r) = sumFour (fun i => ∫ r in a..b, g i r) :=
    integrate_four g hi
  refine (first_variation_components αG lam ha hab hf.reg hv).congr_deriv ?_
  rw [he]
  have hi' : ∀ i, (∫ r in a..b, componentForm αG lam f v i r) =
      radialMomentum αG f i b * v i b - radialMomentum αG f i a * v i a +
        ∫ r in a..b, g i r := fun i => parts_component αG lam ha hab hf i (hv i)
  simp only [sumFour, hi', boundary, pair, radialMomentum, jet]
  ring

theorem boundary_fixed (αG : ℝ) (f : Fields) (he : FixedEnds a b v) :
    boundary αG f v b - boundary αG f v a = 0 := by
  rw [boundary_explicit, boundary_explicit]
  simp only [(he mass).1, (he mass).2, (he yangMills).1, (he yangMills).2,
    (he higgs).1, (he higgs).2, mul_zero, add_zero, sub_zero]

theorem first_variation_fixed (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hf : ClassicalData a b f) (hv : Regular a b v) (he : FixedEnds a b v) :
    HasDerivAt (fun t => action αG lam a b (vary f v t))
      (∫ r in a..b, bulk αG lam f v r) 0 := by
  have h := first_variation_parts αG lam ha hab hf hv
  rw [boundary_fixed αG f he, zero_add] at h
  exact h

end SeedCore.V5.B4EY
