import SeedCore.V5.EYMH.B4EYBase
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-! # Pochodna gęstości w ośmiu niezależnych kierunkach -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Coord

def sourceW (r w h : ℝ) : ℝ := w * ((w ^ 2 - 1) / r ^ 2 + h ^ 2)

def sourceH (lam r w h : ℝ) : ℝ := 2 * w ^ 2 * h + lam * r ^ 2 * h * (h ^ 2 - 1)

def pair (x y : Four) : ℝ :=
  x mass * y mass + x logA * y logA + x yangMills * y yangMills + x higgs * y higgs

/-- Współczynniki części bez pochodnych wariacji. -/
def force (αG lam r : ℝ) (z : Jet) : Four
  | mass => Real.exp (z.q logA) *
      (αG * (2 / r * kinetic r (z.p yangMills) (z.p higgs)))
  | logA => lagrangian αG lam r z
  | yangMills => (-2 * αG) * (Real.exp (z.q logA) * sourceW r (z.q yangMills) (z.q higgs))
  | higgs => -αG * (Real.exp (z.q logA) * sourceH lam r (z.q yangMills) (z.q higgs))

/-- Współczynniki części z pochodnymi wariacji. -/
def momentum (αG r : ℝ) (z : Jet) : Four
  | mass => Real.exp (z.q logA)
  | logA => 0
  | yangMills => (-2 * αG) *
      (Real.exp (z.q logA) * metricN r (z.q mass) * z.p yangMills)
  | higgs => -αG *
      (Real.exp (z.q logA) * metricN r (z.q mass) * r ^ 2 * z.p higgs)

def firstForm (αG lam r : ℝ) (z u : Jet) : ℝ :=
  pair (force αG lam r z) u.q + pair (momentum αG r z) u.p

theorem affine_derivative (x y t : ℝ) : HasDerivAt (fun s => x + s * y) y t := by
  simpa only [one_mul] using (((hasDerivAt_id' t).mul_const y).const_add x)

theorem shift_q (z u : Jet) (t : ℝ) (i : Coord) :
    HasDerivAt (fun s => (shift z u s).q i) (u.q i) t :=
  affine_derivative _ _ _

theorem shift_p (z u : Jet) (t : ℝ) (i : Coord) :
    HasDerivAt (fun s => (shift z u s).p i) (u.p i) t :=
  affine_derivative _ _ _

theorem kinetic_derivative (z u : Jet) (r t : ℝ) :
    HasDerivAt (fun s => kinetic r ((shift z u s).p yangMills) ((shift z u s).p higgs))
      (2 * (shift z u t).p yangMills * u.p yangMills + r ^ 2 * (shift z u t).p higgs * u.p higgs) t := by
  have hw := (shift_p z u t yangMills).fun_pow 2
  have hh := (shift_p z u t higgs).fun_pow 2
  refine (hw.add (hh.const_mul ((1 / 2 : ℝ) * r ^ 2))).congr_deriv ?_
  ring

theorem potential_derivative (z u : Jet) (lam t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s => potential lam r ((shift z u s).q yangMills) ((shift z u s).q higgs))
      (2 * sourceW r ((shift z u t).q yangMills) ((shift z u t).q higgs) * u.q yangMills +
        sourceH lam r ((shift z u t).q yangMills) ((shift z u t).q higgs) * u.q higgs) t := by
  have hw := (shift_q z u t yangMills).fun_pow 2
  have hh := (shift_q z u t higgs).fun_pow 2
  have h₁ := ((hw.sub_const 1).fun_pow 2).div_const (2 * r ^ 2)
  have h₂ := hw.mul hh
  have h₃ := ((hh.sub_const 1).fun_pow 2).const_mul (lam / 4 * r ^ 2)
  refine ((h₁.add h₂).add h₃).congr_deriv ?_
  unfold sourceW sourceH
  field_simp [hr]
  ring

def energyRate (lam r : ℝ) (z u : Jet) : ℝ :=
  -(2 * u.q mass / r) * kinetic r (z.p yangMills) (z.p higgs) +
    metricN r (z.q mass) * (2 * z.p yangMills * u.p yangMills + r ^ 2 * z.p higgs * u.p higgs) +
    (2 * sourceW r (z.q yangMills) (z.q higgs) * u.q yangMills +
      sourceH lam r (z.q yangMills) (z.q higgs) * u.q higgs)

theorem energy_derivative (z u : Jet) (lam t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s => energy lam r (shift z u s)) (energyRate lam r (shift z u t) u) t := by
  have hN := (((shift_q z u t mass).const_mul 2).div_const r).const_sub 1
  refine ((hN.mul (kinetic_derivative z u r t)).add
    (potential_derivative z u lam t hr)).congr_deriv ?_
  unfold energyRate metricN
  ring

theorem collect_firstForm (αG lam r : ℝ) (z u : Jet) :
    Real.exp (z.q logA) * u.q logA * (z.p mass - αG * energy lam r z) +
      Real.exp (z.q logA) * (u.p mass - αG * energyRate lam r z u) =
    firstForm αG lam r z u := by
  unfold firstForm pair energyRate
  simp only [force, momentum, lagrangian]
  ring

/-- Pochodna po parametrze w dowolnym punkcie prostej w przestrzeni dżetów. -/
theorem lagrangian_derivative (z u : Jet) (αG lam t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s => lagrangian αG lam r (shift z u s))
      (firstForm αG lam r (shift z u t) u) t := by
  have he := (energy_derivative z u lam t hr).const_mul αG
  refine ((shift_q z u t logA).exp.mul ((shift_p z u t mass).sub he)).congr_deriv ?_
  exact collect_firstForm αG lam r (shift z u t) u

/-- Kierunek współrzędny. -/
def basis (i : Coord) : Four := fun j => if j = i then 1 else 0

theorem pair_basis (x : Four) (i : Coord) : pair x (basis i) = x i := by
  cases i <;> simp [pair, basis]

theorem pair_zero (x : Four) : pair x 0 = 0 := by simp [pair]

/-- Definicje przez faktyczne pochodne cząstkowe gęstości. -/
def dValue (αG lam r : ℝ) (z : Jet) (i : Coord) : ℝ :=
  deriv (fun s => lagrangian αG lam r (shift z ⟨basis i, 0⟩ s)) 0

def dSlope (αG lam r : ℝ) (z : Jet) (i : Coord) : ℝ :=
  deriv (fun s => lagrangian αG lam r (shift z ⟨0, basis i⟩ s)) 0

theorem dValue_eq (αG lam : ℝ) {r : ℝ} (hr : r ≠ 0) (z : Jet) (i : Coord) :
    dValue αG lam r z i = force αG lam r z i := by
  simpa only [dValue, firstForm, shift_zero, pair_basis, pair_zero, add_zero] using
    (lagrangian_derivative z ⟨basis i, 0⟩ αG lam 0 hr).deriv

theorem dSlope_eq (αG lam : ℝ) {r : ℝ} (hr : r ≠ 0) (z : Jet) (i : Coord) :
    dSlope αG lam r z i = momentum αG r z i := by
  simpa only [dSlope, firstForm, shift_zero, pair_basis, pair_zero, zero_add] using
    (lagrangian_derivative z ⟨0, basis i⟩ αG lam 0 hr).deriv

end SeedCore.V5.B4EY
