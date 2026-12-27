import SeedCore.V5.EYMH.B4EYBase
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Reguły klasy C¹ na pierścieniu -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord

variable {a b : ℝ} {u v : ℝ → ℝ} {f : Fields}

theorem C1.of_derivative (hc : ContinuousOn v (Icc a b))
    (hd : ∀ r ∈ Icc a b, HasDerivAt u (v r) r) : C1 a b u :=
  ⟨fun r hr => (hd r hr).differentiableAt, hc.congr fun r hr => (hd r hr).deriv⟩

theorem C1.id (a b : ℝ) : C1 a b (fun r => r) := C1.of_contDiff contDiff_id

theorem C1.mul (hu : C1 a b u) (hv : C1 a b v) : C1 a b (fun r => u r * v r) :=
  C1.of_derivative ((hu.contDeriv.mul hv.cont).add (hu.cont.mul hv.contDeriv))
    (fun r hr => (hu.diff r hr).hasDerivAt.mul (hv.diff r hr).hasDerivAt)

theorem C1.sub (hu : C1 a b u) (hv : C1 a b v) : C1 a b (fun r => u r - v r) :=
  C1.of_derivative (hu.contDeriv.sub hv.contDeriv)
    (fun r hr => (hu.diff r hr).hasDerivAt.sub (hv.diff r hr).hasDerivAt)

theorem C1.div (hu : C1 a b u) (hv : C1 a b v) (hn : ∀ r ∈ Icc a b, v r ≠ 0) :
    C1 a b (fun r => u r / v r) :=
  C1.of_derivative (((hu.contDeriv.mul hv.cont).sub (hu.cont.mul hv.contDeriv)).div
    (hv.cont.pow 2) (fun r hr => pow_ne_zero _ (hn r hr)))
    (fun r hr => (hu.diff r hr).hasDerivAt.div (hv.diff r hr).hasDerivAt (hn r hr))

theorem C1.exp (hu : C1 a b u) : C1 a b (fun r => Real.exp (u r)) :=
  C1.of_derivative (hu.cont.rexp.mul hu.contDeriv)
    (fun r hr => (hu.diff r hr).hasDerivAt.exp)

theorem C1.square (hu : C1 a b u) : C1 a b (fun r => u r ^ 2) := by
  simpa only [sq] using hu.mul hu

theorem radial_ne (ha : 0 < a) {r : ℝ} (hr : r ∈ Icc a b) : r ≠ 0 :=
  (ha.trans_le hr.1).ne'

theorem Regular.metric_c1 (hf : Regular a b f) (ha : 0 < a) :
    C1 a b (fun r => metricN r (f mass r)) :=
  (C1.const a b 1).sub (((C1.const a b 2).mul (hf mass)).div (C1.id a b)
    (fun _ hr => radial_ne ha hr))

theorem Regular.lapse_c1 (hf : Regular a b f) :
    C1 a b (fun r => Real.exp (f logA r)) := (hf logA).exp

end SeedCore.V5.B4EY
