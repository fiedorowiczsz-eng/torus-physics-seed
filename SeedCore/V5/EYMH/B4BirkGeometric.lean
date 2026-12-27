import SeedCore.V5.EYMH.B4BirkConstraints

/-!
Direct coordinate definition using derivatives of Christoffel symbols of the
first kind. This gives an alternative statement of the hypothesis that uses
only the metric functions, their inverse, coordinate differentiation and
four-term index sums. The jet implementation is proved equal to it.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.Areal

open Axis

variable (m : Areal)

def gradientEntry (i j k : Axis) (x : Event) : ℝ := lineDeriv ℝ (m.metric j k) x i.dir

def christoffel (a b c : Axis) (x : Event) : ℝ :=
  (m.gradientEntry b a c x + m.gradientEntry c a b x - m.gradientEntry a b c x) / 2

def contraction (x : Event) (f : Axis → Axis → ℝ) : ℝ :=
  sum4 fun i => sum4 fun j => (m.atEvent x).inv i j * f i j

def gammaProduct (x : Event) (a b c d : Axis) : ℝ :=
  m.contraction x fun i j => m.christoffel i a b x * m.christoffel j c d x

def riemannTensor (x : Event) (a b c d : Axis) : ℝ :=
  lineDeriv ℝ (m.christoffel a b d) x c.dir - lineDeriv ℝ (m.christoffel a b c) x d.dir +
    m.gammaProduct x a d b c - m.gammaProduct x a c b d

def ricciTensor (x : Event) (b d : Axis) : ℝ :=
  m.contraction x fun a c => m.riemannTensor x a b c d

def einsteinTensor (x : Event) (i j : Axis) : ℝ :=
  m.ricciTensor x i j - m.contraction x (m.ricciTensor x) / 2 * m.metric i j x

variable {m} {x : Event} {U : Set Plane}

theorem contraction_eq (m : Areal) (x : Event) (f : Axis → Axis → ℝ) :
    m.contraction x f = (m.atEvent x).trace f := ((m.atEvent x).trace_eq f).symm

theorem christoffel_eq (hs : m.SmoothAt x.1) (a b c : Axis) :
    m.christoffel a b c x = (m.atEvent x).C a b c := by
  unfold christoffel gradientEntry Data.C
  rw [(metric_deriv (x := x) hs b a c).lineDeriv, (metric_deriv (x := x) hs c a b).lineDeriv,
    (metric_deriv (x := x) hs a b c).lineDeriv]

theorem christoffel_deriv (h : m.RegularOn U) (hx : x.1 ∈ U) (i a b c : Axis) :
    lineDeriv ℝ (m.christoffel a b c) x i.dir =
      ((m.atEvent x).ddg i b a c + (m.atEvent x).ddg i c a b -
        (m.atEvent x).ddg i a b c) / 2 := by
  have hd := metric_deriv₂ (x := x) h hx i
  have h₁ := hd b a c
  have h₂ := hd c a b
  have h₃ := hd a b c
  unfold HasLineDerivAt at h₁ h₂ h₃
  exact (((h₁.add h₂).sub h₃).div_const 2).deriv

theorem gammaProduct_eq (hs : m.SmoothAt x.1) (a b c d : Axis) :
    m.gammaProduct x a b c d = (m.atEvent x).CC a b c d := by
  simp only [gammaProduct, contraction_eq, christoffel_eq (x := x) hs, Data.CC]

theorem riemann_eq (h : m.RegularOn U) (hx : x.1 ∈ U) (a b c d : Axis) :
    m.riemannTensor x a b c d = (m.atEvent x).R a b c d := by
  let z := m.atEvent x
  rw [riemannTensor, christoffel_deriv (x := x) h hx, christoffel_deriv (x := x) h hx,
    gammaProduct_eq (x := x) (h.smooth hx), gammaProduct_eq (x := x) (h.smooth hx), Data.R]
  rw [z.ddg_swap c b, z.ddg_swap c a, z.ddg_swap d b, z.ddg_swap d c, z.ddg_swap d a]
  ring

theorem ricci_eq (h : m.RegularOn U) (hx : x.1 ∈ U) :
    m.ricciTensor x = (m.atEvent x).ric := by
  funext i j
  simp only [ricciTensor, contraction_eq, riemann_eq (x := x) h hx, Data.ric]

theorem einstein_eq (h : m.RegularOn U) (hx : x.1 ∈ U) :
    m.einsteinTensor x = (m.atEvent x).einstein := by
  funext i j
  rw [einsteinTensor, ricci_eq (x := x) h hx, contraction_eq, metric_eq]
  rfl

theorem solves_iff_tensor (h : m.RegularOn U) (k : ℝ) :
    m.Solves k U ↔ ∀ x : Event, x.1 ∈ U → Real.sin x.2.1 ≠ 0 →
      ∀ i j, m.einsteinTensor x i j = (m.atEvent x).source k i j := by
  constructor
  · intro he x hx hu i j
    rw [einstein_eq (x := x) h hx]
    exact he _ hx _ hu i j
  · intro he p hp θ hθ i j
    have hh := he (p, θ, 0) hp hθ i j
    rw [einstein_eq (x := (p, θ, 0)) h hp] at hh
    exact hh

end SeedCore.V5.B4Birk.Areal
