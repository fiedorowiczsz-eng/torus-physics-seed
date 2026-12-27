import SeedCore.V5.EYMH.B4EYJet

/-! # Ciągłość gęstości i współczynników pierwszej wariacji -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord

variable {X : Type*} [TopologicalSpace X] {s : Set X}

/-- Ciągłość składników dżetu względem dowolnej przestrzeni parametrów. -/
structure JetContinuous (s : Set X) (z : X → Jet) : Prop where
  q : ∀ i, ContinuousOn (fun x => (z x).q i) s
  p : ∀ i, ContinuousOn (fun x => (z x).p i) s

variable {z u : X → Jet} {r : X → ℝ}

theorem Regular.jet_continuous {a b : ℝ} {f : Fields} (hf : Regular a b f) :
    JetContinuous (Icc a b) (jet f) :=
  ⟨fun i => (hf i).cont, fun i => (hf i).contDeriv⟩

theorem JetContinuous.comp {Y : Type*} [TopologicalSpace Y] {t : Set Y} {g : Y → X}
    (hz : JetContinuous s z) (hg : ContinuousOn g t) (hm : MapsTo g t s) :
    JetContinuous t (fun y => z (g y)) :=
  ⟨fun i => (hz.q i).comp' hg hm, fun i => (hz.p i).comp' hg hm⟩

theorem JetContinuous.shifted (hz : JetContinuous s z) (hu : JetContinuous s u)
    {t : X → ℝ} (ht : ContinuousOn t s) :
    JetContinuous s (fun x => shift (z x) (u x) (t x)) :=
  ⟨fun i => (hz.q i).add (ht.mul (hu.q i)), fun i => (hz.p i).add (ht.mul (hu.p i))⟩

theorem pair_continuous {x y : X → Four}
    (hx : ∀ i, ContinuousOn (fun p => x p i) s)
    (hy : ∀ i, ContinuousOn (fun p => y p i) s) :
    ContinuousOn (fun p => pair (x p) (y p)) s :=
  (((hx mass).mul (hy mass) |>.add ((hx logA).mul (hy logA))).add
    ((hx yangMills).mul (hy yangMills))).add ((hx higgs).mul (hy higgs))

theorem JetContinuous.metric (hz : JetContinuous s z)
    (hr : ContinuousOn r s) (h0 : ∀ x ∈ s, r x ≠ 0) :
    ContinuousOn (fun x => metricN (r x) ((z x).q mass)) s :=
  continuousOn_const.sub (((hz.q mass).const_mul 2).div hr h0)

theorem JetContinuous.kin (hz : JetContinuous s z) (hr : ContinuousOn r s) :
    ContinuousOn (fun x => kinetic (r x) ((z x).p yangMills) ((z x).p higgs)) s :=
  ((hz.p yangMills).pow 2).add
    (((hr.pow 2).const_mul (1 / 2 : ℝ)).mul ((hz.p higgs).pow 2))

theorem JetContinuous.pot (hz : JetContinuous s z)
    (hr : ContinuousOn r s) (h0 : ∀ x ∈ s, r x ≠ 0) (lam : ℝ) :
    ContinuousOn (fun x => potential lam (r x) ((z x).q yangMills) ((z x).q higgs)) s := by
  have hw := (hz.q yangMills).pow 2
  have hh := (hz.q higgs).pow 2
  have hden : ∀ x ∈ s, 2 * r x ^ 2 ≠ 0 :=
    fun x hx => mul_ne_zero two_ne_zero (pow_ne_zero _ (h0 x hx))
  exact ((((hw.sub (continuousOn_const (c := (1 : ℝ)))).pow 2).div
    ((hr.pow 2).const_mul 2) hden).add (hw.mul hh)).add
      (((hr.pow 2).const_mul (lam / 4)).mul ((hh.sub continuousOn_const).pow 2))

theorem JetContinuous.lagr (hz : JetContinuous s z)
    (hr : ContinuousOn r s) (h0 : ∀ x ∈ s, r x ≠ 0) (αG lam : ℝ) :
    ContinuousOn (fun x => lagrangian αG lam (r x) (z x)) s := by
  have he := ((hz.metric hr h0).mul (hz.kin hr)).add (hz.pot hr h0 lam)
  exact (hz.q logA).rexp.mul ((hz.p mass).sub (he.const_mul αG))

theorem JetContinuous.force_cont (hz : JetContinuous s z)
    (hr : ContinuousOn r s) (h0 : ∀ x ∈ s, r x ≠ 0) (αG lam : ℝ) (i : Coord) :
    ContinuousOn (fun x => force αG lam (r x) (z x) i) s := by
  have hw := hz.q yangMills
  have hh := hz.q higgs
  have hA := (hz.q logA).rexp
  cases i with
  | mass =>
    exact hA.mul ((((continuousOn_const (c := (2 : ℝ))).div hr h0).mul (hz.kin hr)).const_mul αG)
  | logA => exact hz.lagr hr h0 αG lam
  | yangMills =>
    have hdiv := ((hw.pow 2).sub (continuousOn_const (c := (1 : ℝ)))).div (hr.pow 2)
      (fun x hx => pow_ne_zero _ (h0 x hx))
    exact (hA.mul (hw.mul (hdiv.add (hh.pow 2)))).const_mul (-2 * αG)
  | higgs =>
    have h₁ := ((hw.pow 2).const_mul 2).mul hh
    have h₂ := (((hr.pow 2).const_mul lam).mul hh).mul
      ((hh.pow 2).sub (continuousOn_const (c := (1 : ℝ))))
    exact (hA.mul (h₁.add h₂)).const_mul (-αG)

theorem JetContinuous.momentum_cont (hz : JetContinuous s z)
    (hr : ContinuousOn r s) (h0 : ∀ x ∈ s, r x ≠ 0) (αG : ℝ) (i : Coord) :
    ContinuousOn (fun x => momentum αG (r x) (z x) i) s := by
  have hA := (hz.q logA).rexp
  have hAN := hA.mul (hz.metric hr h0)
  cases i with
  | mass => exact hA
  | logA => exact continuousOn_const
  | yangMills => exact (hAN.mul (hz.p yangMills)).const_mul (-2 * αG)
  | higgs => exact ((hAN.mul (hr.pow 2)).mul (hz.p higgs)).const_mul (-αG)

theorem JetContinuous.form (hz : JetContinuous s z) (hu : JetContinuous s u)
    (hr : ContinuousOn r s) (h0 : ∀ x ∈ s, r x ≠ 0) (αG lam : ℝ) :
    ContinuousOn (fun x => firstForm αG lam (r x) (z x) (u x)) s := by
  have hq := pair_continuous (x := fun x => force αG lam (r x) (z x)) (y := fun x => (u x).q)
    (hz.force_cont hr h0 αG lam) hu.q
  have hp := pair_continuous (x := fun x => momentum αG (r x) (z x)) (y := fun x => (u x).p)
    (hz.momentum_cont hr h0 αG) hu.p
  exact hq.add hp

end SeedCore.V5.B4EY
