import SeedCore.V5.EYMH.B4EYVariation

/-! # Rozdzielenie działania grawitacyjnego i działania materii -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord MeasureTheory

def geometryAction (a b : ℝ) (f : Fields) : ℝ :=
  ∫ r in a..b, Real.exp (f logA r) * deriv (f mass) r

/-- Dodatnia konwencja znaku dla energii materii na ustalonej metryce. -/
def matterAction (lam a b : ℝ) (f : Fields) : ℝ :=
  ∫ r in a..b, Real.exp (f logA r) * energy lam r (jet f r)

variable {a b : ℝ} {f v : Fields}

theorem C1.add {u w : ℝ → ℝ} (hu : C1 a b u) (hw : C1 a b w) :
    C1 a b (fun r => u r + w r) :=
  C1.of_derivative (hu.contDeriv.add hw.contDeriv)
    (fun r hr => (hu.diff r hr).hasDerivAt.add (hw.diff r hr).hasDerivAt)

theorem Regular.varied (hf : Regular a b f) (hv : Regular a b v) (t : ℝ) :
    Regular a b (vary f v t) := fun i => (hf i).add ((C1.const a b t).mul (hv i))

theorem matter_integrable (lam : ℝ) (ha : 0 < a) (hab : a ≤ b) (hf : Regular a b f) :
    IntervalIntegrable (fun r => Real.exp (f logA r) * energy lam r (jet f r)) volume a b := by
  have hj := hf.jet_continuous
  have h0 : ∀ r ∈ Icc a b, id r ≠ 0 := fun _ hr => radial_ne ha hr
  have hN := hj.metric continuousOn_id h0
  have he := (hN.mul (hj.kin (r := id) continuousOn_id)).add (hj.pot continuousOn_id h0 lam)
  exact ((hf logA).cont.rexp.mul he).intervalIntegrable_of_Icc hab

theorem action_split (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b) (hf : Regular a b f) :
    action αG lam a b f = geometryAction a b f - αG * matterAction lam a b f := by
  have hi : IntervalIntegrable (fun r => Real.exp (f logA r) * deriv (f mass) r) volume a b :=
    ((hf logA).cont.rexp.mul (hf mass).contDeriv).intervalIntegrable_of_Icc hab
  unfold action geometryAction matterAction
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi ((matter_integrable lam ha hab hf).const_mul αG)]
  apply intervalIntegral.integral_congr
  intro r _
  change Real.exp (f logA r) * (deriv (f mass) r - αG * energy lam r (jet f r)) = _
  ring

theorem geometryAction_invariant (a b t : ℝ) (f : Fields)
    (hm : v mass = 0) (hd : v logA = 0) :
    geometryAction a b (vary f v t) = geometryAction a b f := by
  have hm' : vary f v t mass = f mass := by funext x; simp [vary, hm]
  have hd' : vary f v t logA = f logA := by funext x; simp [vary, hd]
  rw [geometryAction, geometryAction, hm', hd']

theorem const_sub_stationary_iff (c : ℝ) (g : ℝ → ℝ) :
    HasDerivAt (fun x => c - g x) 0 0 ↔ HasDerivAt g 0 0 := by
  constructor
  · intro h
    simpa only [sub_sub_cancel, neg_zero] using h.const_sub c
  · intro h
    simpa only [neg_zero] using h.const_sub c

/-- Zmieniamy wyłącznie profile materii. Usuwa to problem znaku działania. -/
theorem matter_direction_iff (lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hf : Regular a b f) (hv : Regular a b v) (hm : v mass = 0) (hd : v logA = 0) :
    HasDerivAt (fun t => action 1 lam a b (vary f v t)) 0 0 ↔
      HasDerivAt (fun t => matterAction lam a b (vary f v t)) 0 0 := by
  have he : (fun t => action 1 lam a b (vary f v t)) =
      (fun t => geometryAction a b f - matterAction lam a b (vary f v t)) := by
    funext t
    rw [action_split 1 lam ha hab (hf.varied hv t), geometryAction_invariant _ _ _ _ hm hd, one_mul]
  rw [he, const_sub_stationary_iff]

end SeedCore.V5.B4EY
