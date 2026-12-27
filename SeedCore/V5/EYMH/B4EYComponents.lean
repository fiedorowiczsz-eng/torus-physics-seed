import SeedCore.V5.EYMH.B4EYVariation
import SeedCore.V5.EYMH.B4EYEuler

/-! # Rozdzielenie czterech niezależnych wariacji -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord MeasureTheory

variable {a b : ℝ} {f v : Fields}

def sumFour (x : Four) : ℝ := x mass + x logA + x yangMills + x higgs

theorem sumFour_zero {x : Four} (h : ∀ i, x i = 0) : sumFour x = 0 := by
  simp only [sumFour, h, add_zero]

theorem integrate_four (g : Fields) (h : ∀ i, IntervalIntegrable (g i) volume a b) :
    (∫ r in a..b, sumFour (fun i => g i r)) = sumFour (fun i => ∫ r in a..b, g i r) := by
  unfold sumFour
  have h₁ : IntervalIntegrable (fun r => g mass r + g logA r) volume a b :=
    (h mass).add (h logA)
  have h₂ : IntervalIntegrable (fun r => g mass r + g logA r + g yangMills r) volume a b :=
    h₁.add (h yangMills)
  rw [intervalIntegral.integral_add h₂ (h higgs), intervalIntegral.integral_add h₁ (h yangMills),
    intervalIntegral.integral_add (h mass) (h logA)]

theorem Regular.cont_force (hf : Regular a b f) (ha : 0 < a) (αG lam : ℝ) (i : Coord) :
    ContinuousOn (radialForce αG lam f i) (Icc a b) :=
  hf.jet_continuous.force_cont (r := id) continuousOn_id (fun _ hr => radial_ne ha hr) αG lam i

theorem Regular.cont_momentum (hf : Regular a b f) (ha : 0 < a) (αG : ℝ) (i : Coord) :
    ContinuousOn (radialMomentum αG f i) (Icc a b) :=
  hf.jet_continuous.momentum_cont (r := id) continuousOn_id (fun _ hr => radial_ne ha hr) αG i

def componentForm (αG lam : ℝ) (f v : Fields) (i : Coord) (r : ℝ) : ℝ :=
  radialForce αG lam f i r * v i r + radialMomentum αG f i r * deriv (v i) r

theorem form_is_sum (αG lam : ℝ) (f v : Fields) (r : ℝ) :
    firstForm αG lam r (jet f r) (jet v r) =
      sumFour (fun i => componentForm αG lam f v i r) := by
  unfold firstForm pair componentForm radialForce radialMomentum sumFour jet
  ring

theorem first_variation_components (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hf : Regular a b f) (hv : Regular a b v) :
    HasDerivAt (fun t => action αG lam a b (vary f v t))
      (sumFour fun i => ∫ r in a..b, componentForm αG lam f v i r) 0 := by
  have hi : ∀ i, IntervalIntegrable (componentForm αG lam f v i) volume a b := fun i =>
    (((hf.cont_force ha αG lam i).mul (hv i).cont).add
      ((hf.cont_momentum ha αG i).mul (hv i).contDeriv)).intervalIntegrable_of_Icc hab
  refine (first_variation αG lam ha hab hf hv).congr_deriv ?_
  rw [← integrate_four _ hi]
  exact intervalIntegral.integral_congr fun r _ => form_is_sum αG lam f v r

/-- Wariacja w pojedynczej składowej. -/
def single (i : Coord) (φ : ℝ → ℝ) : Fields := fun j => if j = i then φ else 0

theorem regular_single {φ : ℝ → ℝ} (hφ : C1 a b φ) (i : Coord) :
    Regular a b (single i φ) := by
  intro j
  unfold single
  split
  · exact hφ
  · exact C1.const a b 0

theorem fixed_single {φ : ℝ → ℝ} (ha : φ a = 0) (hb : φ b = 0) (i : Coord) :
    FixedEnds a b (single i φ) := by
  intro j
  by_cases h : j = i <;> simp [single, h, ha, hb]

theorem firstForm_single (αG lam : ℝ) (f : Fields) (i : Coord) (φ : ℝ → ℝ) (r : ℝ) :
    firstForm αG lam r (jet f r) (jet (single i φ) r) =
      radialForce αG lam f i r * φ r + radialMomentum αG f i r * deriv φ r := by
  cases i <;> simp [firstForm, pair, jet, single, radialForce, radialMomentum]

theorem first_variation_single (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b) (hf : Regular a b f)
    (i : Coord) {φ : ℝ → ℝ} (hφ : C1 a b φ) :
    HasDerivAt (fun t => action αG lam a b (vary f (single i φ) t))
      (∫ r in a..b, radialForce αG lam f i r * φ r + radialMomentum αG f i r * deriv φ r) 0 := by
  refine (first_variation αG lam ha hab hf (regular_single hφ i)).congr_deriv ?_
  exact intervalIntegral.integral_congr fun r _ => firstForm_single αG lam f i φ r

end SeedCore.V5.B4EY
