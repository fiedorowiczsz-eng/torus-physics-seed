import SeedCore.L0_Seed
/-! Read real coordinates in the two eigendirections of a quarter-turn.
The change of basis B takes (x,y) to (x+iy,x-iy). Its two-form, evaluated
on real columns and on the two eigenlines, supplies the scalar dictionary.
Only the canonical L0 determinant covariance is used as a Seed root. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Geometry85.Plane
open SeedCore.L0_Seed
open Complex (I)
open scoped ComplexConjugate

def xy (x y : ℝ) : SeedPair := (↑x, ↑y)
def B := linearStep 1 I 1 (-I)
def scale : ℂ := 1 * (-I) - I * 1

theorem area (u v : SeedPair) :
    canonicalWedge (B u) (B v) = scale * canonicalWedge u v :=
  linearStep_wedge 1 I 1 (-I) u v

theorem read (x y : ℝ) : B (xy x y) = (⟨x,y⟩, ⟨x,-y⟩) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [B, linearStep, xy, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im] <;> ring

/-- Recover a complex scalar from its area in the B frame, without field division. -/
theorem faithful {a b : ℂ} (h : scale * a = scale * b) : a = b := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [scale,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.one_re,Complex.one_im] at hre him
  exact Complex.ext (by linarith only [him]) (by linarith only [hre])

theorem orient (x y s t : ℝ) :
    (↑x : ℂ)*↑t - ↑y*↑s = ↑(x*t - y*s) := by
  apply faithful
  change scale * canonicalWedge (xy x y) (xy s t) = _
  rw [← area,read,read]
  apply Complex.ext <;>
    simp only [canonicalWedge,scale,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.one_re,Complex.one_im] <;> ring

theorem ofReal_mul (r s : ℝ) : (↑(r*s) : ℂ) = ↑r*↑s := by
  simpa only [show ((0 : ℝ) : ℂ) = 0 from rfl,zero_mul,sub_zero] using (orient r 0 0 s).symm

theorem ofReal_sub (r s : ℝ) : (↑(r-s) : ℂ) = ↑r-↑s := by
  simpa only [show ((1 : ℝ) : ℂ) = 1 from rfl,mul_one] using (orient r s 1 1).symm

theorem ofReal_neg (r : ℝ) : (↑(-r) : ℂ) = -↑r := by
  simpa only [show ((0 : ℝ) : ℂ) = 0 from rfl,zero_sub] using ofReal_sub 0 r

theorem ofReal_add (r s : ℝ) : (↑(r+s) : ℂ) = ↑r+↑s := by
  simpa only [ofReal_neg,sub_neg_eq_add] using ofReal_sub r (-s)

theorem ofReal_pow (r : ℝ) (n : ℕ) : (↑(r^n) : ℂ) = ↑r^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ,ofReal_mul,ih,pow_succ]

theorem ofReal_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (↑(∑ i ∈ s, f i) : ℂ) = ∑ i ∈ s, (↑(f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | insert x s h ih => rw [Finset.sum_insert h,ofReal_add,ih,Finset.sum_insert h]

theorem ofReal_prod {α : Type*} (s : Finset α) (f : α → ℝ) :
    (↑(∏ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (↑(f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty]; rfl
  | insert x s h ih => rw [Finset.prod_insert h,ofReal_mul,ih,Finset.prod_insert h]

theorem eigen : B (I,1) = (-scale,0) := by
  apply Prod.ext <;> simp only [B,linearStep,scale] <;> ring

/-- Project the lower eigencoordinate by pairing against the upper eigenline. -/
theorem reflect (z : ℂ) : conj z = ↑z.re - ↑z.im*I := by
  have h := area (xy z.re z.im) (I,1)
  have readZ : B (xy z.re z.im) = (z,conj z) := by
    rw [read]; rfl
  rw [readZ,eigen] at h
  simp only [canonicalWedge,xy,mul_zero,zero_sub,mul_neg,neg_neg,mul_one] at h
  apply faithful
  rwa [mul_comm scale (conj z)]

theorem conj_ofReal (r : ℝ) : conj (r : ℂ) = ↑r := by
  rw [reflect,Complex.ofReal_re,Complex.ofReal_im,show ((0 : ℝ) : ℂ) = 0 from rfl,
    zero_mul,sub_zero]

theorem conj_I : conj I = -I := by
  rw [reflect,Complex.I_re,Complex.I_im,show ((0 : ℝ) : ℂ) = 0 from rfl,
    show ((1 : ℝ) : ℂ) = 1 from rfl,one_mul,zero_sub]

/-- On the real plane, quarter-turning a vector supplies its second column.
In the complex chart the two eigencomponents acquire opposite phases. -/
theorem quarter (z : ℂ) : B (xy (-z.im) z.re) = (I*z,-I*conj z) := by
  rw [read]
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem mul_conj (z : ℂ) : z * conj z = ↑(Complex.normSq z) := by
  have h := area (xy z.re z.im) (xy (-z.im) z.re)
  have readZ : B (xy z.re z.im) = (z,conj z) := by rw [read]; rfl
  rw [readZ,quarter] at h
  simp only [canonicalWedge,xy] at h
  rw [orient,mul_neg z.im z.im,sub_neg_eq_add] at h
  apply faithful
  change scale * (z * conj z) = scale * (↑(z.re * z.re + z.im * z.im) : ℂ)
  rw [← h]
  unfold scale
  ring

theorem I_mul_I : I*I = -1 := by
  have h := mul_conj I
  rw [conj_I,mul_neg] at h
  have hI : Complex.normSq I = 1 := by
    change (0 : ℝ)*0 + 1*1 = 1
    ring
  rw [hI,show ((1 : ℝ) : ℂ) = 1 from rfl] at h
  simpa only [neg_neg] using congrArg Neg.neg h

theorem I_sq : I^2 = -1 := by rw [sq,I_mul_I]
theorem I_ne_zero : I ≠ 0 := by
  intro h
  have m := I_mul_I
  rw [h,zero_mul] at m
  exact one_ne_zero (neg_eq_zero.mp m.symm)

theorem I_pow_four : I^4 = 1 := by rw [show 4 = 2*2 by rfl,pow_mul,I_sq,neg_one_sq]

theorem ofReal_inv (r : ℝ) : (↑(r⁻¹) : ℂ) = (↑r)⁻¹ := by
  rw [Complex.inv_def,conj_ofReal,← ofReal_mul]
  have axis : Complex.normSq (↑r : ℂ) = r*r := by
    change r*r + 0*0 = r*r
    ring
  rw [axis]
  congr 1
  by_cases h : r = 0
  · rw [h,inv_zero,zero_mul]
  · field_simp

theorem ofReal_div (r s : ℝ) : (↑(r/s) : ℂ) = ↑r/↑s := by
  change (↑(r/s) : ℂ) = ↑r * (↑s : ℂ)⁻¹
  rw [div_eq_mul_inv,ofReal_mul,ofReal_inv]

theorem div_real (z : ℂ) (r : ℝ) : z/(↑r : ℂ) = z * ↑(r⁻¹) := by
  change z * (↑r : ℂ)⁻¹ = z * ↑(r⁻¹)
  rw [ofReal_inv]

theorem div_ofReal_re (z : ℂ) (r : ℝ) : (z/(↑r : ℂ)).re = z.re/r := by
  rw [div_real,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]

theorem div_ofReal_im (z : ℂ) (r : ℝ) : (z/(↑r : ℂ)).im = z.im/r := by
  rw [div_real,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,div_eq_mul_inv]

theorem div_ofNat_re (z : ℂ) (n : ℕ) [n.AtLeastTwo] :
    (z / (ofNat(n) : ℂ)).re = z.re/ofNat(n) := div_ofReal_re z (↑n)

theorem div_ofNat_im (z : ℂ) (n : ℕ) [n.AtLeastTwo] :
    (z / (ofNat(n) : ℂ)).im = z.im/ofNat(n) := div_ofReal_im z (↑n)

end Geometry85.Plane
