import Mathlib.Basic.Real.Sign
import Mathlib.Data.Nat.Dist
import SeedCore.Bridges.Condense_CanonicalCharts_Bridge
import SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
import SID_Canonical.Act0_UnifiedPrimitives
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.InnerProductSpace.PiL2
import SeedCore.Bridges.Matter_InvariantMass_Bridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Independent proofs of archived statements, for a second, explicitly labelled graph.
The diagonal spinor carries the scalar character of Q. Its phase laws therefore
follow from the Q group law and conserved intensity, without a second trig proof.
The spatial formulas use the radius in L0 in two different coordinate conventions.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace SeedAlternatives

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_CanonicalCharts_Bridge
open SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge (norm_two rot_eq_exp)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (fourierPhase fourierPhase_eq)
open SID_Canonical.Act0_UnifiedPrimitives
open scoped ComplexConjugate

theorem diagonal (a : ℝ) (z : ℂ) : Q a (z,z) = (rot a*z,rot a*z) := by
  apply Prod.ext <;> simp only [Q,rot] <;> ring

theorem rot_unit (a : ℝ) : ‖rot a‖ ^ 2 = 1 := by
  have h := Q_preserves_normSq a (1,1)
  rw [diagonal] at h
  simp only [normSq,mul_one,norm_one,one_pow] at h
  linarith

theorem rot_comp (a b : ℝ) : rot (a+b) = rot a * rot b := by
  have h := Q_add a b (1,1)
  rw [diagonal,diagonal,diagonal] at h
  simpa only [mul_one] using (congrArg Prod.fst h).symm

theorem phase_norm (a : ℝ) : Complex.normSq (fourierPhase a) = 1 := by
  rw [Complex.normSq_eq_norm_sq,fourierPhase_eq,rot_unit]

theorem phase_cancel (a : ℝ) : conj (fourierPhase a) * fourierPhase a = 1 := by
  rw [mul_comm,Complex.mul_conj,phase_norm,Complex.ofReal_one]

theorem phase_add (a b : ℝ) : fourierPhase (a+b) = fourierPhase a * fourierPhase b := by
  rw [fourierPhase_eq,fourierPhase_eq,fourierPhase_eq,rot_comp]

theorem unit_turn (w : ℝ) (k : ℕ) : (rot w ^ 2) ^ k = rot (2 * ((k:ℝ) * w)) := by
  induction k with
  | zero => simp [rot]
  | succ k ih =>
    rw [pow_succ, ih, sq, ← rot_comp, ← rot_comp]
    push_cast
    congr 1
    ring

theorem inverse_phase (φ : ℝ) (z : ℂ) :
    (((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) * z).re ^ 2 +
    (((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) * z).im ^ 2 =
    z.re ^ 2 + z.im ^ 2 := by
  have eq : ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) = rot (-φ) := by
    simp [rot,sub_eq_add_neg]
  rw [← norm_two,← norm_two,eq,norm_mul,mul_pow,rot_unit,one_mul]

theorem relative_phase (φ : Matrix (Fin 2) (Fin 2) ℝ) :
    Complex.exp (↑(φ 0 0 + φ 1 1 - (φ 0 1 + φ 1 0)) * Complex.I) =
      Complex.exp (↑(φ 0 0)*Complex.I)*Complex.exp (↑(φ 1 1)*Complex.I) /
      (Complex.exp (↑(φ 0 1)*Complex.I)*Complex.exp (↑(φ 1 0)*Complex.I)) := by
  have nz (a : ℝ) : rot a ≠ 0 := by
    intro h
    simpa [h] using rot_unit a
  simp only [← rot_eq_exp]
  rw [← rot_comp,← rot_comp,eq_div_iff (nz _),← rot_comp,sub_add_cancel]

theorem metric (u v : SeedPair) :
    (normSq u + normSq v)^2 - ((coordinates u).1+(coordinates v).1)^2 -
        ((coordinates u).2.1+(coordinates v).2.1)^2 -
        ((coordinates u).2.2+(coordinates v).2.2)^2 +
        (normSq u - normSq v)^2 =
      (blochX u - blochX v)^2 + ‖blochC u-blochC v‖^2 := by
  have hu := bloch_radius_identity u
  have hv := bloch_radius_identity v
  rw [norm_two] at hu hv
  rw [coordinates_clock,coordinates_clock,norm_two,Complex.sub_re,Complex.sub_im]
  simp only [coordinates]
  linear_combination -2 * hu - 2 * hv

theorem coordinate_radius (u : SeedPair) :
    (coordinates u).1^2 + (coordinates u).2.1^2 + (coordinates u).2.2^2 =
    normSq u ^ 2 := by
  rw [coordinates_clock]
  have h := bloch_radius_identity u
  rw [norm_two] at h
  simp only [coordinates]
  linear_combination h

theorem pauli (z w : ℂ) :
    (2 * (conj z * w).re)^2 + (2 * (conj z * w).im)^2 +
        ((z.re^2+z.im^2)-(w.re^2+w.im^2))^2 =
      ((z.re^2+z.im^2)+(w.re^2+w.im^2))^2 := by
  have h := coordinate_radius (z,w)
  simp only [coordinates,blochX,normSq,Complex.star_def,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,norm_two] at h ⊢
  linear_combination h

theorem hopf_radius (z w : ℂ) :
    (2 * (z * star w).re)^2 + (2 * (z * star w).im)^2 +
        (Complex.normSq z-Complex.normSq w)^2 =
      (Complex.normSq z+Complex.normSq w)^2 := by
  have h := coordinate_radius (z,w)
  simp only [coordinates,blochX,normSq,Complex.star_def,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.normSq_eq_norm_sq] at h ⊢
  linear_combination h

/-- Kramers conjugation commutes with the quaternion action, even before normalization. -/
theorem kramers_action (a b : ℂ) (u : SeedPair) :
    linearStep a (-star b) b (star a) (kramersAntipode u) =
    kramersAntipode (linearStep a (-star b) b (star a) u) := by
  apply Prod.ext <;> simp only [linearStep,kramersAntipode,star_add,star_mul,
    star_star,star_neg] <;> ring

theorem su2_left (a b z w : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1) :
    ‖a*z-star b*w‖^2 + ‖b*z+star a*w‖^2 = ‖z‖^2+‖w‖^2 := by
  have hd : a * star a - -star b * b = 1 := by
    rw [neg_mul,sub_neg_eq_add,mul_comm (star b) b,Complex.star_def,
        Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq,h,Complex.ofReal_one]
  have r := linearStep_wedge a (-star b) b (star a) (z,w) (kramersAntipode (z,w))
  rw [kramers_action,hd,one_mul,act0_wedge_kramers_recovers_normSq,
      act0_wedge_kramers_recovers_normSq] at r
  simpa only [linearStep,normSq,neg_mul,sub_eq_add_neg] using Complex.ofReal_injective r

theorem su2_right (a b z w : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1) :
    (‖a*z-star b*w‖^2 + ‖b*z+star a*w‖^2)^2 = (‖z‖^2+‖w‖^2)^2 := by
  rw [su2_left a b z w h]

theorem su2 (a b z w : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1) :
    ‖a*z-star b*w‖^2 + ‖b*z+star a*w‖^2 = ‖z‖^2+‖w‖^2 ∧
    (‖a*z-star b*w‖^2 + ‖b*z+star a*w‖^2)^2 = (‖z‖^2+‖w‖^2)^2 :=
  ⟨su2_left a b z w h, su2_right a b z w h⟩

/-- The derivative at the identity determines the generator on the entire orbit. -/
theorem rot_generator (a : ℝ) : HasDerivAt rot (Complex.I * rot a) a := by
  have localRate : HasDerivAt (fun x => rot (x-a)) Complex.I a := by
    have d := (hasDerivAt_id' a).sub_const a
    simpa [rot] using d.cos.ofReal_comp.fun_add (d.sin.ofReal_comp.const_mul Complex.I)
  have group : (fun x => rot (x-a)*rot a) = rot := by
    funext x
    rw [← rot_comp,sub_add_cancel]
  have rate := localRate.mul_const (rot a)
  rw [group] at rate
  exact rate

/-- Integrate the generator by multiplying by the inverse exponential. -/
theorem character (a : ℝ) : rot a = Complex.exp (↑a*Complex.I) := by
  let g (t : ℝ) := rot t * Complex.exp (-(↑t*Complex.I))
  have dg (t : ℝ) : HasDerivAt g 0 t := by
    have e := ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).neg.cexp
    have d := (rot_generator t).mul e
    convert d using 1
    simp only [Complex.ofReal_one]
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (dg t).differentiableAt)
    (fun t => (dg t).deriv) a 0
  have h0 : g 0 = 1 := by simp [g,rot]
  rw [h0] at h
  change rot a * Complex.exp (-(↑a*Complex.I)) = 1 at h
  rw [Complex.exp_neg,← div_eq_mul_inv,div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h
  exact h

theorem phase_derivative (r t : ℝ) :
    HasDerivAt (fun s => fourierPhase (r*s)) ((r:ℂ)*Complex.I*fourierPhase (r*t)) t := by
  have rate : HasDerivAt (fun s => r*s) r t := by
    simpa using (hasDerivAt_id' t).const_mul r
  have d := (rot_generator (r*t)).scomp t rate
  simp only [Function.comp_def, Complex.real_smul, ← mul_assoc] at d
  simpa only [fourierPhase_eq] using d

theorem primitive_clock {n : ℕ} (h : n ≠ 0) :
    IsPrimitiveRoot (rot (Real.pi / n)^2) n := by
  rw [sq,← rot_comp,character]
  have eq : (↑(Real.pi / (n:ℝ) + Real.pi / n):ℂ)*Complex.I =
      2 * ↑Real.pi * Complex.I / n := by push_cast; ring
  rw [eq]
  exact Complex.isPrimitiveRoot_exp n h

theorem steps (k : ℕ) (a : ℝ) (u : SeedPair) : (Q a)^[k] u = Q (↑k*a) u := by
  induction k with
  | zero => simp [Q_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Q_add]
    push_cast
    congr 1
    ring

theorem state_formula (a : ℝ) (k : ℕ) : state a k = Q (↑k*a) (1,0) :=
  steps k a _

theorem axis_cancel (t : ℝ) : fourierPhase (-t) * fourierPhase t = 1 := by
  rw [← phase_add,neg_add_cancel]
  simp [fourierPhase]

theorem axis_norm (t : ℝ) : ‖fourierPhase t‖ = 1 := by
  have h := phase_norm t
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (fourierPhase t)]

theorem axis_X (w : ℝ) (u : SeedPair) :
    2 * (star (F w u).1 * (F w u).2).re = -(2 * (star u.1*u.2).re) := by
  have h := F_negates_blochX w u
  simp only [blochX,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im] at h ⊢
  linear_combination h

theorem axis_dial (w : ℝ) (u : SeedPair) :
    blochC (F w u) = fourierPhase (2*w)*blochC u := by
  rw [F_advances_blochC,fourierPhase_eq,two_mul,rot_comp,sq]

theorem axis_inverse (w : ℝ) (u : SeedPair) : F (-w) (F w u) = u := by
  have j : J (Q w (J u)) = Q w (J (J u)) := by
    apply Prod.ext <;> simp only [J,Q,star_add,star_mul,star_neg,Complex.star_def,
      Complex.conj_ofReal,Complex.conj_I] <;> ring
  rw [F,F,j,J_twice,Q_reversible]


/-! ## A transfer matrix and the two frequencies of a finite clock -/

open SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge (turnMap)

/-- A pair of eigenvectors of the same unimodular transfer map. The L0
wedge forces their eigenvalues to be reciprocal if they are independent. -/
theorem reciprocal_eigenvalues {a b c d u v : ℂ} {x y : SeedPair}
    (hd : a*d-b*c = 1) (hx : linearStep a b c d x = u • x)
    (hy : linearStep a b c d y = v • y) (hi : canonicalWedge x y ≠ 0) : u*v = 1 := by
  have he := linearStep_wedge a b c d x y
  rw [hx,hy,hd] at he
  have hs : canonicalWedge (u • x) (v • y) = (u*v)*canonicalWedge x y := by
    simp only [canonicalWedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [hs] at he
  exact mul_right_cancel₀ hi he

theorem transfer_eigenvector {u : ℂ} (hu : u ≠ 0) :
    linearStep (turnMap u) (-1) 1 0 (u,1) = u • ((u,1) : SeedPair) := by
  apply Prod.ext
  · simp only [linearStep,turnMap,Prod.smul_fst,smul_eq_mul,add_mul,inv_mul_cancel₀ hu]
    ring
  simp [linearStep]

theorem same_trace {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    turnMap u = turnMap v ↔ u = v ∨ u = v⁻¹ := by
  constructor
  · intro h
    by_cases hsame : u = v
    · exact Or.inl hsame
    have hsecond := transfer_eigenvector hv
    rw [← h] at hsecond
    have hpair : canonicalWedge (u,1) (v,1) ≠ 0 := by
      simpa only [canonicalWedge,mul_one,one_mul] using sub_ne_zero.mpr hsame
    have he := reciprocal_eigenvalues (by simp) (transfer_eigenvector hu) hsecond hpair
    exact Or.inr (by calc
      u = (u*v)*v⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hv,mul_one]
      _ = v⁻¹ := by rw [he,one_mul])
  rintro (rfl | rfl)
  · rfl
  simp only [turnMap,inv_inv,add_comm]

/-- At time j the (1,1) spinor has phase equal to the standard
character of the residue of j. Negative lifts use the opposite angle. -/
theorem sampled_rotation (n : ℕ) [NeZero n] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod n) = rot ((j:ℝ)*(2*Real.pi/n)) := by
  rw [ZMod.stdAddChar_coe,character]
  congr 1
  push_cast
  ring

theorem diagonal_powers (a : ℝ) (j : ℕ) :
    (Q a)^[j] (1,1) = (rot a^j,rot a^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,diagonal,pow_succ']

theorem clock_character (n : ℕ) [NeZero n] (j : ℕ) :
    ZMod.stdAddChar (1 : ZMod n)^j = ZMod.stdAddChar (j : ZMod n) := by
  have hp := congrArg Prod.fst ((diagonal_powers (2*Real.pi/n) j).symm.trans
    (steps j (2*Real.pi/n) (1,1)))
  rw [diagonal] at hp
  have h₁ : ZMod.stdAddChar (1 : ZMod n) = rot (2*Real.pi/n) := by
    simpa using sampled_rotation n 1
  have h₂ : ZMod.stdAddChar (j : ZMod n) = rot ((j:ℝ)*(2*Real.pi/n)) := by
    simpa using sampled_rotation n j
  rw [h₁,h₂]
  simpa only [mul_one] using hp

theorem opposite_frequencies {n : ℕ} [NeZero n] (x : ZMod n) :
    ((2*(ZMod.stdAddChar x).re:ℝ):ℂ) = ZMod.stdAddChar x + ZMod.stdAddChar (-x) := by
  have hp := sampled_rotation n x.val
  have hn := sampled_rotation n (-(x.val:ℤ))
  simp only [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val,neg_mul] at hp hn
  rw [hp,hn]
  apply Complex.ext <;> simp only [rot,Real.cos_neg,Real.sin_neg,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring

theorem lag_real_part (x : ZMod 19) :
    ((2*(ZMod.stdAddChar x).re:ℝ):ℂ) = ZMod.stdAddChar x + ZMod.stdAddChar (-x) :=
  opposite_frequencies x


/-! ## The invariant of a pair recovers the spin-diversity bilinear form -/

open SeedCore.Bridges.Matter_InvariantMass_Bridge (dispersion two_channels hopf_momentum intensity)
open scoped InnerProductSpace

theorem two_channel_polarization (u v : SeedPair) :
    2 * ‖canonicalWedge u v‖ ^ 2 = normSq u * normSq v -
      (blochX u * blochX v + (blochC u).im * (blochC v).im +
       (blochC u).re * (blochC v).re) := by
  have h := dispersion (![u,v] : Fin 2 → SeedPair)
  rw [two_channels,hopf_momentum] at h
  have hu := bloch_radius_identity u
  have hv := bloch_radius_identity v
  simp only [intensity,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    norm_two (blochC u + blochC v),Complex.add_re,Complex.add_im] at h
  rw [norm_two] at hu hv
  linear_combination -(h + hu + hv) / 2

def spinCoordinates (u : Fin 2 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (conj (u 0) * u 1).re, 2 * (conj (u 0) * u 1).im,
     Complex.normSq (u 0) - Complex.normSq (u 1)]

theorem spin_coordinates (u : Fin 2 → ℂ) :
    spinCoordinates u = !₂[blochX (u 0,u 1), (blochC (u 0,u 1)).im,
      (blochC (u 0,u 1)).re] := by
  have h := coordinates_clock (u 0,u 1)
  have he := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  have hx : 2 * (conj (u 0)*u 1).re = blochX (u 0,u 1) := by
    simp only [blochX,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [coordinates,Complex.star_def] at he hr
  rw [spinCoordinates,hx,he,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hr]

theorem spin_wedge (u v : Fin 2 → ℂ) :
    2 * Complex.normSq (u 0 * v 1 - u 1 * v 0) =
      (Complex.normSq (u 0) + Complex.normSq (u 1)) *
      (Complex.normSq (v 0) + Complex.normSq (v 1)) -
      ⟪spinCoordinates u,spinCoordinates v⟫_ℝ := by
  have h := two_channel_polarization (u 0,u 1) (v 0,v 1)
  rw [spin_coordinates,spin_coordinates]
  simp [PiLp.inner_apply,Fin.sum_univ_succ,Complex.normSq_eq_norm_sq]
  simp only [canonicalWedge,normSq] at h
  linear_combination h

/-! ## Conjugation, reversal and sampling of a spinor clock -/

theorem clock_unit (a : ℝ) : rot a * star (rot a) = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,rot_unit,Complex.ofReal_one]

theorem rot_live (a : ℝ) : rot a ≠ 0 := by
  intro h
  simpa [h] using clock_unit a

theorem rot_reverse (a : ℝ) : star (rot a) = rot (-a) := by
  apply mul_left_cancel₀ (rot_live a)
  rw [clock_unit,← rot_comp,add_neg_cancel]
  simp [rot]

theorem rot_power (a : ℝ) (j : ℕ) : rot a ^ j = rot (↑j*a) := by
  have hp := congrArg Prod.fst ((diagonal_powers a j).symm.trans (steps j a (1,1)))
  rw [diagonal] at hp
  simpa only [mul_one] using hp

theorem doubled (a : ℝ) : rot a ^ 2 = rot (2*a) := by
  simpa only [Nat.cast_ofNat] using rot_power a 2

theorem axis_star (a : ℝ) : star (fourierPhase a) = fourierPhase (-a) := by
  rw [fourierPhase_eq,fourierPhase_eq,rot_reverse]

theorem fourier_negative (a : ℝ) : fourierPhase (-a) = conj (fourierPhase a) :=
  (axis_star a).symm

def turnClock (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*(2*Real.pi*Complex.I))

theorem turn_rotation (x : ℝ) : turnClock x = rot (2*Real.pi*x) := by
  rw [turnClock,character]
  congr 1
  push_cast
  ring

theorem turn_expanded (x : ℝ) :
    turnClock x = (Real.cos (2*Real.pi*x):ℂ) + Real.sin (2*Real.pi*x)*Complex.I := by
  rw [turn_rotation,rot,mul_comm Complex.I]

theorem turn_powers (a : ℝ) (k : ℕ) : turnClock (k*a) = turnClock a ^ k := by
  rw [turn_rotation,turn_rotation,rot_power]
  congr 1
  ring

theorem turn_sum (a b : ℝ) : turnClock (a+b) = turnClock a * turnClock b := by
  rw [turn_rotation,turn_rotation,turn_rotation,mul_add,rot_comp]

theorem turn_live (a : ℝ) : turnClock a ≠ 0 := by
  rw [turn_rotation]
  exact rot_live _

theorem turn_opposite (a : ℝ) : turnClock (-a) = (turnClock a)⁻¹ := by
  apply mul_left_cancel₀ (turn_live a)
  rw [← turn_sum,add_neg_cancel,mul_inv_cancel₀ (turn_live a)]
  simp [turnClock]

theorem turn_unit (a : ℝ) : conj (turnClock a) = (turnClock a)⁻¹ := by
  rw [← turn_opposite,turn_rotation,turn_rotation,mul_neg,← rot_reverse]
  rfl

/-! ## Sum and difference measurements from the two invariant lines

Pairing the observed state with either eigenvector using the symplectic
wedge transfers the rotation to the opposite side by the inverse step.
The two measurements together determine the spinor.
-/

theorem move_rotation (a : ℝ) (u v : SeedPair) :
    canonicalWedge (Q a u) v = canonicalWedge u (Q (-a) v) := by
  have h := Q_preserves_wedge (-a) (Q a u) v
  rwa [Q_reversible,eq_comm] at h

theorem measure_plus (a : ℝ) (u : SeedPair) :
    (Q a u).1 + (Q a u).2 = rot a * (u.1+u.2) := by
  have h := move_rotation a u (1,-1)
  have he : Q (-a) (1,-1) = (rot a,-rot a) := by
    apply Prod.ext <;> simp only [Q,rot,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg] <;> ring
  rw [he] at h
  simp only [canonicalWedge] at h
  linear_combination -h

theorem measure_minus (a : ℝ) (u : SeedPair) :
    (Q a u).1 - (Q a u).2 = rot (-a) * (u.1-u.2) := by
  have h := move_rotation a u (1,1)
  rw [diagonal] at h
  simp only [canonicalWedge] at h
  linear_combination h

theorem from_measurements {u v : SeedPair}
    (hp : u.1 + u.2 = v.1 + v.2) (hm : u.1 - u.2 = v.1 - v.2) : u=v := by
  apply Prod.ext
  · linear_combination (hp+hm)/2
  · linear_combination (hp-hm)/2

theorem successor_area (a : ℝ) (u : SeedPair) : canonicalWedge u (Q a u) =
    Complex.I * (Real.sin a : ℂ) * (u.1^2-u.2^2) := by
  have h := linearStep_wedge 1 1 1 (-1) u (Q a u)
  have m (v : SeedPair) : linearStep 1 1 1 (-1) v = (v.1+v.2,v.1-v.2) := by
    simp [linearStep,sub_eq_add_neg]
  rw [m,m,measure_plus,measure_minus] at h
  simp only [canonicalWedge,rot,Real.sin_neg,Real.cos_neg,Complex.ofReal_neg] at h ⊢
  linear_combination h/2

theorem axis_plus (a : ℝ) (u : SeedPair) :
    (F a u).1 + (F a u).2 = fourierPhase a * Complex.I * star (u.1-u.2) := by
  rw [F,measure_plus,fourierPhase_eq,star_sub]
  simp only [J]
  ring

theorem axis_minus (a : ℝ) (u : SeedPair) :
    (F a u).1 - (F a u).2 = fourierPhase (-a) * Complex.I * star (u.1+u.2) := by
  rw [F,measure_minus,fourierPhase_eq,star_add]
  simp only [J]
  ring

theorem reflection_commutes (a : ℝ) (u : SeedPair) : J (Q a u) = Q a (J u) := by
  change J (Q a u) = F a u
  apply from_measurements
  · rw [axis_plus,fourierPhase_eq]
    have h := congrArg star (measure_minus a u)
    rw [star_sub,star_mul,rot_reverse,neg_neg] at h
    simp only [J]
    linear_combination Complex.I * h
  · rw [axis_minus,fourierPhase_eq]
    have h := congrArg star (measure_plus a u)
    rw [star_add,star_mul,rot_reverse] at h
    simp only [J]
    linear_combination Complex.I * h

theorem phase_commutes (a b : ℝ) (u : SeedPair) :
    (fourierPhase b*(Q a u).1,fourierPhase b*(Q a u).2) =
      Q a (fourierPhase b*u.1,fourierPhase b*u.2) := by
  apply from_measurements
  · rw [measure_plus]
    change fourierPhase b*(Q a u).1+fourierPhase b*(Q a u).2 =
      rot a * (fourierPhase b*u.1 + fourierPhase b*u.2)
    rw [← mul_add,measure_plus,← mul_add]
    ring
  · rw [measure_minus]
    change fourierPhase b*(Q a u).1-fourierPhase b*(Q a u).2 =
      rot (-a) * (fourierPhase b*u.1 - fourierPhase b*u.2)
    rw [← mul_sub,measure_minus,← mul_sub]
    ring

/-- The diagonal character and its inverse from the reversible Q step.
Take the real part before switching to polar coordinates. -/
theorem inverse_circle (θ : ℝ) :
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
  have he := Q_reversible θ (1,1)
  rw [diagonal,diagonal] at he
  have hh := congrArg (fun u : SeedPair => u.1.re) he
  simp only [mul_one,rot,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.neg_re,Complex.neg_im,Complex.one_re] at hh
  linear_combination hh

/-- The scale of a complex coordinate is the Euclidean length of its
two real projections. Mathlib supplies the polar decomposition. -/
theorem planar_length (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [← Complex.norm_mul_cos_arg z,← Complex.norm_mul_sin_arg z,mul_pow,mul_pow,
    ← mul_add,inverse_circle,mul_one]


/-- The diagonal mode of the two-register step advances by a scalar phase.
Reading both projections gives the recurrence used by the three sectors. -/
theorem projection_rule (θ δ : ℝ) :
    Real.cos (θ+δ) = Real.cos θ * Real.cos δ - Real.sin θ * Real.sin δ ∧
    Real.sin (θ+δ) = Real.cos θ * Real.sin δ + Real.sin θ * Real.cos δ := by
  have hr (a : ℝ) : (rot a).re = Real.cos a := by
    simp only [rot,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero]
  have hi (a : ℝ) : (rot a).im = Real.sin a := by
    simp only [rot,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,one_mul,mul_zero,zero_add]
  constructor
  · rw [←hr (θ+δ),rot_comp,Complex.mul_re,hr,hr,hi,hi]
  · rw [←hi (θ+δ),rot_comp,Complex.mul_im,hr,hr,hi,hi]

theorem third_step :
    Real.cos (2*Real.pi/3) = -(1/2) ∧ Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
  rw [show 2*Real.pi/3 = Real.pi/3 + Real.pi/3 by ring,
    (projection_rule _ _).1,(projection_rule _ _).2,Real.cos_pi_div_three,Real.sin_pi_div_three]
  constructor
  · linear_combination (-1/4:ℝ) * (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))
  · ring

theorem second_third_step :
    Real.cos (4*Real.pi/3) = -(1/2) ∧ Real.sin (4*Real.pi/3) = -(Real.sqrt 3/2) := by
  rw [show 4*Real.pi/3 = 2*Real.pi/3 + 2*Real.pi/3 by ring,
    (projection_rule _ _).1,(projection_rule _ _).2,third_step.1,third_step.2]
  constructor
  · linear_combination (-1/4:ℝ) * (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))
  · ring

theorem three_total (θ : ℝ) :
    Real.cos θ + Real.cos (θ+2*Real.pi/3) + Real.cos (θ+4*Real.pi/3) = 0 := by
  rw [(projection_rule θ _).1,(projection_rule θ _).1,third_step.1,third_step.2,
    second_third_step.1,second_third_step.2]
  ring

theorem three_power (θ : ℝ) :
    Real.cos θ ^ 2 + Real.cos (θ+2*Real.pi/3)^2 + Real.cos (θ+4*Real.pi/3)^2 = 3/2 := by
  rw [(projection_rule θ _).1,(projection_rule θ _).1,third_step.1,third_step.2,
    second_third_step.1,second_third_step.2]
  linear_combination (3/2:ℝ) * inverse_circle θ +
    (Real.sin θ ^ 2/2) * (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))

theorem three_moments (θ : ℝ) :
    Real.cos θ + Real.cos (θ+2*Real.pi/3) + Real.cos (θ+4*Real.pi/3) = 0 ∧
    Real.cos θ ^ 2 + Real.cos (θ+2*Real.pi/3)^2 + Real.cos (θ+4*Real.pi/3)^2 = 3/2 :=
  ⟨three_total θ,three_power θ⟩

theorem third_cos : Real.cos (2*Real.pi/3) = -1 / 2 := by rw [third_step.1,neg_div]
theorem third_sin : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := third_step.2
theorem fourth_cos : Real.cos (4*Real.pi/3) = -1 / 2 := by rw [second_third_step.1,neg_div]
theorem fourth_sin : Real.sin (4*Real.pi/3) = -(Real.sqrt 3/2) := second_third_step.2

theorem projection_full (a : ℝ) : Real.cos (a + 2*Real.pi) = Real.cos a := by
  rw [(projection_rule _ _).1,Real.cos_two_pi,Real.sin_two_pi,mul_one,mul_zero,sub_zero]

theorem projection_half (a : ℝ) : Real.cos (a + Real.pi) = -Real.cos a := by
  rw [(projection_rule _ _).1,Real.cos_pi,Real.sin_pi,mul_neg_one,mul_zero,sub_zero]

theorem twice_half (q c : ℝ) :
    Real.cos (2 * (q + Real.pi - c)) = Real.cos (2 * (q - c)) := by
  rw [show 2*(q+Real.pi-c) = 2*(q-c)+2*Real.pi by ring,projection_full]

theorem twice_full (q c : ℝ) :
    Real.cos (2 * (q + 2 * Real.pi - c)) = Real.cos (2 * (q - c)) := by
  rw [show 2*(q+2*Real.pi-c) = 2*(q-c)+2*Real.pi+2*Real.pi by ring,
    projection_full,projection_full]

theorem sign_full (q c : ℝ) :
    Real.sign (Real.cos (q + 2*Real.pi - c)) = Real.sign (Real.cos (q - c)) := by
  rw [add_sub_right_comm,projection_full]

theorem sign_half (q c : ℝ) :
    Real.sign (Real.cos (q + Real.pi - c)) = -Real.sign (Real.cos (q - c)) := by
  rw [add_sub_right_comm,projection_half,Real.sign_neg]

/-! ## Orthogonality on a sampled ring -/

theorem cosine_read (x : ℝ) : (rot x).re = Real.cos x := by
  simp only [rot,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero]

theorem small_step_nontrivial {x : ℝ} (hp : 0 < x/2) (hl : x/2 < Real.pi) :
    rot x ≠ 1 := by
  intro he
  have hc : Real.cos x = 1 := by rw [←cosine_read,he,Complex.one_re]
  have hs := Real.sin_pos_of_pos_of_lt_pi hp hl
  have ht := inverse_circle (x/2)
  have hh := (projection_rule (x/2) (x/2)).1
  rw [add_halves,hc] at hh
  nlinarith [sq_pos_of_pos hs]

theorem ring_signal_zero {N k : ℕ} (hk : 0 < k) (hkN : k < N) :
    ∑ i ∈ Finset.range N, Real.cos (2*Real.pi*k/N*i) = 0 := by
  let x : ℝ := 2*Real.pi*k/N
  have hn : (0 : ℝ) < N := by exact_mod_cast hk.trans hkN
  have hkn : (k : ℝ) < N := by exact_mod_cast hkN
  have hh : x/2 = Real.pi*k/N := by unfold x; ring
  have hr : rot x ≠ 1 := small_step_nontrivial (by rw [hh]; positivity)
    (by rw [hh]; exact (div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left hkn Real.pi_pos))
  have he : rot x ^ N = 1 := by
    rw [rot_power,show (N:ℝ)*x = (k:ℝ)*(2*Real.pi) by unfold x; field_simp,←rot_power]
    simp [rot]
  have hz : (∑ i ∈ Finset.range N,rot x ^ i) = 0 := by
    exact (mul_eq_zero.mp ((geom_sum_mul (rot x) N).trans (sub_eq_zero.mpr he))).resolve_right
      (sub_ne_zero.mpr hr)
  have hu := congrArg Complex.re hz
  rw [Complex.re_sum,Complex.zero_re] at hu
  rw [←hu]
  exact Finset.sum_congr rfl fun i _ => by rw [rot_power,cosine_read,mul_comm (i:ℝ)]

theorem cosine_pair (z : ℝ) (j k : ℕ) :
    2 * (Real.cos (j*z) * Real.cos (k*z)) =
      Real.cos ((↑(j+k:ℕ):ℝ)*z) + Real.cos (↑(Nat.dist j k)*z) := by
  rw [Nat.cast_add,add_mul,(projection_rule _ _).1]
  rcases le_total j k with h | h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,sub_mul,sub_eq_add_neg ((k:ℝ)*z) ((j:ℝ)*z),
      (projection_rule _ _).1,Real.cos_neg,Real.sin_neg]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,sub_mul,sub_eq_add_neg ((j:ℝ)*z) ((k:ℝ)*z),
      (projection_rule _ _).1,Real.cos_neg,Real.sin_neg]
    ring

theorem harmonic_product (N m j k i : ℕ) :
    let z := 2*Real.pi*m/N*i
    2 * (Real.cos (j*z) * Real.cos (k*z)) =
      Real.cos ((↑(j+k:ℕ):ℝ)*z) + Real.cos (↑(Nat.dist j k)*z) :=
  cosine_pair _ j k

theorem frustration_triangle (x y : ℝ) :
    2 * (3 + Real.cos x + Real.cos y + Real.cos (x+y)) - 3 =
      (Real.cos x + Real.cos y + 1)^2 + (Real.sin x - Real.sin y)^2 := by
  rw [(projection_rule x y).1]
  linear_combination -inverse_circle x - inverse_circle y

/-! ## Full and partial returns of the same sampled diagonal mode -/

theorem residue_coordinates {n : ℕ} [NeZero n] (k : ZMod n) :
    ZMod.stdAddChar k =
      (Real.cos (2*Real.pi*(k.val:ℝ)/n) : ℂ) +
        Real.sin (2*Real.pi*(k.val:ℝ)/n)*Complex.I := by
  have he := sampled_rotation n k.val
  rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at he
  rw [he,show (k.val:ℝ)*(2*Real.pi/n) = 2*Real.pi*k.val/n by ring,rot,mul_comm Complex.I]

theorem residue_subclock {d n : ℕ} [NeZero n] (hd : d*n = 5168) (x : ℤ) :
    ZMod.stdAddChar ((d:ZMod 5168)*(x:ZMod 5168)) = ZMod.stdAddChar (x:ZMod n) := by
  have he : (d:ℝ)*n = 5168 := by exact_mod_cast hd
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [←Int.cast_natCast,←Int.cast_mul,sampled_rotation,sampled_rotation]
  congr 1
  push_cast
  field_simp
  linear_combination (x:ℝ) * he

theorem arc_coordinates (x : ℝ) :
    (fourierPhase x).re = Real.cos x ∧ (fourierPhase x).im = Real.sin x := by
  rw [fourierPhase,←character]
  exact ⟨cosine_read x,by
    simp only [rot,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,one_mul,mul_zero,zero_add]⟩

theorem arc_product (x : ℕ → ℝ) (n : ℕ) :
    ∏ i ∈ Finset.range n, fourierPhase (x i) = fourierPhase (∑ i ∈ Finset.range n, x i) := by
  induction n with
  | zero => simp [fourierPhase]
  | succ n ih => rw [Finset.prod_range_succ,Finset.sum_range_succ,ih,phase_add]

theorem arc_zero : fourierPhase 0 = 1 := by
  have h := Q_zero (1,1)
  rw [diagonal] at h
  rw [fourierPhase_eq]
  simpa only [mul_one] using congrArg Prod.fst h

theorem arc_loops (j : ℤ) : fourierPhase (2*Real.pi*j) = 1 := by
  have hh := sampled_rotation 1 j
  rw [Subsingleton.elim (j:ZMod 1) 0,AddChar.map_zero_eq_one,Nat.cast_one,div_one,mul_comm (j:ℝ)] at hh
  rw [fourierPhase_eq,←hh]

theorem chord_shift (x : ℝ) (j : ℤ) :
    Real.sin (Real.pi*(x+j))^2 = Real.sin (Real.pi*x)^2 := by
  have hp := arc_loops j
  rw [fourierPhase_eq] at hp
  have he (u : ℝ) : Real.sin u ^ 2 = (1 - (rot (2*u)).re)/2 := by
    rw [cosine_read,two_mul,(projection_rule _ _).1]
    linear_combination (1/2:ℝ) * inverse_circle u
  rw [he,he,show 2*(Real.pi*(x+j)) = 2*(Real.pi*x) + 2*Real.pi*j by ring,
    rot_comp,hp,mul_one]

theorem chord_difference (a b : ℝ) :
    Real.sin (Real.pi*b)^2 - Real.sin (Real.pi*a)^2 =
      Real.sin (Real.pi*(b+a)) * Real.sin (Real.pi*(b-a)) := by
  rw [mul_add,mul_sub,sub_eq_add_neg (Real.pi*b) (Real.pi*a),
      (projection_rule _ _).2,(projection_rule _ _).2,Real.cos_neg,Real.sin_neg]
  linear_combination -Real.sin (Real.pi*b)^2 * inverse_circle (Real.pi*a) +
    Real.sin (Real.pi*a)^2 * inverse_circle (Real.pi*b)

end SeedAlternatives
