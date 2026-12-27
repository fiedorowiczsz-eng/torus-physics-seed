import SeedCore.V5.YangMills.B1RestrictPrincipal
import SeedCore.V5.YangMills.B1RestrictCut
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Każdy punkt cięcia blokuje redukcję

Energię głównego kąta podpieramy z góry kwadratami w dowolnych
reprezentantach z przedziału domkniętego. Przy różniczkowalności
wszystkie takie ograniczenia muszą mieć tę samą pochodną. Pozwala
to zbadać całą kratę bez zakładania braku kasowania się wyrazów.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


open Real (pi)

def angleRep (θ z : ℝ) : Prop := |z| ≤ pi ∧ (z : Real.Angle) = (θ : Real.Angle)

/-- W dodatnim końcu wybieramy drugi reprezentant tego samego kąta.
W ujemnym końcu drugi reprezentant jest zwracany przez toReal. -/
def farRep (θ : ℝ) : ℝ := if θ = pi then -pi else (θ : Real.Angle).toReal

theorem farRep_valid (θ : ℝ) : angleRep θ (farRep θ) := by
  by_cases h : θ = pi
  · subst θ
    simp [angleRep, farRep, Real.Angle.coe_neg, Real.Angle.neg_coe_pi, abs_of_pos Real.pi_pos]
  · rw [farRep, ite_eq_right h]
    exact ⟨Real.Angle.abs_toReal_le_pi _,Real.Angle.coe_toReal _⟩

theorem farRep_eq_iff (θ : ℝ) : farRep θ = θ ↔ |θ| < pi := by
  by_cases h : θ = pi
  · subst θ
    rw [farRep, ite_eq_left rfl, abs_of_pos Real.pi_pos]
    constructor <;> intro hh <;> linarith [Real.pi_pos]
  · rw [farRep, ite_eq_right h, Real.Angle.toReal_coe_eq_self_iff, abs_lt]
    exact and_congr Iff.rfl ⟨fun hh => hh.lt_of_ne h, le_of_lt⟩

theorem farRep_bound (θ : ℝ) : |farRep θ| ≤ |θ| := by
  rcases lt_or_ge |θ| pi with h | h
  · exact le_of_eq (congrArg abs ((farRep_eq_iff θ).mpr h))
  · exact (farRep_valid θ).1.trans h

theorem farRep_gap (θ : ℝ) : 0 ≤ 2 * θ * θ - 2 * farRep θ * θ := by
  nlinarith [sq_le_sq.mpr (farRep_bound θ), sq_nonneg (θ - farRep θ)]

theorem farRep_gap_zero {θ : ℝ} (h : 2 * θ * θ - 2 * farRep θ * θ = 0) : |θ| < pi := by
  apply (farRep_eq_iff θ).mp
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  nlinarith [sq_le_sq.mpr (farRep_bound θ), sq_nonneg (farRep θ - θ)]

theorem rep_cos {θ z : ℝ} (h : angleRep θ z) (t : ℝ) :
    Real.cos ((t + 1) * θ) = Real.cos (t * θ + z) := by
  have he : (((t + 1) * θ : ℝ) : Real.Angle) = ((t * θ + z : ℝ) : Real.Angle) := by
    rw [add_mul, one_mul, Real.Angle.coe_add, Real.Angle.coe_add, h.2]
  exact congrArg Real.Angle.cos he

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

def angularSum (F : Faces n) (t : ℝ) : ℝ :=
  faceSum (fun a b x => squareAngle (2 * (1 - Real.cos ((t + 1) * F a b x))))

def majorant (F R : Faces n) (t : ℝ) : ℝ :=
  faceSum (fun a b x => (t * F a b x + R a b x) ^ 2)

def majorantSlope (F R : Faces n) : ℝ :=
  faceSum (fun a b x => 2 * R a b x * F a b x)

theorem majorant_rate (F R : Faces n) :
    HasDerivAt (majorant F R) (majorantSlope F R) 0 := by
  apply faceSum_derivative (F := fun t a b x => (t * F a b x + R a b x) ^ 2)
  intro a b x
  simpa only [zero_mul, zero_add, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    ((((hasDerivAt_id' (0 : ℝ)).mul_const (F a b x)).add_const (R a b x)).fun_pow 2)

theorem majorant_touch {F R : Faces n} (hr : ∀ a b x, angleRep (F a b x) (R a b x)) :
    IsLocalMin (fun t => majorant F R t - angularSum F t) 0 := by
  have he : majorant F R 0 = angularSum F 0 := by
    unfold majorant angularSum
    congr 1
    funext a b x
    rw [rep_cos (hr a b x), zero_mul, zero_add, squareAngle_eval (hr a b x).1]
  apply Filter.Eventually.of_forall
  intro t
  change majorant F R 0 - angularSum F 0 ≤ majorant F R t - angularSum F t
  rw [he, sub_self, majorant, angularSum, ← faceSum_sub]
  apply faceSum_nonneg
  intro a b x
  rw [rep_cos (hr a b x)]
  exact squareAngle_gap _

theorem angular_rate_unique {F R : Faces n} (hr : ∀ a b x, angleRep (F a b x) (R a b x))
    {d : ℝ} (hd : HasDerivAt (angularSum F) d 0) : majorantSlope F R = d :=
  sub_eq_zero.mp ((majorant_touch hr).hasDerivAt_eq_zero ((majorant_rate F R).fun_sub hd))

theorem angular_exact_forces_open {F : Faces n}
    (hd : HasDerivAt (angularSum F) (majorantSlope F F) 0) :
    ∀ a b x, |F a b x| < pi := by
  let R : Faces n := fun a b x => farRep (F a b x)
  have he : majorantSlope F R = majorantSlope F F :=
    angular_rate_unique (R := R) (fun _ _ _ => farRep_valid _) hd
  have hz : faceSum (fun a b x => 2 * F a b x * F a b x - 2 * R a b x * F a b x) = 0 := by
    rw [faceSum_sub (fun a b x => 2 * F a b x * F a b x)
      (fun a b x => 2 * R a b x * F a b x)]
    exact sub_eq_zero.mpr he.symm
  exact fun a b x => farRep_gap_zero ((faceSum_zero_iff (fun i j y =>
    farRep_gap (F i j y))).mp hz a b x)

theorem angular_boundary {F : Faces n} (hc : ∀ a b x, |F a b x| ≤ pi)
    (hd : DifferentiableAt ℝ (angularSum F) 0) : ∀ a b x, |F a b x| < pi := by
  have he := angular_rate_unique (R := F) (fun a b x => ⟨hc a b x,rfl⟩) hd.hasDerivAt
  exact angular_exact_forces_open (hd.hasDerivAt.congr_deriv he.symm)

variable [∀ a, NeZero (n a)]

def radialEnergy (W : NonAbelianLinks n 2 → ℝ) (u : SeedPair) (q : ℝ) (A : LinkArray n)
    (t : ℝ) : ℝ := W (embed u q ((t + 1) • A))

set_option maxHeartbeats 600000 in
theorem radial_principal (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n) :
    (fun t => radialEnergy (principalEnergy q) u q A t * (4 * q ^ 2)) =
    angularSum (q • flux A) := by
  funext t
  have hn : 4 * q ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hq)
  rw [radialEnergy, principal_embed hu, div_mul_cancel₀ _ hn, angularSum]
  refine congrArg faceSum ?_
  funext a b x
  simp only [flux_scale, Pi.smul_apply, smul_eq_mul, mul_left_comm q (t + 1)]

theorem radial_quadratic (q : ℝ) (A : LinkArray n) :
    linkPair A (magnetic A) * (4 * q ^ 2) = majorantSlope (q • flux A) (q • flux A) := by
  have he := coDiv_pair A (flux A) (flux_skew A)
  rw [← magnetic] at he
  rw [show (4 * q ^ 2) = 2 * (2 * q ^ 2) by ring, ← mul_assoc, mul_comm _ (2 : ℝ), he]
  simp only [majorantSlope, faceSum, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x _ => ?_
  ring

theorem radial_exact_forces_open (hu : normSq u = 1) (hq : q ≠ 0) {A : LinkArray n}
    (hd : HasDerivAt (radialEnergy (principalEnergy q) u q A) (linkPair A (magnetic A)) 0) :
    openBranch q A := by
  have hh := hd.mul_const (4 * q ^ 2)
  rw [radial_principal hu hq, radial_quadratic] at hh
  exact angular_exact_forces_open hh

theorem radial_boundary (hu : normSq u = 1) (hq : q ≠ 0) {A : LinkArray n}
    (h : closedBranch q A) (hd : DifferentiableAt ℝ (radialEnergy (principalEnergy q) u q A) 0) :
    openBranch q A := by
  have hh := hd.hasDerivAt.mul_const (4 * q ^ 2)
  rw [radial_principal hu hq] at hh
  exact angular_boundary h hh.differentiableAt

end SeedCore.V5.B1Restrict
