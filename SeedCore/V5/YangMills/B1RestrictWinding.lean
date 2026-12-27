import SeedCore.V5.YangMills.B1RestrictTransport
import SeedCore.V5.YangMills.B1RestrictPrincipal

/-!
# Stały niezerowy kąt plakietek i okresowe łącza

W kierunku 1 faza rośnie o 2π / n₀ wraz ze współrzędną 0. Na szwie
zmiana rzeczywistej fazy różni się o pełny obrót. Średnia kąta głównego
może być niezerowa przy dowolnie małych kątach każdej plakietki.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}

def stepAngle (n : Fin 3 → ℕ) : ℝ := 2 * pi / n 0

def uniformAngle (n : Fin 3 → ℕ) (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 then stepAngle n else if i = 1 ∧ j = 0 then -stepAngle n else 0

def winding (n : Fin 3 → ℕ) (q : ℝ) : LinkArray n :=
  fun i x => if i = 1 then stepAngle n * (x 0).val / q else 0

theorem stepAngle_pos (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : 0 < stepAngle n := by
  have hn : (0 : ℝ) < n 0 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (n 0))
  unfold stepAngle
  positivity

omit [∀ a, NeZero (n a)] in
theorem stepAngle_lt (h : 2 < n 0) : stepAngle n < pi := by
  have hn : (2 : ℝ) < n 0 := by exact_mod_cast h
  rw [stepAngle, div_lt_iff₀ (by positivity), mul_comm]
  exact mul_lt_mul_of_pos_left hn Real.pi_pos

omit [∀ a, NeZero (n a)] in
theorem uniformAngle_bound (h : 2 < n 0) (i j : Fin 3) :
    |uniformAngle n i j| ≤ stepAngle n := by
  have hn : (0 : ℝ) < n 0 := by exact_mod_cast (show 0 < n 0 by omega)
  have he : 0 < stepAngle n := by unfold stepAngle; positivity
  unfold uniformAngle
  split_ifs <;> simp [abs_of_pos he, he.le]

theorem winding_step (hq : q ≠ 0) (x : Sites n) :
    ((q * flux (winding n q) 0 1 x : ℝ) : Real.Angle) = (stepAngle n : Real.Angle) := by
  have hn : (n 0 : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (n 0)
  have hh := congrFun (Transport.counts_after 0 x) 0
  simp only [Transport.counts, Pi.add_apply, Transport.stride, ite_true] at hh
  have hc : (1 : ℝ) + (x 0).val =
      ((after 0 x) 0).val + (Transport.periodStep 0 x : ℝ) := by exact_mod_cast hh
  have he : q * flux (winding n q) 0 1 x =
      stepAngle n - stepAngle n * (Transport.periodStep 0 x : ℝ) := by
    simp only [flux, winding, Fin.zero_ne_one, ite_false, ite_true, zero_add, sub_zero, mul_sub,
      mul_div_cancel₀ _ hq]
    linear_combination -(stepAngle n) * hc
  rw [he, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  by_cases hx : Transport.crosses 0 x
  · refine ⟨-1, ?_⟩
    rw [Transport.periodStep, ite_eq_left hx, stepAngle, div_mul_cancel₀ _ hn]
    push_cast
    ring
  · exact ⟨0, by simp [Transport.periodStep, hx]⟩

theorem winding_angle (hq : q ≠ 0) (i j : Fin 3) (x : Sites n) :
    ((q * flux (winding n q) i j x : ℝ) : Real.Angle) = (uniformAngle n i j : Real.Angle) := by
  have he := winding_step hq x
  have he' : ((q * flux (winding n q) 1 0 x : ℝ) : Real.Angle) = (-stepAngle n : ℝ) := by
    rw [flux_skew _ 1 0, mul_neg, Real.Angle.coe_neg, he, Real.Angle.coe_neg]
  fin_cases i <;> fin_cases j
  · simp [flux, uniformAngle]
  · exact he
  · simp [flux, winding, uniformAngle]
  · exact he'
  · simp [flux, uniformAngle]
  · simp [flux, winding, uniformAngle, after]
  · simp [flux, winding, uniformAngle]
  · simp [flux, winding, uniformAngle, after]
  · simp [flux, uniformAngle]

theorem winding_plaquette (hu : normSq u = 1) (hq : q ≠ 0) (i j : Fin 3) (x : Sites n) :
    plaquette (embed u q (winding n q)) i j x = hopfRot (uniformAngle n i j) u := by
  rw [plaquette_embed hu, hopf_eq_iff_mod hu, ← Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact winding_angle hq i j x

theorem winding_wilson_stationary (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (hq : q ≠ 0) :
    wilsonMagnetic q (winding n q) = 0 := by
  have hs (i j : Fin 3) (x : Sites n) :
      Real.sin (q * flux (winding n q) i j x) = Real.sin (uniformAngle n i j) :=
    congrArg Real.Angle.sin (winding_angle hq i j x)
  funext a x
  simp only [wilsonMagnetic, coDiv, diff, sineFlux, wilsonSlope, hs, sub_self, Finset.sum_const_zero,
    Pi.zero_apply]

theorem winding_energy (hu : normSq u = 1) (hq : q ≠ 0) (h : 2 < n 0) :
    principalEnergy q (embed u q (winding n q)) =
      (Fintype.card (Sites n) : ℝ) * stepAngle n ^ 2 / (2 * q ^ 2) := by
  have he (i j : Fin 3) (x : Sites n) :
      squareAngle (2 * (1 - Real.cos (q * flux (winding n q) i j x))) =
      uniformAngle n i j ^ 2 := by
    have hc : Real.cos (q * flux (winding n q) i j x) = Real.cos (uniformAngle n i j) :=
      congrArg Real.Angle.cos (winding_angle hq i j x)
    rw [hc,squareAngle_eval ((uniformAngle_bound h i j).trans (stepAngle_lt h).le)]
  simp [principal_embed hu, faceSum, he, Fin.sum_univ_three, uniformAngle]
  ring

end SeedCore.V5.B1Restrict
