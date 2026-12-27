import SeedCore.V5.YangMills.B1RestrictWinding
import SeedCore.V5.YangMills.B1RestrictPrincipalChart

/-!
# Niezależność lokalnego warunku Bianchiego na kracie 2 × 2 × 2

Cztery wartości kąta łącza w kierunku 1 opisują pełny obieg koła
wokół kwadratu w płaszczyźnie 02. Główne kąty plakietek mają średnią
zero, ale suma zorientowana na kostce jest niezerowa.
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

namespace Cube

abbrev side : Fin 3 → ℕ := fun _ => 2

def height (i j : Fin 2) : ℤ :=
  if i = 0 then if j = 0 then 0 else -1 else if j = 0 then 1 else 2

def sign (i j : Fin 2) : ℤ := if i = j then 1 else -1

def wrap (i j : Fin 2) : ℤ := if j = 0 then 0 else if i = 0 then 1 else -1

theorem height_x : ∀ i j : Fin 2, height (i + 1) j - height i j =
    sign i j + 4 * wrap i j := by decide

theorem height_z : ∀ i j : Fin 2, height i j - height i (j + 1) = sign i j := by decide

theorem sign_x : ∀ i j : Fin 2, sign (i + 1) j = -sign i j := by decide
theorem sign_z : ∀ i j : Fin 2, sign i (j + 1) = -sign i j := by decide
theorem sign_before_x : ∀ i j : Fin 2, sign (i - 1) j = -sign i j := by decide
theorem sign_before_z : ∀ i j : Fin 2, sign i (j - 1) = -sign i j := by decide

def coeff (a b : Fin 3) : ℝ :=
  if a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 then 1 else
  if b = 0 ∧ a = 1 ∨ b = 1 ∧ a = 2 then -1 else 0

def field (c : ℝ) : Faces side :=
  fun a b x => coeff a b * (sign (x 0) (x 2) : ℝ) * c

def potential (q : ℝ) : LinkArray side :=
  fun a x => if a = 1 then (height (x 0) (x 2) : ℝ) * (pi / 2) / q else 0

variable {u : SeedPair} {q : ℝ}

theorem flux_x (hq : q ≠ 0) (x : Sites side) :
    q * flux (potential q) 0 1 x =
      field (pi / 2) 0 1 x + 2 * pi * (wrap (x 0) (x 2) : ℝ) := by
  have hh : (height (x 0 + 1) (x 2) : ℝ) - height (x 0) (x 2) =
      (sign (x 0) (x 2) : ℝ) + 4 * wrap (x 0) (x 2) := by
    exact_mod_cast height_x (x 0) (x 2)
  simp [flux,potential,field,coeff,after,mul_sub,mul_div_cancel₀ _ hq]
  linear_combination pi / 2 * hh

theorem flux_z (hq : q ≠ 0) (x : Sites side) :
    q * flux (potential q) 1 2 x = field (pi / 2) 1 2 x := by
  have hh : (height (x 0) (x 2) : ℝ) - height (x 0) (x 2 + 1) =
      (sign (x 0) (x 2) : ℝ) := by exact_mod_cast height_z (x 0) (x 2)
  simp [flux,potential,field,coeff,after,mul_sub,mul_div_cancel₀ _ hq]
  linear_combination pi / 2 * hh

theorem wrapped (hq : q ≠ 0) (a b : Fin 3) (x : Sites side) :
    ((q * flux (potential q) a b x : ℝ) : Real.Angle) = (field (pi / 2) a b x : Real.Angle) := by
  have hx : ((q * flux (potential q) 0 1 x : ℝ) : Real.Angle) =
      (field (pi / 2) 0 1 x : Real.Angle) := by
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub,flux_x hq]
    exact ⟨wrap (x 0) (x 2),by ring⟩
  have hz := flux_z hq x
  have hx' : ((q * flux (potential q) 1 0 x : ℝ) : Real.Angle) =
      (field (pi / 2) 1 0 x : Real.Angle) := by
    rw [flux_skew _ 1 0, mul_neg, Real.Angle.coe_neg, hx]
    simp [field,coeff]
  have hz' : q * flux (potential q) 2 1 x = field (pi / 2) 2 1 x := by
    rw [flux_skew _ 2 1,mul_neg,hz]
    simp [field,coeff]
  fin_cases a <;> fin_cases b
  · simp [flux,field,coeff]
  · exact hx
  · simp [flux,potential,field,coeff]
  · exact hx'
  · simp [flux,field,coeff]
  · exact congrArg (fun r : ℝ => (r : Real.Angle)) hz
  · simp [flux,potential,field,coeff]
  · exact congrArg (fun r : ℝ => (r : Real.Angle)) hz'
  · simp [flux,field,coeff]

theorem field_values (a b : Fin 3) (x : Sites side) :
    coeff a b * (sign (x 0) (x 2) : ℝ) = 0 ∨
    coeff a b * (sign (x 0) (x 2) : ℝ) = 1 ∨
    coeff a b * (sign (x 0) (x 2) : ℝ) = -1 := by
  unfold coeff sign
  split_ifs <;> norm_num

theorem bound (a b : Fin 3) (x : Sites side) : |field (pi / 2) a b x| ≤ pi / 2 := by
  have hp : 0 < pi / 2 := by positivity
  rcases field_values a b x with he | he | he <;>
    rw [field,he] <;> simp [abs_of_pos hp,hp.le]

theorem chart (hu : normSq u = 1) (hq : q ≠ 0) (a b : Fin 3) (x : Sites side) :
    axisAngle u (plaquette (embed u q (potential q)) a b x) = field (pi / 2) a b x := by
  rw [plaquette_embed hu,axisAngle_all hu,wrapped hq]
  apply Real.Angle.toReal_coe_eq_self_iff.mpr
  have h := abs_le.mp (bound a b x)
  exact ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2,Real.pi_pos]⟩

theorem chart_field (hu : normSq u = 1) (hq : q ≠ 0) :
    chartFlux u q (embed u q (potential q)) = field (pi / 2 / q) := by
  funext a b x
  rw [chartFlux,chart hu hq,field,field,mul_div_assoc]

theorem zero_means (c : ℝ) : zeroMeans (field c) := by
  intro i j
  have hx (x : Sites side) : field c i j (after 0 x) = -field c i j x := by
    simp [field,after,sign_x]
  have hs : (∑ x, field c i j (after 0 x)) = ∑ x, field c i j x :=
    Equiv.sum_comp (translation 0) _
  simp only [hx,Finset.sum_neg_distrib] at hs
  linarith

theorem div_zero (c : ℝ) : coDiv (field c) = 0 := by
  funext a x
  fin_cases a <;>
    simp [coDiv, Fin.sum_univ_three, diff, field, coeff, before, sign_before_x, sign_before_z]

theorem not_closed (hq : q ≠ 0) : ¬closedFaces (field (pi / 2 / q)) := by
  intro h
  have hh := h 0 1 2 0
  simp [field,coeff,after,sign] at hh
  exact (div_ne_zero (show pi / 2 ≠ 0 by positivity) hq) (by linarith)

theorem topology (hu : normSq u = 1) (hq : q ≠ 0) :
    let U := embed u q (potential q)
    awayFromCut u U ∧ zeroMeans (chartFlux u q U) ∧ ¬closedFaces (chartFlux u q U) ∧
      coDiv (chartFlux u q U) = 0 := by
  dsimp only
  rw [chart_field hu hq]
  refine ⟨fun i j x => ?_,zero_means _,not_closed hq,div_zero _⟩
  rw [chart hu hq]
  linarith [bound i j x, Real.pi_pos]

end Cube

end SeedCore.V5.B1Restrict
