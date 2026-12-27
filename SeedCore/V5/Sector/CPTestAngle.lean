import SeedCore.V5.Sector.CPTestCounter
import SeedCore.V5.Sector.CPTestQuarter

/-!
# Dowolny kąt obrotu i wspólna faza

Dla ustalonej inwolucji przestrzennej F działającej liniowo na spinory
dopuszczamy dowolny kąt θ obrotu Hopfa i wspólny mnożnik z. Istnienie
punktu stałego z obiema gałęziami wymusza niezależnie dwa znaki ±1.
Dla samego obrotu SU(2) pozostają tylko elementy centrum.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing


namespace Angle

variable {n : Fin 3 → ℕ} {u : SeedPair}

def Sign (z : ℂ) : Prop := z = 1 ∨ z = -1

def Signs (z : ℂ) (θ : ℝ) : Prop :=
  Sign (z * fourierPhase θ) ∧ Sign (z * star (fourierPhase θ))

def rotate (u : SeedPair) (z : ℂ) (θ : ℝ) (Ψ : DoubletField n) : DoubletField n :=
  fun x => z • isoActSpinor (hopfRot θ u) (Ψ x)

def Fixed (u : SeedPair) (z : ℂ) (θ : ℝ) (F : DiracField n → DiracField n)
    (P D : DiracField n) : Prop :=
  rotate u z θ (join u (F P) (F D)) = join u P D

def Occupied (u : SeedPair) (z : ℂ) (θ : ℝ) (F : DiracField n → DiracField n) : Prop :=
  ∃ P D, Fixed u z θ F P D ∧ P ≠ 0 ∧ D ≠ 0

theorem fixed_iff (hu : normSq u = 1) (z : ℂ) (θ : ℝ) (F : DiracField n → DiracField n)
    (P D : DiracField n) :
    Fixed u z θ F P D ↔ (z * fourierPhase θ) • F P = P ∧
      (z * star (fourierPhase θ)) • F D = D := by
  have he : rotate u z θ (join u (F P) (F D)) =
      join u ((z * fourierPhase θ) • F P) ((z * star (fourierPhase θ)) • F D) := by
    funext x
    rw [rotate,join,actSpinor_mix (hopf_in_frame hu θ),mix_smul,smul_smul,smul_smul]
    rfl
  rw [Fixed,he,join_inj hu]

theorem sign_of_fixed {F : DiracField n → DiracField n}
    (hi : Function.Involutive F) (hl : ∀ a : ℂ, ∀ X, F (a • X) = a • F X)
    {a : ℂ} {X : DiracField n} (hx : X ≠ 0) (he : a • F X = X) : Sign a := by
  have hs : (a * a) • X = X := by
    rw [mul_smul]
    have hh := congrArg F he
    rw [hl,hi X] at hh
    rw [hh,he]
  have h : (a * a - 1) • X = 0 := by rw [sub_smul,hs,one_smul,sub_self]
  have he' : (a - 1) * (a + 1) = 0 := by
    rw [show (a - 1) * (a + 1) = a * a - 1 by ring]
    exact (smul_eq_zero.mp h).resolve_right hx
  exact (mul_eq_zero.mp he').imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

theorem necessary (hu : normSq u = 1) {F : DiracField n → DiracField n}
    (hi : Function.Involutive F) (hl : ∀ a : ℂ, ∀ X, F (a • X) = a • F X)
    {z : ℂ} {θ : ℝ} (h : Occupied u z θ F) : Signs z θ := by
  obtain ⟨P,D,hf,hp,hd⟩ := h
  obtain ⟨h₁,h₂⟩ := (fixed_iff hu z θ F P D).mp hf
  exact ⟨sign_of_fixed hi hl hp h₁,sign_of_fixed hi hl hd h₂⟩

theorem central (hu : normSq u = 1) {θ : ℝ} (h : Signs 1 θ) :
    hopfRot θ u = 1 ∨ hopfRot θ u = -1 := by
  have hp := h.1
  rw [one_mul] at hp
  rw [hopf_conjugate hu]
  rcases hp with he|he
  · left
    have hh : diag₂ 1 1 = 1 := by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [diag₂]
    rw [he,star_one,hh,Matrix.mul_one,(frame_su2 hu).2.1]
  · right
    have hh : diag₂ (-1) (-1) = -1 := by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [diag₂]
    rw [he,star_neg,star_one,hh,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,
      (frame_su2 hu).2.1]

theorem parity_signs (hu : normSq u = 1) {z : ℂ} {θ : ℝ}
    (h : Occupied (n := n) u z θ paritySpinor) : Signs z θ := by
  refine necessary hu ?_ (fun _ _ => rfl) h
  intro X
  funext x
  simp [paritySpinor,paritySite_involutive]

theorem parity_actual (u : SeedPair) (z : ℂ) (θ : ℝ) (P D : DiracField n) (x : Sites n) :
    rotate u z θ (join u (paritySpinor P) (paritySpinor D)) x =
      z • isoActSpinor (hopfRot θ u) (onSpin betaSpin (join u P D (paritySite x))) := by
  rw [rotate,join,join,onSpin_mix betaSpin_linear]
  rfl

variable [∀ a, NeZero (n a)]

theorem shift_signs (hu : normSq u = 1) {z : ℂ} {θ : ℝ} {d : Sites n}
    (hd : d + d = 0) (h : Occupied u z θ (shiftSpin d)) : Signs z θ := by
  refine necessary hu ?_ (fun _ _ => rfl) h
  intro X
  funext x
  simp only [shiftSpin,add_assoc,hd,add_zero]

end Angle
end SeedCore.V5.CPTest
