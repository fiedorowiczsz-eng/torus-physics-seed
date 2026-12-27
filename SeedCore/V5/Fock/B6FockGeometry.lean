import SeedCore.L5_FockSphereAndMadelungBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# B6.3. Współrzędne euklidesowe i oba końce cięciwy

Konwencja L5, biegun południowy, skala a = p₀ > 0. Używamy normy ℓ²
w obu przestrzeniach. Wartość odwrotności na przekątnej to zero.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set Metric WithLp
open SeedCore.L5_FockSphereAndMadelungBounds

abbrev P := EuclideanSpace ℝ (Fin 3)
abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev S := ↥(sphere (0 : V) 1)

/-- Kolejność składowych z L5. -/
def triple (p : P) : ℝ × ℝ × ℝ := (p 0, p 1, p 2)

def vector (p : ℝ × ℝ × ℝ) : P := toLp 2 ![p.1, p.2.1, p.2.2]

@[simp] theorem triple_vector (p : ℝ × ℝ × ℝ) : triple (vector p) = p := rfl

@[simp] theorem vector_triple (p : P) : vector (triple p) = p := by
  ext i
  fin_cases i <;> rfl

theorem momentum_sq (p : P) : momentumSq (triple p) = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem sphere3_iff (u : V) : Sphere3 u.ofLp ↔ ‖u‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp only [Sphere3, Real.norm_eq_abs, sq_abs, one_pow]

theorem norm_one (u : S) : ‖(u : V)‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using u.property

theorem seedSphere (u : S) : Sphere3 u.val.ofLp := (sphere3_iff _).mpr (norm_one u)

theorem chord_sq (u v : V) : chordSq4 u.ofLp v.ofLp = ‖u - v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [chordSq4, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

def pole : S :=
  ⟨toLp 2 southPole, by
    rw [mem_sphere, dist_zero_right, ← sphere3_iff]
    exact southPole_onS3⟩

/-- D(p) = p₀² + |p|². -/
def D (a : ℝ) (p : P) : ℝ := fockDenom (triple p) a

theorem D_eq (a : ℝ) (p : P) : D a p = a ^ 2 + ‖p‖ ^ 2 := by
  rw [D, fockDenom, momentum_sq]

def scale (a : ℝ) (p : P) : ℝ := 2 * a / D a p

def J (a : ℝ) (p : P) : ℝ := scale a p ^ 3

def forward (a : ℝ) (p : P) : V := toLp 2 (fockForward (triple p) a)

def back (a : ℝ) (u : S) : P := vector (fockInverse u.val.ofLp a)

def coulomb (p q : P) : ℝ := (‖p - q‖ ^ 2)⁻¹

def chord (u v : S) : ℝ := (‖u.val - v.val‖ ^ 2)⁻¹

variable {a : ℝ} (ha : 0 < a)

include ha

theorem D_pos (p : P) : 0 < D a p := fockDenom_pos _ ha

theorem scale_pos (p : P) : 0 < scale a p := div_pos (by positivity) (D_pos ha _)

theorem J_pos (p : P) : 0 < J a p := pow_pos (scale_pos ha p) _

theorem norm_forward (p : P) : ‖forward a p‖ = 1 :=
  (sphere3_iff _).mp (fockForward_onS3 _ ha)

/-- Jawna mapa do pełnej sfery, jej obraz nie zawiera bieguna. -/
def chart (p : P) : S := ⟨forward a p, by
  rw [mem_sphere, dist_zero_right]
  exact norm_forward ha p⟩

@[simp] theorem chart_val (p : P) : (chart ha p).val = forward a p := rfl

theorem chart_ne_pole (p : P) : chart ha p ≠ pole := by
  intro h
  exact fock_omits_southPole ha ⟨triple p, congrArg (fun u : S => u.val.ofLp) h⟩

@[simp] theorem back_chart (p : P) : back a (chart ha p) = p := by
  change vector (fockInverse (fockForward (triple p) a) a) = p
  rw [fockInverse_fockForward _ ha, vector_triple]

theorem chart_back {u : S} (hu : u ≠ pole) : chart ha (back a u) = u := by
  have hoff : u.val.ofLp 3 ≠ -1 := by
    intro h
    apply hu
    exact Subtype.ext (congrArg (toLp 2) ((southPole_iff (seedSphere u)).mpr h))
  apply Subtype.ext
  change toLp 2 (fockForward (triple (vector (fockInverse u.val.ofLp a))) a) = u.val
  rw [triple_vector, fockForward_fockInverse (seedSphere u) hoff ha]

theorem chart_injective : Function.Injective (chart ha) :=
  Function.LeftInverse.injective (back_chart ha)

theorem range_chart : range (chart ha) = {pole}ᶜ := by
  ext u
  exact ⟨by rintro ⟨p, rfl⟩; exact chart_ne_pole ha p,
    fun h => ⟨back a u, chart_back ha h⟩⟩

theorem scale_from_fourth (p : P) : scale a p = (1 + forward a p 3) / a := by
  change 2 * a / D a p = (1 + fockForward (triple p) a 3) / a
  rw [fock_conformal_factor _ ha]
  change 2 * a / D a p = (2 * a ^ 2 / D a p) / a
  rw [div_right_comm]
  congr 1
  field_simp

theorem chord_factor (p q : P) :
    ‖forward a p - forward a q‖ ^ 2 = scale a p * scale a q * ‖p - q‖ ^ 2 := by
  rw [← chord_sq, scale_from_fourth ha, scale_from_fourth ha, ← momentum_sq (p - q)]
  exact fock_chord_factors (triple p) (triple q) ha

theorem kernel_factor (p q : P) :
    coulomb p q = scale a p * scale a q * chord (chart ha p) (chart ha q) := by
  rw [coulomb, chord, chart_val, chart_val, chord_factor ha, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (mul_pos (scale_pos ha p) (scale_pos ha q)).ne', one_mul]

/-- Tutaj każdy z dwóch mianowników występuje w pierwszej potędze. -/
theorem kernel_exact (p q : P) :
    (‖p - q‖ ^ 2)⁻¹ = 4 * a ^ 2 * (‖forward a p - forward a q‖ ^ 2)⁻¹ /
      ((a ^ 2 + ‖p‖ ^ 2) * (a ^ 2 + ‖q‖ ^ 2)) := by
  rw [← D_eq, ← D_eq, ← coulomb, kernel_factor ha]
  change 2 * a / D a p * (2 * a / D a q) * (‖forward a p - forward a q‖ ^ 2)⁻¹ = _
  rw [div_mul_div_comm, div_mul_eq_mul_div]
  ring

theorem kernel_positive {p q : P} (hpq : p ≠ q) :
    0 < coulomb p q ∧ 0 < chord (chart ha p) (chart ha q) := by
  have h : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  constructor
  · exact inv_pos.mpr (pow_pos h _)
  rw [chord, chart_val, chart_val, chord_factor ha]
  exact inv_pos.mpr (mul_pos (mul_pos (scale_pos ha p) (scale_pos ha q)) (pow_pos h _))

end SeedCore.V5.B6Fock
