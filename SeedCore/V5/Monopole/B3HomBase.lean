import SeedCore.L5_BPSHedgehog

/-!
# B3.1. Forma Kroneckera i konwencja całkowania

`degree` działa na mapach kątowych. `degreeOn` ogranicza pole przestrzenne do
sfery o promieniu `R`, a `degreeS2` używa bezpośrednio sfery jednostkowej.
Wszystkie trzy definicje mają tę samą orientację i tę samą normalizację.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open SeedCore.L5_BPSHedgehog Real

/-- Iloczyn potrójny `n · (u × v)` w kolejności osi SEED. -/
def det3 (n u v : Space) : ℝ :=
  n 0 * (u 1 * v 2 - u 2 * v 1) +
  n 1 * (u 2 * v 0 - u 0 * v 2) +
  n 2 * (u 0 * v 1 - u 1 * v 0)

/-- Dodatnio zorientowana parametryzacja sfery jednostkowej. -/
def spherePoint (θ φ : ℝ) : Space :=
  !₂[sin θ * cos φ, sin θ * sin φ, cos θ]

/-- Parametryzacja sfery w przestrzeni fizycznej. -/
def sphereR (R θ φ : ℝ) : Space := R • spherePoint θ φ

/-- Współczynnik ściągnięcia formy pola powierzchni względem `dθ ∧ dφ`. -/
def density (n : ℝ → ℝ → Space) (θ φ : ℝ) : ℝ :=
  det3 (n θ φ) (deriv (fun t => n t φ) θ) (deriv (fun p => n θ p) φ)

/-- Znormalizowana forma Kroneckera w parametrach sferycznych. -/
def kronecker (n : ℝ → ℝ → Space) (θ φ : ℝ) : ℝ :=
  (1 / (4 * π)) * density n θ φ

/-- Całka stopnia. Czynnik normalizacji stoi przed całką iterowaną. -/
def degree (n : ℝ → ℝ → Space) : ℝ :=
  (1 / (4 * π)) * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, density n θ φ

/-- Całka stopnia kierunku pola na sferze fizycznej. -/
def degreeOn (n : Space → Space) (R : ℝ) : ℝ :=
  degree (fun θ φ => n (sphereR R θ φ))

/-- Kierunek pola jeża występujący po prawej stronie `hedgehog_direction`. -/
def hedgehogDir (x : Space) : Space := ‖x‖⁻¹ • x

/-- Kierunek jeża na sferze o promieniu `R`. -/
def hedgehogMap (R θ φ : ℝ) : Space := hedgehogDir (sphereR R θ φ)

theorem spherePoint_norm (θ φ : ℝ) : ‖spherePoint θ φ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [space_norm_sq]
  change (sin θ * cos φ) ^ 2 + (sin θ * sin φ) ^ 2 + cos θ ^ 2 = (1 : ℝ) ^ 2
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sin_sq_add_cos_sq, one_pow]

theorem sphereR_norm {R : ℝ} (hR : 0 < R) (θ φ : ℝ) : ‖sphereR R θ φ‖ = R := by
  rw [sphereR, norm_smul, spherePoint_norm, mul_one, Real.norm_eq_abs, abs_of_pos hR]

/-- Sfera jako podtyp przestrzeni bazowej. -/
abbrev S2 := Metric.sphere (0 : Space) 1

/-- Parametryzacja z wartościami na sferze. -/
def sphereParam (θ φ : ℝ) : S2 :=
  ⟨spherePoint θ φ, by simp [spherePoint_norm]⟩

/-- Stopień mapy między sferami w tej samej konwencji całkowej. -/
def degreeS2 (f : S2 → S2) : ℝ :=
  degree (fun θ φ => (f (sphereParam θ φ) : Space))

end SeedCore.V5.B3Hom
end
