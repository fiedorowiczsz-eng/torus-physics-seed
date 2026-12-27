import SeedCore.V5.Fock.B6FockSurface

/-!
# B6.3. Równania i przekształcenie funkcji falowej

Parametr g zawiera stałe z wybranej konwencji transformaty Fouriera.
Całkowalność należy do treści równania w każdym badanym punkcie.
Funkcja falowa może przyjmować wartości rzeczywiste lub zespolone.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def momentumRow (ψ : P → E) (p q : P) : E := coulomb p q • ψ q

def sphereRow (Φ : S → E) (u v : S) : E := chord u v • Φ v

def momentumIntegral (ψ : P → E) (p : P) : E := ∫ q, momentumRow ψ p q

def sphereIntegral (Φ : S → E) (u : S) : E := ∫ v, sphereRow Φ u v ∂surface

def CoulombAt (a g : ℝ) (ψ : P → E) (p : P) : Prop :=
  Integrable (momentumRow ψ p) volume ∧ D a p • ψ p = g • momentumIntegral ψ p

def FockAt (k : ℝ) (Φ : S → E) (u : S) : Prop :=
  Integrable (sphereRow Φ u) surface ∧ Φ u = k • sphereIntegral Φ u

def CoulombEquation (a g : ℝ) (ψ : P → E) : Prop := ∀ p, CoulombAt a g ψ p

def CoulombAE (a g : ℝ) (ψ : P → E) : Prop := ∀ᵐ p ∂volume, CoulombAt a g ψ p

def FockEquation (k : ℝ) (Φ : S → E) : Prop := ∀ u, FockAt k Φ u

def FockOff (k : ℝ) (Φ : S → E) (b : S) : Prop := ∀ u, u ≠ b → FockAt k Φ u

def FockAE (k : ℝ) (Φ : S → E) : Prop := ∀ᵐ u ∂surface, FockAt k Φ u

theorem surface_off (b : S) : surface.restrict {b}ᶜ = surface :=
  Measure.restrict_eq_self_of_ae_mem (ae_ne b)

/-- Obie strony używają tej samej miary, także dla całki po sferze bez punktu. -/
theorem fock_off_iff_restrict (k : ℝ) (Φ : S → E) (b : S) :
    FockOff k Φ b ↔ ∀ u ∈ ({b}ᶜ : Set S),
      IntegrableOn (sphereRow Φ u) {b}ᶜ surface ∧
        Φ u = k • ∫ v in {b}ᶜ, sphereRow Φ u v ∂surface := by
  simp only [IntegrableOn, surface_off, FockOff, FockAt, sphereIntegral, mem_compl_iff,
    mem_singleton_iff]

theorem FockOff.ae {k : ℝ} {Φ : S → E} {b : S} (h : FockOff k Φ b) : FockAE k Φ := by
  unfold FockAE
  filter_upwards [ae_ne b] with u hu
  exact h u hu

theorem FockEquation.off {k : ℝ} {Φ : S → E} (h : FockEquation k Φ) (b : S) :
    FockOff k Φ b := fun u _ => h u

theorem sphereRow_congr {Φ Ψ : S → E} (h : Φ =ᵐ[surface] Ψ) (u : S) :
    sphereRow Φ u =ᵐ[surface] sphereRow Ψ u := by
  filter_upwards [h] with v hv
  exact congrArg (fun z : E => chord u v • z) hv

theorem sphereIntegral_congr {Φ Ψ : S → E} (h : Φ =ᵐ[surface] Ψ) :
    sphereIntegral Φ = sphereIntegral Ψ :=
  funext (fun u => integral_congr_ae (sphereRow_congr h u))

theorem fockAt_congr {k : ℝ} {Φ Ψ : S → E} (h : Φ =ᵐ[surface] Ψ)
    {u : S} (hu : Φ u = Ψ u) : FockAt k Φ u ↔ FockAt k Ψ u := by
  rw [FockAt, FockAt, integrable_congr (sphereRow_congr h u), sphereIntegral_congr h, hu]

theorem fockAE_congr {k : ℝ} {Φ Ψ : S → E} (h : Φ =ᵐ[surface] Ψ) :
    FockAE k Φ ↔ FockAE k Ψ := by
  unfold FockAE
  apply eventually_congr
  filter_upwards [h] with u hu
  exact fockAt_congr h hu

open Classical in
/-- Wartość z w biegunie nie jest wyznaczona przez stereografię. -/
def liftWave (a : ℝ) (ψ : P → E) (z : E) (u : S) : E :=
  if u = pole then z else D a (back a u) ^ 2 • ψ (back a u)

@[simp] theorem liftWave_pole (a : ℝ) (ψ : P → E) (z : E) :
    liftWave a ψ z pole = z := by simp [liftWave]

theorem liftWave_ae (a : ℝ) (ψ : P → E) (z w : E) :
    liftWave a ψ z =ᵐ[surface] liftWave a ψ w := by
  filter_upwards [ae_ne pole] with u hu
  simp only [liftWave, ite_eq_right hu]

variable {a : ℝ} (ha : 0 < a)

/-- Odwrotny czynnik konforemny to dokładnie (a² + |p|²)⁻². -/
def lowerWave (Φ : S → E) (p : P) : E := (D a p ^ 2)⁻¹ • Φ (chart ha p)

include ha

@[simp] theorem liftWave_chart (ψ : P → E) (z : E) (p : P) :
    liftWave a ψ z (chart ha p) = D a p ^ 2 • ψ p := by
  rw [liftWave, ite_eq_right (chart_ne_pole ha p), back_chart ha]

@[simp] theorem lower_lift (ψ : P → E) (z : E) :
    lowerWave ha (liftWave a ψ z) = ψ := by
  funext p
  rw [lowerWave, liftWave_chart, inv_smul_smul₀ (pow_pos (D_pos ha p) 2).ne']

@[simp] theorem lift_lower (Φ : S → E) : liftWave a (lowerWave ha Φ) (Φ pole) = Φ := by
  funext u
  by_cases hu : u = pole
  · rw [hu, liftWave_pole]
  obtain ⟨p, rfl⟩ := (show u ∈ range (chart ha) by rw [range_chart]; exact hu)
  rw [liftWave_chart, lowerWave, smul_inv_smul₀ (pow_pos (D_pos ha p) 2).ne']

end SeedCore.V5.B6Fock
