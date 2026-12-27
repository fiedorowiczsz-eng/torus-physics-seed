import SeedCore.V5.Fock.B6FockPole
import SeedCore.V5.Fock.B6FockSymmetry

/-!
# B6.3. Powrót działania SO(4) do współrzędnych pędu

Zerowe dopełnienie w biegunie daje działanie na klasach prawie wszędzie.
Dla całkowalnych rozwiązań stosujemy wyznaczoną wartość w biegunie
i otrzymujemy nowe rozwiązania punktowe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Filter

variable {E : Type*}

theorem act_congr (A : SO4) {Φ Ψ : S → E} (h : Φ =ᵐ[surface] Ψ) :
    act A Φ =ᵐ[surface] act A Ψ := by
  let R := (rotation A).symm
  have he := (turn R).measurableEmbedding.ae_map_iff
    (p := fun u => Φ u = Ψ u) (μ := surface)
  rw [(turn_preserving R).map_eq] at he
  exact he.mp h

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : ℝ} (ha : 0 < a)

def inMomentum (A : SO4) (ψ : P → E) (z : E) : P → E :=
  lowerWave ha (act A (liftWave a ψ z))

def moved (A : SO4) (p : P) : P :=
  back a ((turn (rotation A)).symm (chart ha p))

include ha

theorem lower_congr {Φ Ψ : S → E} (h : Φ =ᵐ[surface] Ψ) :
    lowerWave ha Φ =ᵐ[volume] lowerWave ha Ψ := by
  filter_upwards [(ae_chart ha (fun u => Φ u = Ψ u)).mp h] with p hp
  exact congrArg (fun z : E => (D a p ^ 2)⁻¹ • z) hp

theorem lift_lower_ae (Φ : S → E) (z : E) : liftWave a (lowerWave ha Φ) z =ᵐ[surface] Φ := by
  simpa only [lift_lower] using liftWave_ae a (lowerWave ha Φ) z (Φ pole)

theorem momentum_formula (A : SO4) (ψ : P → E) (z : E) (p : P)
    (h : (turn (rotation A)).symm (chart ha p) ≠ pole) :
    inMomentum ha A ψ z p =
      (D a (moved ha A p) / D a p) ^ 2 • ψ (moved ha A p) := by
  change (D a p ^ 2)⁻¹ • liftWave a ψ z ((turn (rotation A)).symm (chart ha p)) = _
  rw [liftWave, ite_eq_right h, smul_smul, div_pow, div_eq_mul_inv, mul_comm]
  rfl

theorem momentum_formula_ae (A : SO4) (ψ : P → E) (z : E) :
    ∀ᵐ p ∂volume, inMomentum ha A ψ z p =
      (D a (moved ha A p) / D a p) ^ 2 • ψ (moved ha A p) := by
  have h : ∀ᵐ u ∂surface, (turn (rotation A)).symm u ≠ pole :=
    (ae_punctured_turn (rotation A).symm).mono (fun _ hx => hx.2)
  exact ((ae_chart ha _).mp h).mono (fun p hp => momentum_formula ha A ψ z p hp)

theorem momentum_one (ψ : P → E) (z : E) : inMomentum ha 1 ψ z = ψ := by
  rw [inMomentum, act_one, lower_lift]

theorem momentum_mul_ae (A B : SO4) (ψ : P → E) (z w : E) :
    inMomentum ha A (inMomentum ha B ψ z) w =ᵐ[volume] inMomentum ha (A * B) ψ z := by
  unfold inMomentum
  rw [act_mul]
  exact lower_congr ha (act_congr A (lift_lower_ae ha _ w))

theorem so4_coulomb_ae (A : SO4) (g : ℝ) (ψ : P → E) (z : E) :
    CoulombAE a g (inMomentum ha A ψ z) ↔ CoulombAE a g ψ := by
  rw [inMomentum, lower_iff_fock_ae ha, so4_ae]
  exact (coulomb_iff_fock_ae ha g ψ z).symm

/-- Wszystkie pędy, także ten, który może przejść przez biegun. -/
theorem so4_coulomb_full (A : SO4) (g : ℝ) (ψ : P → E)
    (h : CoulombEquation a g ψ) (hi : Integrable ψ volume) :
    CoulombEquation a g (inMomentum ha A ψ (g • ∫ q, ψ q)) ∧
      Integrable (inMomentum ha A ψ (g • ∫ q, ψ q)) volume := by
  have hf := (full_sphere_iff ha g ψ (g • ∫ q, ψ q)).mpr ⟨h, hi, rfl⟩
  have hr := (so4_full A _ _).mpr hf
  have ht := (full_sphere_lower_iff ha g _).mp hr
  exact ⟨ht.1, ht.2.1⟩

end SeedCore.V5.B6Fock
