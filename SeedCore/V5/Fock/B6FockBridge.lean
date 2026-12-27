import SeedCore.V5.Fock.B6FockChange
import SeedCore.V5.Fock.B6FockEquation

/-!
# B6.3. Dokładna równoważność równań całkowych

Jeśli D(p) ψ(p) = g ∫ C(p,q) ψ(q) dq i Φ(F(p)) = D(p)² ψ(p),
to Φ(u) = (g/(2a)) ∫ K(u,v) Φ(v) dσ(v) poza biegunem.
Wersja prawie wszędzie jest dwustronna także przy zmianie reprezentanta.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Filter

variable {a : ℝ} (ha : 0 < a)
include ha

/-- Wszystkie czynniki z różniczki, jądra i funkcji falowej połączone w jednym wzorze. -/
theorem weighted_kernel (p q : P) :
    J a q * chord (chart ha p) (chart ha q) * D a q ^ 2 =
      (2 * a * D a p) * coulomb p q := by
  have hp := D_pos ha p
  have hq := D_pos ha q
  rw [kernel_factor ha, J, scale, scale]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem row_transport (ψ : P → E) (z : E) (p q : P) :
    J a q • sphereRow (liftWave a ψ z) (chart ha p) (chart ha q) =
      (2 * a * D a p) • momentumRow ψ p q := by
  rw [sphereRow, momentumRow, liftWave_chart]
  simp only [smul_smul, ← mul_assoc, weighted_kernel ha]

theorem row_integrable_iff (ψ : P → E) (z : E) (p : P) :
    Integrable (sphereRow (liftWave a ψ z) (chart ha p)) surface ↔
      Integrable (momentumRow ψ p) volume := by
  rw [integrable_chart_iff ha]
  simp_rw [row_transport ha]
  exact integrable_fun_smul_iff (mul_pos (by positivity) (D_pos ha p)).ne' _

theorem integral_transport (ψ : P → E) (z : E) (p : P) :
    sphereIntegral (liftWave a ψ z) (chart ha p) =
      (2 * a * D a p) • momentumIntegral ψ p := by
  rw [sphereIntegral, integral_chart ha, momentumIntegral]
  simp_rw [row_transport ha]
  exact integral_smul _ _

/-- Formuła wprost dla całki z funkcją falową, z jawnie przekazaną całkowalnością. -/
theorem coulomb_to_chord (ψ : P → E) (z : E) (p : P)
    (h : Integrable (fun q => (‖p - q‖ ^ 2)⁻¹ • ψ q) volume) :
    Integrable (fun v : S => (‖forward a p - v.val‖ ^ 2)⁻¹ • liftWave a ψ z v) surface ∧
    (∫ q, (‖p - q‖ ^ 2)⁻¹ • ψ q) =
      (2 * a * (a ^ 2 + ‖p‖ ^ 2))⁻¹ •
        ∫ v : S, (‖forward a p - v.val‖ ^ 2)⁻¹ • liftWave a ψ z v ∂surface := by
  refine ⟨(row_integrable_iff ha ψ z p).mpr h, ?_⟩
  rw [← D_eq]
  change momentumIntegral ψ p = (2 * a * D a p)⁻¹ • sphereIntegral (liftWave a ψ z) (chart ha p)
  rw [integral_transport ha, inv_smul_smul₀ (mul_pos (by positivity) (D_pos ha p)).ne']

theorem equation_chart_iff (g : ℝ) (ψ : P → E) (z : E) (p : P) :
    CoulombAt a g ψ p ↔ FockAt (g / (2 * a)) (liftWave a ψ z) (chart ha p) := by
  rw [CoulombAt, FockAt, row_integrable_iff ha, liftWave_chart, integral_transport ha]
  apply and_congr_right
  intro _
  have h : g / (2 * a) * (2 * a * D a p) = D a p * g := by field_simp
  rw [smul_smul, h, pow_two, mul_smul, mul_smul, smul_right_inj (D_pos ha p).ne']

/-- Równanie w każdym pędzie odpowiada równaniu na sferze bez jednego punktu. -/
theorem coulomb_iff_fock_off (g : ℝ) (ψ : P → E) (z : E) :
    CoulombEquation a g ψ ↔ FockOff (g / (2 * a)) (liftWave a ψ z) pole := by
  constructor
  · intro h u hu
    obtain ⟨p, rfl⟩ := (show u ∈ range (chart ha) by rw [range_chart]; exact hu)
    exact (equation_chart_iff ha g ψ z p).mp (h p)
  · intro h p
    exact (equation_chart_iff ha g ψ z p).mpr (h _ (chart_ne_pole ha p))

theorem coulomb_iff_fock_ae (g : ℝ) (ψ : P → E) (z : E) :
    CoulombAE a g ψ ↔ FockAE (g / (2 * a)) (liftWave a ψ z) := by
  rw [FockAE, ae_chart ha]
  exact eventually_congr (ae_of_all _ (equation_chart_iff ha g ψ z))

theorem lower_iff_fock_off (g : ℝ) (Φ : S → E) :
    CoulombEquation a g (lowerWave ha Φ) ↔ FockOff (g / (2 * a)) Φ pole := by
  rw [coulomb_iff_fock_off ha g _ (Φ pole), lift_lower]

theorem lower_iff_fock_ae (g : ℝ) (Φ : S → E) :
    CoulombAE a g (lowerWave ha Φ) ↔ FockAE (g / (2 * a)) Φ := by
  rw [coulomb_iff_fock_ae ha g _ (Φ pole), lift_lower]

/-- Brakujące równanie w biegunie wybiera jedyną wartość reprezentanta,
gdy w tym punkcie istnieje całka. -/
theorem extension_iff (g : ℝ) (ψ : P → E) (z : E) :
    FockEquation (g / (2 * a)) (liftWave a ψ z) ↔
      CoulombEquation a g ψ ∧ Integrable (sphereRow (liftWave a ψ 0) pole) surface ∧
      z = (g / (2 * a)) • sphereIntegral (liftWave a ψ 0) pole := by
  have he := liftWave_ae a ψ z 0
  have hp : FockAt (g / (2 * a)) (liftWave a ψ z) pole ↔
      Integrable (sphereRow (liftWave a ψ 0) pole) surface ∧
      z = (g / (2 * a)) • sphereIntegral (liftWave a ψ 0) pole := by
    rw [FockAt, integrable_congr (sphereRow_congr he pole), liftWave_pole,
      sphereIntegral_congr he]
  rw [← hp, coulomb_iff_fock_off ha g _ z]
  refine ⟨fun h => ⟨h.off pole, h pole⟩, ?_⟩
  rintro ⟨hoff, hb⟩ x
  rcases eq_or_ne x pole with rfl | hx
  · exact hb
  · exact hoff _ hx

theorem unique_extension (g : ℝ) (ψ : P → E) (h : CoulombEquation a g ψ)
    (hi : Integrable (sphereRow (liftWave a ψ 0) pole) surface) :
    ∃! z, FockEquation (g / (2 * a)) (liftWave a ψ z) := by
  exact ⟨_, (extension_iff ha g ψ _).mpr ⟨h, hi, rfl⟩,
    fun z hz => ((extension_iff ha g ψ z).mp hz).2.2⟩

end SeedCore.V5.B6Fock
