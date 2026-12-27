import SeedCore.V5.Fock.B6Quantization
import SeedCore.V5.Hydrogen.B6HilbertEigen

/-!
For the normalization of B6Fock, a = gπ²/n. Here a denotes the positive
stereographic scale and g the coefficient of the Coulomb integral.
The bound energy is −a². No microscopic identification of g is assumed.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin

open SeedCore.L5_HydrogenLevels SeedCore.V5.B6Hilbert
open scoped ENNReal

variable {k : ℕ} {a g : ℝ} {ψ : P → ℂ}

def scale (g : ℝ) (k : ℕ) := g * π^2 / dim k

theorem scale_iff (ha : 0 < a) (g : ℝ) (k : ℕ) :
    g / (2*a) = (value k)⁻¹ ↔ a = scale g k := by
  have hm := (dim_pos k).ne'
  have hp := Real.pi_pos
  rw [scale,value,area,inv_div]
  field_simp
  constructor <;> intro <;> linarith

theorem scale_positive (hg : 0 < g) (k : ℕ) : 0 < scale g k :=
  div_pos (mul_pos hg (pow_pos Real.pi_pos _)) (dim_pos k)

theorem scale_energy (g : ℝ) (k : ℕ) :
    energy ((g*π^2)^2) k = -(scale g k)^2 := by rw [energy,scale,div_pow,neg_div]; rfl

theorem complete_zero (ha : 0 < a) (g : ℝ) (ψ : P → ℂ) :
    completeWave a g ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    have hh := lower_lift ha ψ (g • ∫ q, ψ q)
    rw [← hh]
    change lowerWave ha (completeWave a g ψ) = _
    rw [h]
    funext p
    simp [lowerWave]
  rintro rfl
  funext u
  simp [completeWave,liftWave]

theorem coulomb_nonzero (ha : 0 < a) (h : CoulombEquation a g ψ) (hn : ψ ≠ 0) :
    0 < g ∧ ∃! k : ℕ, a = scale g k := by
  have he := (coulomb_iff_fock ha g ψ).mp h
  have hr := quantized he (mt (complete_zero ha g ψ).mp hn)
  obtain ⟨k,hk,hU⟩ := hr
  have hs := (scale_iff ha g k).mp hk
  have hg : 0 < g / (2*a) := hk.symm ▸ inv_pos.mpr (value_pos k)
  exact ⟨by simpa using (lt_div_iff₀ (by positivity : 0 < 2*a)).mp hg,k,hs,fun j hj => hU j ((scale_iff ha g j).mpr hj)⟩

def momentum (ha : 0 < a) (x : Block k) := lowerWave ha (image x)

theorem momentum_norm (ha : 0 < a) (x : Block k) :
    (2*a)^3 * (∫ p, D a p * ‖momentum ha x p‖^2) = ‖x‖^2 := by
  rw [← integral_lift_square ha _ (0:ℂ),← (shell k).norm_map x,sq_norm]
  apply integral_congr_ae
  filter_upwards [lift_lower_ae ha (image x) (0:ℂ),shell_ae x] with u hu hy
  rw [momentum,hu,hy]

theorem momentum_injective (ha : 0 < a) (k : ℕ) : Function.Injective (momentum (k := k) ha) := by
  intro x y he
  have h := lift_lower_ae ha (image x) (0:ℂ)
  unfold momentum at he
  rw [he] at h
  exact image_inj k (Measure.eq_of_ae_eq (h.symm.trans (lift_lower_ae ha (image y) 0))
    (image_fock x).continuous (image_fock y).continuous)

theorem momentum_zero (ha : 0 < a) (k : ℕ) : momentum ha (0 : Block k) = 0 := by
  funext p
  simp [momentum,image_zero,lowerWave]

theorem momentum_iff (ha : 0 < a) (hs : a = scale g k) :
    CoulombEquation a g ψ ↔ ∃! x : Block k, momentum ha x = ψ := by
  have hh := (scale_iff ha g k).mpr hs
  constructor
  · intro h
    have hf := (coulomb_iff_fock ha _ _).mp h
    rw [hh] at hf
    obtain ⟨x,hx,_⟩ := (fock_classification k).mp hf
    have he : momentum ha x = ψ := by
      rw [momentum,hx,completeWave,lower_lift]
    exact ⟨x,he,fun y hy => momentum_injective ha k (hy.trans he.symm)⟩
  rintro ⟨x,rfl,_⟩
  apply (lower_iff_fock_off ha _ _).mpr
  rw [hh]
  exact (image_fock x).off _

theorem coulomb_levels (ha : 0 < a) (g : ℝ) :
    (∃ ψ : P → ℂ, ψ ≠ 0 ∧ CoulombEquation a g ψ) ↔
      0 < g ∧ ∃! k : ℕ, a = scale g k := by
  constructor
  · rintro ⟨ψ,hn,h⟩
    exact coulomb_nonzero ha h hn
  rintro ⟨_,k,hk,_⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : Block k)
  exact ⟨momentum ha x,fun hh => hx (momentum_injective ha k (hh.trans (momentum_zero ha k).symm)),
    (momentum_iff ha hk).mpr ⟨x,rfl,fun _ hy => momentum_injective ha k hy⟩⟩

end SeedCore.V5.B6Sphere
