import SeedCore.V5.Fock.B6SpinWave

/-! Isometric, equivariant maps of the individual SEED levels. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin

open SeedCore.L5_HydrogenLevels SeedCore.V5.B6Hilbert
open scoped ENNReal

variable {k : ℕ}

def normalization (k : ℕ) := (Real.sqrt (value k))⁻¹

theorem normalization_pos (k : ℕ) : 0 < normalization k :=
  inv_pos.mpr (Real.sqrt_pos.mpr (value_pos k))

def scaled (k : ℕ) : Block k ≃ₗ[ℂ] Spin k :=
  (twist k).trans (LinearEquiv.smulOfUnit
    (Units.mk0 (normalization k : ℂ) (Complex.ofReal_ne_zero.mpr (normalization_pos k).ne')))

theorem scaled_apply (x : Block k) :
    scaled k x = (normalization k : ℂ) • twist k x := rfl

theorem scaled_pair (x y : Block k) :
    inner ℂ (packet (scaled k x)) (packet (scaled k y)) = inner ℂ x y := by
  rw [scaled_apply,scaled_apply,packet_smul,packet_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,packet_inner,twist_pairing]
  have hc : normalization k * normalization k * value k = 1 := by
    rw [← sq,normalization,inv_pow,Real.sq_sqrt (value_pos k).le,
      inv_mul_cancel₀ (value_pos k).ne']
  rw [← mul_assoc,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,hc,
    Complex.ofReal_one,one_mul]

def shell (k : ℕ) : Block k →ₗᵢ[ℂ] H :=
  LinearMap.isometryOfInner
    ({ toFun := fun x => packet (scaled k x)
       map_add' := fun x y => by rw [map_add,packet_add]
       map_smul' := fun c x => by rw [map_smul,packet_smul]; rfl } : Block k →ₗ[ℂ] H)
    scaled_pair

theorem shell_def (x : Block k) : shell k x = packet (scaled k x) := rfl

def image (x : Block k) := wave (scaled k x)

theorem shell_ae (x : Block k) : (shell k x : S → ℂ) =ᵐ[surface] image x :=
  packet_ae _

theorem image_inj (k : ℕ) : Function.Injective (image (k := k)) :=
  (wave_injective k).comp (scaled k).injective

theorem image_paired (x y : Block k) :
    (∫ u, conj (image x u) * image y u ∂surface) = inner ℂ x y := by
  rw [← scaled_pair x y,packet_inner,← Complex.real_smul,← parseval]; rfl

theorem image_rotation (R : B6Cover.SO4) (x : Block k) :
    image (rotateBlock R x) = act R (image x) := by
  obtain ⟨⟨g,h⟩,rfl⟩ := cover_surjective R
  rw [image,image,scaled_apply,scaled_apply,twist_action,← rotate_wave,
    Matrix.mul_smul,Matrix.smul_mul]

theorem image_zero (k : ℕ) : image (0 : Block k) = 0 := by
  rw [image,map_zero,wave_zero]

theorem image_nonzero {x : Block k} : image x ≠ 0 ↔ x ≠ 0 := by
  rw [← image_zero k,(image_inj k).ne_iff]

theorem image_fock (x : Block k) : FockEquation ((value k)⁻¹) (image x) := by
  intro u
  constructor
  · have hi := bounded_integrable (kernel_int u) (wave_cont (scaled k x))
    unfold sphereRow image
    simpa only [Complex.real_smul,kernel] using hi
  rw [image,wave_eigen,inv_smul_smul₀ (value_pos k).ne']

end SeedCore.V5.B6Sphere
