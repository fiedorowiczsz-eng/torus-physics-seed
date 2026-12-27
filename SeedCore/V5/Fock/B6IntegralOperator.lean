import SeedCore.V5.Fock.B6Total

/-!
The actual singular integral, as a bounded complex linear map on L².
We prove the a.e. equations, including integrability, before using
any spectral data.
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


theorem sq_norm (f : H) :
    ‖f‖^2 = ∫ u, ‖f u‖^2 ∂surface := by
  apply Complex.ofReal_injective
  have hh : inner ℂ f f = (↑‖f‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  rw [← integral_complex_ofReal,Complex.ofReal_pow,← hh,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with u
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _

def integralMap (f : H) : H := (sphereIntegral_L2 (Lp.memLp f)).1.toLp _

theorem integralMap_ae (f : H) :
    (integralMap f : S → ℂ) =ᵐ[surface] sphereIntegral f :=
  MemLp.coeFn_toLp _

theorem integralMap_bound (f : H) : ‖integralMap f‖ ≤ area * ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg area_pos.le (norm_nonneg _)),
    sq_norm,mul_pow,sq_norm]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (sphereIntegral_L2 (Lp.memLp f)).2
  filter_upwards [integralMap_ae f] with u hu
  rw [hu]

theorem rows (f : H) : ∀ᵐ u ∂surface, Integrable (sphereRow f u) surface :=
  integrable_rows_ae ((Lp.memLp f).integrable (by norm_num))

theorem integralMap_add (f g : H) : integralMap (f+g) = integralMap f + integralMap g := by
  apply Lp.ext
  filter_upwards [integralMap_ae (f+g),Lp.coeFn_add (integralMap f) (integralMap g),
    integralMap_ae f, integralMap_ae g,rows f,rows g] with u hu he hf hg hi hj
  rw [hu,he,Pi.add_apply,hf,hg,sphereIntegral_congr (Lp.coeFn_add f g)]
  unfold sphereIntegral
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with v
  rw [sphereRow,Pi.add_apply,smul_add]; rfl

theorem integralMap_smul (c : ℂ) (f : H) : integralMap (c • f) = c • integralMap f := by
  apply Lp.ext
  filter_upwards [integralMap_ae (c • f),Lp.coeFn_smul c (integralMap f),
    integralMap_ae f] with u hu he hf
  rw [hu,he,Pi.smul_apply,hf,sphereIntegral_congr (Lp.coeFn_smul c f)]
  unfold sphereIntegral
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with v
  rw [sphereRow,Pi.smul_apply,smul_comm]; rfl

def integralOperator : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := integralMap
       map_add' := integralMap_add
       map_smul' := integralMap_smul } : H →ₗ[ℂ] H) area integralMap_bound

theorem operator_ae (f : H) : (integralOperator f : S → ℂ) =ᵐ[surface] sphereIntegral f :=
  integralMap_ae f

theorem integral_packet {k : ℕ} (A : Spin k) :
    integralOperator (packet A) = (value k : ℂ) • packet A := by
  apply Lp.ext
  filter_upwards [operator_ae (packet A),
    Lp.coeFn_smul (value k : ℂ) (packet A),packet_ae A] with u hu he hf
  rw [hu,he,Pi.smul_apply,hf,sphereIntegral_congr (packet_ae A),wave_eigen,
    Complex.real_smul,smul_eq_mul]

theorem conjugate_int {f : S → ℂ} (h : Integrable f surface) :
    Integrable (fun x => conj (f x)) surface :=
  h.mono h.aestronglyMeasurable.star (ae_of_all _ fun x => (Complex.norm_conj (f x)).le)

theorem operator_selfadjoint (f g : H) :
    inner ℂ (integralOperator f) g = inner ℂ f (integralOperator g) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  let F (z : S × S) := conj (sphereRow f z.1 z.2) * g z.1
  have hm : AEStronglyMeasurable F (surface.prod surface) :=
    (joint_integrable ((Lp.memLp f).integrable (by norm_num))).aestronglyMeasurable.star.mul
      (Lp.memLp g).aestronglyMeasurable.comp_fst
  have hi : Integrable F (surface.prod surface) := by
    refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
    · filter_upwards [rows f] with u hu
      exact (conjugate_int hu).mul_const (g u)
    let h (u : S) := ‖f u‖ ^ 2
    have hh := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
    have hg := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
    have hz := (integrable_sphereIntegral hh).add (hg.const_mul area)
    refine hz.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [integrable_rows_ae hh,rows f] with u hh' hf
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    change _ ≤ (∫ v, sphereRow h u v ∂surface) + area * ‖g u‖^2
    rw [show area = ∫ v, chord u v ∂surface from (integral_chord u).symm,
      ← integral_mul_const,← integral_add hh' ((integrable_chord u).mul_const _)]
    have hg' : Integrable (fun v => sphereRow h u v + chord u v * ‖g u‖^2) surface :=
      hh'.add ((integrable_chord u).mul_const _)
    have hv : Integrable (fun v => F (u,v)) surface := (conjugate_int hf).mul_const (g u)
    apply integral_mono hv.norm hg'
    intro v
    simp only [F,h,norm_mul,Complex.norm_conj,sphereRow,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (chord_nonneg u v),smul_eq_mul]
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (chord_nonneg u v)
    nlinarith [sq_nonneg (‖f v‖-‖g u‖),sq_nonneg ‖f v‖,sq_nonneg ‖g u‖]
  calc
    _ = ∫ z, F z ∂surface.prod surface := by
      rw [integral_prod _ hi]
      apply integral_congr_ae
      filter_upwards [operator_ae f] with u hu
      rw [hu,RCLike.inner_apply,mul_comm]
      dsimp only [F]
      rw [integral_mul_const,integral_conj]
      rfl
    _ = _ := by
      rw [integral_prod_symm _ hi]
      apply integral_congr_ae
      filter_upwards [operator_ae g] with u hu
      rw [hu,RCLike.inner_apply,sphereIntegral,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with v
      simp only [F,sphereRow,Complex.real_smul,map_mul,Complex.conj_ofReal,chord_comm v u]
      ring

end SeedCore.V5.B6Sphere
