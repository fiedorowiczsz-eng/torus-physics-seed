import SeedCore.V5.Charge.ChargeCEdgeEnergy
import SeedCore.V5.Charge.ChargeCResidual
import SeedCore.V5.Charge.ChargeCScalarSite

/-!
# Różniczka części fermionowej obu wariantów Product.vEnergy

Wyprowadzamy kowariancję operatora z niezmienniczości energii dla
dowolnych pól U, Φ. Zmienna A jest równa zeru. W tej części używamy
tylko operatora na jednym włóknie i wariacji z ustalonymi polami.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

theorem mass_linear (b : Mode) : SpinLinear (massOp b) := by
  cases b
  · exact axial_linear
  · exact betaSpin_linear

theorem mass_mixes (b : Mode) : MixesWeyl (massOp b) := by
  cases b
  · exact axial_mixes
  · exact beta_mixes

theorem mass_adjoint (b : Mode) (p v : DiracSpinor) :
    star (diracInner p (massOp b v)) = diracInner v (massOp b p) := by
  cases b
  · exact axial_hermitian p v
  · exact betaSpin_hermitian p v

theorem onsite_symmetric (b : Mode) (y : ℝ) (Φ : Color) (X Z : IsoSpinor) :
    (jrInner X (onsiteY b y Φ Z)).re = (jrInner Z (onsiteY b y Φ X)).re := by
  have he := jrInner_tensor_adj (mass_linear b) (mass_adjoint b) Φ.val X Z
  rw [Φ.property.1] at he
  rw [onsiteY,onsiteY,jrInner_smul,jrInner_smul,← he]
  simp

theorem onsite_line (b : Mode) (y : ℝ) (Φ : Color) (X Z : IsoSpinor) (t : ℝ) :
    onsiteY b y Φ (X + t • Z) = onsiteY b y Φ X + t • onsiteY b y Φ Z := by
  have h := spin_combination (mass_linear b) 1 (t : ℂ) X Z
  have h' := colour_combination Φ.val 1 (t : ℂ) (onSpin (massOp b) X) (onSpin (massOp b) Z)
  simp only [one_smul] at h h'
  rw [← Complex.coe_smul,← Complex.coe_smul,onsiteY,onsiteY,onsiteY,h,h',smul_add,
    smul_comm (y : ℂ)]

theorem onsite_rate (b : Mode) (y : ℝ) (Φ : Color) (X Z : IsoSpinor) :
    HasDerivAt (fun t : ℝ => (jrInner (X+t • Z) (onsiteY b y Φ (X+t • Z))).re)
      (2 * (jrInner Z (onsiteY b y Φ X)).re) 0 := by
  let L := onsiteY b y Φ
  have he (t : ℝ) :
      (jrInner (X+t • Z) (L (X+t • Z))).re =
      (jrInner X (L X)).re + t * (2 * (jrInner Z (L X)).re + t * (jrInner Z (L Z)).re) := by
    unfold L
    rw [onsite_line,real_pair_add,real_pair_scale,jrInner_add,jrInner_add,
      ← Complex.coe_smul,jrInner_smul,jrInner_smul]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [onsite_symmetric b y Φ X Z]
    ring
  change HasDerivAt (fun t : ℝ => (jrInner (X+t • Z) (L (X+t • Z))).re) _ 0
  simp only [he]
  have hz := hasDerivAt_id' (0 : ℝ)
  have hc := (hz.mul_const (jrInner Z (L Z)).re).const_add (2 * (jrInner Z (L X)).re)
  simpa only [Pi.mul_apply,one_mul,zero_mul,add_zero,L] using
    (hz.mul hc).const_add (jrInner X (L X)).re

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

omit [∀ a, NeZero (n a)] in
def onsiteSum (d : Model Unit) (Φ : Scalar n) (Ψ : DoubletField n) : ℝ :=
  ∑ x, (jrInner (Ψ x) (onsiteY d.mode (d.y ()) (Φ x) (Ψ x))).re

theorem product_rate (d : Model Unit) (U : Links n) (Φ : Scalar n)
    (Ψ W : DoubletField n) :
    HasDerivAt (fun t : ℝ => jrEnergy d.c.m d.c.r 0 U (asMatrices Φ) (Ψ+t • W) +
      onsiteSum d Φ (Ψ+t • W))
      (2 * spinPair W (op d.mode d.c.m d.c.r (d.y ()) U Φ Ψ)) 0 := by
  have h₀ := jrEnergy_spin_derivative d.c.m d.c.r 0 U (asMatrices Φ)
    (fun x => (Φ x).property.1) Ψ W
  have h₁ : HasDerivAt (fun t : ℝ => onsiteSum d Φ (Ψ+t • W))
      (∑ x, 2 * (jrInner (W x) (onsiteY d.mode (d.y ()) (Φ x) (Ψ x))).re) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      onsite_rate d.mode (d.y ()) (Φ x) (Ψ x) (W x)
  refine (h₀.fun_add h₁).congr_deriv ?_
  simp only [spinPair,op,Pi.add_apply,jrInner_add,Complex.add_re,Finset.sum_add_distrib,
    mul_add,Finset.mul_sum]

variable {F : Sites n → IsoSpinor → IsoSpinor} {d : Model Unit} {Φ : Scalar n}

/-- Ten sam test rodziny dla obu trybów Yukawy. -/
theorem product_family
    (he : ∀ U : Links n, (∀ a x, IsSU2Mat (U a x)) → ∀ Ψ : DoubletField n,
      vEnergy d ((U,Φ),0,fun _ x => F x (Ψ x)) = vEnergy d ((U,Φ),0,fun _ => Ψ)) :
    PreservesFamily d.c.m d.c.r 0 (asMatrices Φ) (onsiteSum d Φ) F := by
  intro U hu Ψ
  have h := he U hu Ψ
  rw [one_flavour_energy,one_flavour_energy] at h
  exact mul_left_cancel₀ d.positive.ne' (add_left_cancel h)

end SeedCore.V5.ChargeC
