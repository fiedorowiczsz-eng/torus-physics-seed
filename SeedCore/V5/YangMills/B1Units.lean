import SeedCore.V5.YangMills.B1YMDynamics
import SeedCore.V5.YangMills.B1RestrictLift

/-!
Physical units for all nonzero electric couplings. Rescaling the electric,
scalar and matter variables by the same real number multiplies the full
Hamiltonian by its square, after changing the couplings as specified here.
The links themselves and the time variable are unchanged.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Bridge

variable {n : Fin 3 → ℕ}


def units (a : ℝ) (c : Couplings) : Couplings :=
  ⟨c.m,c.r,c.gY/a,c.lam/a^2,a*c.v,div_nonneg c.lam_nonneg (sq_nonneg _)⟩

def dilate (a : ℝ) (s : Phase n) : Phase n :=
  ((s.1.1,a • s.1.2.1,a • s.1.2.2),a • s.2)

variable {a : ℝ}

theorem units_inv (ha : a ≠ 0) (c : Couplings) : units a⁻¹ (units a c) = c := by
  rcases c with ⟨m,r,g,l,v,h⟩
  simp [units,div_eq_mul_inv,inv_pow,ha]

theorem dilate_inv (ha : a ≠ 0) (s : Phase n) : dilate a⁻¹ (dilate a s) = s := by
  simp [dilate,inv_smul_smul₀ ha]

theorem dilate_bijective (ha : a ≠ 0) : Function.Bijective (dilate (n := n) a) := by
  have h : Function.LeftInverse (dilate (n := n) a⁻¹) (dilate a) := dilate_inv ha
  exact ⟨h.injective,fun s => ⟨dilate a⁻¹ s,by simpa only [inv_inv] using dilate_inv (inv_ne_zero ha) s⟩⟩

theorem on_spin (a : ℝ) {F : DiracSpinor → DiracSpinor} (h : SpinLinear F) (X : IsoSpinor) :
    onSpin F (a • X) = a • onSpin F X :=
  (spinMap h).map_smul a X

theorem on_color (a : ℝ) (K : Mat2) (X : IsoSpinor) :
    isoActSpinor K (a • X) = a • isoActSpinor K X :=
  (isoTensor K).map_smul a X

theorem on_matrix (a : ℝ) (K : Mat2) (X : IsoSpinor) :
    isoActSpinor (a • K) X = a • isoActSpinor K X := by
  rw [← Complex.coe_smul,actSpinor_smul,Complex.coe_smul]

theorem scale_onsite (ha : a ≠ 0) (m r gY : ℝ) (K : Mat2) (X : IsoSpinor) :
    onsite m r (gY/a) (a • K) (a • X) = a • onsite m r gY K X := by
  rw [onsite,onsite,on_spin a betaSpin_linear,on_spin a axial_linear,on_color,
    on_matrix,smul_add,smul_comm a ((m + 3*r : ℝ):ℂ),smul_comm a (gY:ℂ)]
  rw [← Complex.coe_smul a (a • _),← mul_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ ha]

open B1Restrict (colourPair sitePair edgePair)

theorem site_scale (a : ℝ) (K D : Sites n → Mat2) :
    sitePair K (a • D) = a * sitePair K D := by
  simp only [sitePair,Pi.smul_apply,← Complex.coe_smul,B1Restrict.colourPair_smul_right,
    Finset.mul_sum]

theorem site_scale_left (a : ℝ) (K D : Sites n → Mat2) :
    sitePair (a • K) D = a * sitePair K D := by
  simp only [sitePair,Pi.smul_apply,← Complex.coe_smul,B1Restrict.colourPair_smul_left,
    Finset.mul_sum]

theorem edge_scale (a : ℝ) (K D : Links n) :
    edgePair K (a • D) = a * edgePair K D := by
  simp only [edgePair,Pi.smul_apply,site_scale,Finset.mul_sum]

theorem edge_scale_left (a : ℝ) (K D : Links n) :
    edgePair (a • K) D = a * edgePair K D := by
  simp only [edgePair,Pi.smul_apply,site_scale_left,Finset.mul_sum]

theorem unit_kinetic (a : ℝ) (F : Links n) (P : Sites n → Mat2) :
    B1Restrict.kinetic (a • F) (a • P) = a^2 * B1Restrict.kinetic F P := by
  rw [B1Restrict.kinetic,edge_scale,edge_scale_left,site_scale,site_scale_left,B1Restrict.kinetic]
  ring

theorem scale_color (a : ℝ) (K : Mat2) :
    colourPair (a • K) (a • K) = a^2 * colourPair K K := by
  rw [← Complex.coe_smul,B1Restrict.colourPair_smul_left,B1Restrict.colourPair_smul_right,
    sq,mul_assoc]

theorem unit_higgs (ha : a ≠ 0) (l v : ℝ) (Φ : Sites n → Mat2) :
    B1Restrict.higgsPotential (l/a^2) (a*v) (a • Φ) =
      a^2 * B1Restrict.higgsPotential l v Φ := by
  rw [B1Restrict.higgsPotential,B1Restrict.higgsPotential,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply,scale_color]
  field_simp

variable [∀ b, NeZero (n b)]

theorem scale_JR (ha : a ≠ 0) (c : Couplings) (U : Links n)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) :
    jrDiracH c.m c.r (c.gY/a) U (a • Φ) (a • Ψ) = a • jrDiracH c.m c.r c.gY U Φ Ψ := by
  funext x
  simp only [Pi.smul_apply,jrDiracH_hopping,scale_onsite ha,on_spin a (hop_linear _ _ _),
    on_color a,smul_add,Finset.smul_sum,smul_comm a ((2:ℂ)⁻¹)]

theorem unit_jr (ha : a ≠ 0) (c : Couplings) (U : Links n)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) :
    jrEnergy c.m c.r (c.gY/a) U (a • Φ) (a • Ψ) = a^2 * jrEnergy c.m c.r c.gY U Φ Ψ := by
  rw [jrEnergy,scale_JR ha,jrEnergy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change jrReal (a • Ψ x) (a • _) = _ * jrReal _ _
  rw [jrReal.map_smul]
  change a • jrReal (Ψ x) (a • _) = _
  rw [map_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem unit_gradient (a : ℝ) (U : Links n) (Φ : Sites n → Mat2) :
    B1Restrict.higgsSpatial U (a • Φ) = a^2 * B1Restrict.higgsSpatial U Φ := by
  simp only [B1Restrict.higgsSpatial,Finset.mul_sum,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,
    ← smul_sub,scale_color,mul_div_assoc]

theorem unit_wilson (a : ℝ) (q : ℝ) (U : Links n) :
    B1Restrict.wilsonEnergy (q/a) U = a^2 * B1Restrict.wilsonEnergy q U := by
  simp only [B1Restrict.wilsonEnergy,div_pow,← mul_div_assoc,div_div_eq_mul_div]
  ring

theorem unit_full (ha : a ≠ 0) (q : ℝ) (c : Couplings) (U F : Links n)
    (Φ P : Sites n → Mat2) (Ψ : DoubletField n) :
    B1Restrict.fullEnergy (c.lam/a^2) (a*c.v) c.m c.r (c.gY/a) (q/a)
        U (a • F) (a • Φ) (a • P) (a • Ψ) =
      a^2 * B1Restrict.fullEnergy c.lam c.v c.m c.r c.gY q U F Φ P Ψ := by
  simp only [B1Restrict.fullEnergy,B1Restrict.fullEnergyWith,B1Restrict.higgsMatter,
    unit_kinetic,unit_higgs ha,unit_gradient,unit_wilson,unit_jr ha,mul_add]

end SeedCore.V5.B1Bridge
