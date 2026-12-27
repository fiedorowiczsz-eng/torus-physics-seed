import SeedCore.V5.Unification.GrowthUMatter
import SeedCore.V5.YangMills.B1RestrictAxial

/-!
Sharpness data for the polynomial estimate. With λ = m = r = 0 choose
one polarised spinor in each colour and opposite Yukawa orientations.
The charge matrices cancel but the two Higgs sources reinforce.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

namespace Acceleration

def pairModel (b : Mode) : Model (Fin 2) where
  c := ⟨0,0,3,0,1,le_rfl⟩
  mode := b
  Q := fun i => if i = 0 then 1 else -1
  orientation := fun i => if i = 0 then -1 else 1
  weight := 2
  positive := by norm_num

def phase : Mode → ℂ
  | .chiral => Complex.I
  | .scalar => 1

def polarised (b : Mode) (i : Fin 2) : IsoSpinor :=
  fun j => if j = i then ((1,0),(phase b,0)) else 0

def axis : Color := fromSeed (1,0)

theorem spin_eigen (b : Mode) (i : Fin 2) :
    onSpin (massOp b) (polarised b i) = polarised b i := by
  funext j
  by_cases h : j = i <;> cases b <;>
    simp [onSpin,massOp,axial,betaSpin,polarised,h,phase,Complex.I_mul_I]

theorem spin_density (b : Mode) (i : Fin 2) :
    jrDensity (polarised b i) = 2 := by
  cases b <;> fin_cases i <;>
    norm_num [jrDensity,diracDensity,normSq,polarised,phase,Fin.sum_univ_two]

theorem spin_pairing (b : Mode) (i : Fin 2) (K : Color) :
    (jrInner (polarised b i) (isoActSpinor K.val (polarised b i))).re =
      2 * (K.val i i).re := by
  cases b <;> fin_cases i <;>
    norm_num [jrInner,Fin.sum_univ_two,diracInner,pairInner,actSpinor_apply,
      polarised,phase,Complex.mul_re,Complex.mul_im] <;> ring

theorem pair_charge (b : Mode) : charge (polarised b 0) + charge (polarised b 1) = 0 := by
  apply color_ext
  intro K
  rw [Submodule.coe_add,trPair_add_left,charge_pair,charge_pair,spin_pairing,spin_pairing]
  have h := congrArg Complex.re (traceless K)
  rw [Matrix.trace_fin_two,Complex.add_re,Complex.zero_re] at h
  have he : trPair (0 : Color).val K.val = 0 := by simp [trPair]
  linarith

theorem axis_pair (K : Color) : trPair axis.val K.val = (K.val 0 0).re := by
  have ht := congrArg Complex.re (traceless K)
  rw [Matrix.trace_fin_two,Complex.add_re,Complex.zero_re] at ht
  norm_num [trPair,axis,fromSeed,blochHiggs_explicit,Matrix.trace_fin_two,Matrix.mul_apply,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  linarith

theorem axis_unit : trPair axis.val axis.val = 1 := by
  rw [axis_pair]
  norm_num [axis,fromSeed,blochHiggs_explicit]

theorem source_pairing (b : Mode) (i : Fin 2) (K : Color) :
    sourceY (pairModel b).mode ((pairModel b).y i) (polarised b i) K =
      -6 * trPair axis.val K.val := by
  change sourceY b _ _ _ = _
  rw [sourceY,spin_eigen,spin_pairing,axis_pair]
  have ht := congrArg Complex.re (traceless K)
  rw [Matrix.trace_fin_two,Complex.add_re,Complex.zero_re] at ht
  fin_cases i <;> norm_num [Model.y,pairModel] <;> linarith

theorem pair_source (b : Mode) (i : Fin 2) :
    sourceY (pairModel b).mode ((pairModel b).y i) (polarised b i) axis = -6 := by
  rw [source_pairing,axis_unit,mul_one]

theorem spin_scale {F : DiracSpinor → DiracSpinor} (h : SpinLinear F)
    (c : ℂ) (X : IsoSpinor) : onSpin F (c • X) = c • onSpin F X := by
  funext i
  change F (c • X i) = c • F (X i)
  simpa only [zero_smul,add_zero] using h c 0 (X i) (X i)

theorem rotated_eigen (b : Mode) (i : Fin 2) (c : ℂ) :
    onSpin (massOp b) (c • polarised b i) = c • polarised b i := by
  rw [spin_scale (mass_linear b),spin_eigen]

theorem unit_inner {c : ℂ} (h : star c * c = 1) (X Y : IsoSpinor) :
    jrInner (c • X) (c • Y) = jrInner X Y := by
  rw [jrInner_smul,← jrInner_conj Y,jrInner_smul,star_mul',jrInner_conj,← mul_assoc,
    mul_eq_one_comm.mp h,one_mul]

theorem rotated_source (b : Mode) (i : Fin 2) {c : ℂ} (h : star c * c = 1) (K : Color) :
    sourceY (pairModel b).mode ((pairModel b).y i) (c • polarised b i) K =
      -6 * trPair axis.val K.val := by
  rw [← source_pairing b i,sourceY,sourceY,spin_scale (mass_linear _),isoAct_complex,unit_inner h]

theorem rotated_charge {c : ℂ} (h : star c * c = 1) (X : IsoSpinor) :
    charge (c • X) = charge X := by
  apply color_ext
  intro K
  rw [charge_pair,charge_pair,isoAct_complex,unit_inner h]

theorem rotated_density (b : Mode) (i : Fin 2) {c : ℂ} (h : star c * c = 1) :
    jrDensity (c • polarised b i) = 2 := by
  have he := unit_inner h (polarised b i) (polarised b i)
  rw [jrInner_self,jrInner_self,spin_density] at he
  exact Complex.ofReal_injective he

/-- At r = 0 the two Weyl contributions have opposite signs for a
β-eigenspinor, independently of the link. -/
theorem beta_bond_zero {X : IsoSpinor} (hx : onSpin betaSpin X = X)
    (a : Fin 3) (M : Mat2) : jrBond 0 a M X X = 0 := by
  have hm := (onSpin_comm betaSpin_linear M X).trans (congrArg (isoActSpinor M) hx)
  rw [jrBond,← onSpin_comm (hop_linear _ _ _),jrInner]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : (X j).2 = (X j).1 := congrArg Prod.fst (congrFun hx j)
  have h2 : (isoActSpinor M X j).2 = (isoActSpinor M X j).1 :=
    congrArg Prod.fst (congrFun hm j)
  change diracInner (X j) (hop 0 1 a (isoActSpinor M X j)) = 0
  have hn (Y Z : SeedPair) : pairInner Y (-Z) = -pairInner Y Z := by
    rw [← neg_one_smul ℂ Z,pairInner_smul_right,neg_one_mul]
  simp [diracInner,hop,h1,h2,hn,pairInner_smul_right]

theorem bond_zero (b : Mode) (i : Fin 2) (c : ℂ) (a : Fin 3) (M : Mat2) :
    jrBond 0 a M (c • polarised b i) (c • polarised b i) = 0 := by
  have h := rotated_eigen b i c
  cases b
  · exact SeedCore.V5.B1Restrict.axial_bond_zero h h 0 a M
  · exact beta_bond_zero h a M

end Acceleration
end SeedCore.V5.GrowthU
