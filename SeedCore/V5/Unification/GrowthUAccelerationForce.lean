import SeedCore.V5.Unification.GrowthUCharged
import SeedCore.V5.Unification.GrowthUVacuum

/-!
For the polarised doublet the hopping energy vanishes as a function
of all the links, including variations away from unitarity. The exact
difference of the two potentials is a linear functional of Φ. Its
negative gradient is therefore a constant Higgs acceleration.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def withPair (b : Mode) (c : ℂ) (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    Config n (Fin 2) := ((U,Φ),A,fun i _ => c • polarised b i)

def projection (Φ : Scalar n) : ℝ := ∑ x, trPair axis.val (Φ x).val

def acceleration (n : Fin 3 → ℕ) : Mom n := (0,fun _ => (24 : ℝ) • axis)

omit [∀ a, NeZero (n a)] in
theorem projection_add (Φ Y : Scalar n) (r : ℝ) :
    projection (Φ + r • Y) = projection Φ + r * projection Y := by
  simp only [projection,Pi.add_apply,Pi.smul_apply,Submodule.coe_add,Submodule.coe_smul,
    trPair_add,trPair_smul,Finset.sum_add_distrib,← Finset.mul_sum]

omit [∀ a, NeZero (n a)] in
theorem acceleration_pair (p : Mom n) : metric (acceleration n) p = 24 * projection p.2 := by
  have hz (K : Color) : trPair 0 K.val = 0 := by simp [trPair]
  simp only [metric_apply,momentumForm,acceleration,projection,Pi.zero_apply,
    Submodule.coe_zero,hz,Finset.sum_const_zero,zero_add,Submodule.coe_smul,
    trPair_smul_left,← Finset.mul_sum]

theorem hopping_energy_zero (b : Mode) (i : Fin 2) (c : ℂ) (V : Links n) :
    matter {(pairModel b).c with gY := 0} (V,0,fun _ => c • polarised b i) = 0 := by
  have hz (X : IsoSpinor) : jrInner X 0 = 0 := by
    rw [← jrInner_conj,vacuum_inner,star_zero]
  change jrEnergy 0 0 0 V (asMatrices 0) (fun _ => c • polarised b i) = 0
  rw [jrEnergy_decomp]
  simp [onsite,bondAt,bond_zero,hz]

theorem charged_term (b : Mode) {c : ℂ} (h : star c * c = 1) (U : Links n)
    (Φ : Scalar n) (A : LinkArray n) (i : Fin 2) :
    matterTerm (pairModel b) (withPair b c U Φ A) i = -6 * projection Φ := by
  rw [term_eq]
  simp only [withPair,compactTerm,hopping_energy_zero,zero_add,rotated_source b i h,
    projection,← Finset.mul_sum]

theorem charged_potential (b : Mode) {c : ℂ} (h : star c * c = 1) (U : Links n)
    (Φ : Scalar n) (A : LinkArray n) :
    vEnergy (pairModel b) (withPair b c U Φ A) =
      vEnergy (pairModel b) ((U,Φ),A,0) - 24 * projection Φ := by
  rw [empty_potential,vEnergy,Fin.sum_univ_two,charged_term b h,charged_term b h]
  change bosonic (pairModel b).c (U,Φ,0) + 2 * (-6 * projection Φ + -6 * projection Φ) = _
  ring

private theorem load_curve (b : Mode) {c : ℂ} (h : star c * c = 1) (U : Links n)
    (Φ : Scalar n) (A : LinkArray n) (p : Mom n) (r : ℝ) :
    vEnergy (pairModel b) (withPair b c U Φ A + r • push (withPair b c U Φ A) p) =
      vEnergy (pairModel b) (((U,Φ),A,0) + r • push ((U,Φ),A,0) p) -
        24 * projection Φ - r * metric (acceleration n) p := by
  let V := U + r • (fun a x => linkSpeed (U a x) (p.1 a x))
  have hh (X : Fin 2 → DoubletField n) :
      (((U,Φ),A,X) : Config n (Fin 2)) + r • push ((U,Φ),A,X) p = ((V,Φ+r • p.2),A,X) := by
    apply Prod.ext
    · rfl
    · change (A,X) + r • (0 : LinkArray n × (Fin 2 → DoubletField n)) = (A,X)
      rw [smul_zero,add_zero]
  have hv := charged_potential b h V (Φ+r • p.2) A
  unfold withPair at hv ⊢
  rw [hh,hh,hv,projection_add,acceleration_pair]
  ring

private theorem force_direction (d : Model (Fin 2)) (w : Config n (Fin 2)) (p : Mom n) :
    HasDerivAt (fun r : ℝ => vEnergy d (w + r • push w p)) (-(metric (forceU d w) p)) 0 := by
  have hw : HasDerivAt (fun r : ℝ => w + r • push w p) (push w p) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add w).congr_deriv (one_smul ℝ _)
  have hd := (((vEnergy_C1 d).differentiable one_ne_zero
    (w + (0 : ℝ) • push w p)).hasFDerivAt.comp_hasDerivAt 0 hw)
  simp only [Function.comp_def,zero_smul,add_zero] at hd
  refine hd.congr_deriv ?_
  rw [forceU_pair]
  exact (neg_neg _).symm

theorem charged_force (b : Mode) {c : ℂ} (h : star c * c = 1) (U : Links n)
    (Φ : Scalar n) (A : LinkArray n) :
    forceU (pairModel b) (withPair b c U Φ A) =
      force (pairModel b).c (U,Φ,0) + acceleration n := by
  rw [← empty_force (pairModel b) U Φ A]
  apply metric_ext
  intro p
  have hw := force_direction (pairModel b) (withPair b c U Φ A) p
  rw [funext (load_curve b h U Φ A p)] at hw
  have hv := (force_direction (pairModel b) ((U,Φ),A,0) p).sub_const (24 * projection Φ)
  have he := hw.unique (hv.sub ((hasDerivAt_id' (0 : ℝ)).mul_const (metric (acceleration n) p)))
  change -(metric _ p) = -(metric _ p) - 1 * metric (acceleration n) p at he
  rw [map_add,_root_.add_apply]
  linarith

theorem flat_force (b : Mode) {c : ℂ} (h : star c * c = 1) (q : ℝ) :
    forceU (pairModel b) (withPair b c (fun _ _ => 1) (fun _ => q • axis) (0 : LinkArray n)) =
      acceleration n := by
  rw [charged_force b h]
  have hz : force (pairModel b).c (Homogeneous.state n axis q 0).1 = 0 := by
    refine Prod.ext (Homogeneous.electric (pairModel b).c axis q 0) ?_
    have hs := Homogeneous.scalar (n := n) (pairModel b).c axis q 0
    simp only [Homogeneous.acceleration,show (pairModel b).c.lam = 0 from rfl,
      mul_zero,zero_mul,neg_zero,zero_smul] at hs
    exact hs
  exact (congrArg (· + acceleration n) hz).trans (zero_add _)

end Acceleration
end SeedCore.V5.GrowthU
