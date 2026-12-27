import SeedCore.V5.Sector.CPTestReverse
import SeedCore.V5.Sector.CPTestLattice

/-!
# Kinematyka inwersji całej nieabelowej kraty

Przy σ²=1 łącza zmieniają orientację, pędy podlegają transportowi do
drugiego końca, a Higgs i jego pęd mają tę samą wewnętrzną parzystość σ.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius

namespace YMParity

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def links (U : Links n) : Links n := fun a x => (U a (mirror a x))ᴴ

def cfg (σ : ℝ) (w : Fields n) : Fields n :=
  (links w.1,fun x => σ • w.2.1 (paritySite x),fun x => beta (w.2.2 (paritySite x)))

def mom (σ : ℝ) (w : Fields n) (hw : GroupFields w) (p : Mom n) : Mom n :=
  (fun a x => backward (adjoint_unitary (hw a (mirror a x))) (p.1 a (mirror a x)),
    fun x => σ • p.2 (paritySite x))

theorem cfg_group (σ : ℝ) {w : Fields n} (hw : GroupFields w) : GroupFields (cfg σ w) :=
  fun a x => su2_dagger (hw a (mirror a x))

theorem cfg_twice {σ : ℝ} (hσ : σ*σ = 1) (w : Fields n) : cfg σ (cfg σ w) = w := by
  have hl : links (links w.1) = w.1 := by
    funext a x
    simp only [links,mirror_twice,conjTranspose_conjTranspose]
  simp only [cfg,hl,paritySite_involutive,smul_smul,hσ,one_smul,beta_twice]

theorem mom_twice {σ : ℝ} (hσ : σ*σ = 1) (w : Fields n) (hw : GroupFields w) (p : Mom n) :
    mom σ (cfg σ w) (cfg_group σ hw) (mom σ w hw p) = p := by
  apply Prod.ext
  · funext a x
    apply Subtype.ext
    have hu := adjoint_unitary (hw a x)
    simp only [mom,cfg,links,backward_val,mirror_twice,conjTranspose_conjTranspose,
      Matrix.mul_neg,Matrix.neg_mul,neg_neg]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu.2,Matrix.one_mul,Matrix.mul_assoc,hu.2,
      Matrix.mul_one]
  · funext x
    simp only [mom,paritySite_involutive,smul_smul,hσ,one_smul]

theorem mom_surj {σ : ℝ} (hσ : σ*σ = 1) (w : Fields n) (hw : GroupFields w) :
    Function.Surjective (mom σ w hw) := by
  intro p
  refine ⟨mom σ (cfg σ w) (cfg_group σ hw) p,?_⟩
  have hh := mom_twice hσ (cfg σ w) (cfg_group σ hw) p
  have ht : ∀ (v : Fields n) (hv : GroupFields v), v = w → mom σ v hv = mom σ w hw := by
    rintro _ _ rfl
    rfl
  rw [ht _ _ (cfg_twice hσ w)] at hh
  exact hh

def sites (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Sites n ≃ Sites n where
  toFun := paritySite
  invFun := paritySite
  left_inv := paritySite_involutive
  right_inv := paritySite_involutive

def edges (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (a : Fin 3) : Sites n ≃ Sites n where
  toFun := mirror a
  invFun := mirror a
  left_inv := mirror_twice a
  right_inv := mirror_twice a

theorem scalar_iso {σ : ℝ} (hσ : σ*σ = 1) (p q : Mat2) :
    trPair (σ • p) (σ • q) = trPair p q := by
  rw [trPair_smul_left,trPair_smul,← mul_assoc,hσ,one_mul]

theorem mom_metric {σ : ℝ} (hσ : σ*σ = 1) (w : Fields n) (hw : GroupFields w) (p q : Mom n) :
    metric (mom σ w hw p) (mom σ w hw q) = metric p q := by
  simp only [metric_apply,momentumForm,mom,backward_pair,Submodule.coe_smul,scalar_iso hσ]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) ?_
  · exact Equiv.sum_comp (edges n a) (fun x => trPair (p.1 a x).val (q.1 a x).val)
  · exact Equiv.sum_comp (sites n) (fun x => trPair (p.2 x).val (q.2 x).val)

theorem cfg_deriv (σ : ℝ) {w : ℝ → Fields n} {v : Fields n} {t : ℝ}
    (h : HasDerivAt w v t) : HasDerivAt (fun s => cfg σ (w s)) (cfg σ v) t := by
  obtain ⟨hu,hr⟩ := (derivative_prod_iff _ _ _).mp h
  obtain ⟨hp,hs⟩ := (derivative_prod_iff _ _ _).mp hr
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,(derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩⟩
  · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) (mirror a x)).star
  · exact hasDerivAt_pi.mpr fun x => (hasDerivAt_pi.mp hp (paritySite x)).const_smul σ
  · exact hasDerivAt_pi.mpr fun x =>
      (spinMap betaSpin_linear).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hs (paritySite x))

def pull {σ : ℝ} (hσ : σ*σ = 1) : Pull n where
  fields := cfg σ
  moment := mom σ
  group := cfg_group σ
  onto := mom_surj hσ
  iso := mom_metric hσ
  config := by
    intro w hw p
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    funext a x
    exact backward_speed (adjoint_unitary (hw a (mirror a x))) (p.1 a (mirror a x))
  deriv := cfg_deriv σ
  rate := by
    intro w p v t hw hu hp
    obtain ⟨he,hπ⟩ := (derivative_prod_iff _ _ _).mp hp
    refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
    · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
        backward_rate (fun s => adjoint_unitary (hw s a (mirror a x))) (hu a (mirror a x))
          (hasDerivAt_pi.mp (hasDerivAt_pi.mp he a) (mirror a x))
    · exact hasDerivAt_pi.mpr fun x => (hasDerivAt_pi.mp hπ (paritySite x)).const_smul σ

theorem twice {σ : ℝ} (hσ : σ*σ = 1) (s : Phase n) (hs : Physical s) :
    (pull hσ).act ((pull hσ).act s hs) ((pull hσ).physical hs) = s :=
  Prod.ext (cfg_twice hσ s.1) (mom_twice hσ s.1 hs s.2)

end YMParity
end SeedCore.V5.CPTest
