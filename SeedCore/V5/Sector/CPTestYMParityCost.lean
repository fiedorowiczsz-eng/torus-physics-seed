import SeedCore.V5.Sector.CPTestYMParity

/-!
# Energia i prędkość JR pod inwersją

Parzystość zachowuje działanie każdej odwróconej ściany po cyklicznym
przestawieniu macierzy. Gdy gY ≠ 0, chiralne sprzężenie wymaga σ = −1,
czyli zmiany znaku Higgsa. Przy gY = 0 wolno zachować Higgsa (σ = 1).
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

def faces (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (a b : Fin 3) : Sites n ≃ Sites n :=
  (edges n b).trans (translation (n := n) a).symm

theorem plaquette_eq (U : Links n) (a b : Fin 3) (x : Sites n) :
    wilsonPlaquetteAction (links U) a b x = wilsonPlaquetteAction U a b (faces n a b x) := by
  have hf : faces n a b x = before a (before b (paritySite x)) := rfl
  have ha : after b (before a (before b (paritySite x))) = before a (paritySite x) := by
    rw [← before_comm a b,after_before]
  simp only [wilsonPlaquetteAction,wilsonActionMat,plaquette,links,mirror,hf,ha,after_before,
    paritySite_after,conjTranspose_conjTranspose,before_comm a b]
  have hc (A B C D : Mat2) : trace (A*B*C*D) = trace (C*D*A*B) := by
    rw [Matrix.mul_assoc (A*B),Matrix.mul_assoc (C*D),trace_mul_comm]
  rw [hc]

theorem covDiff_eq (σ : ℝ) (w : Fields n) (hw : GroupFields w) (a : Fin 3) (x : Sites n) :
    covariantDiff (cfg σ w).1 (cfg σ w).2.1 a x =
      (-σ) • ((w.1 a (mirror a x))ᴴ * covariantDiff w.1 w.2.1 a (mirror a x) *
        (w.1 a (mirror a x))ᴴᴴ) := by
  have hu := (hw a (mirror a x)).1
  have hy : after a (mirror a x) = paritySite x := after_before _ _
  have hx : paritySite (after a x) = mirror a x := paritySite_after _ _
  simp only [cfg,covariantDiff,links,hx,hy,Submodule.coe_smul,conjTranspose_conjTranspose,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul]
  let V := w.1 a (mirror a x)
  have he (M : Mat2) : Vᴴ * (V * M * Vᴴ) * V = M := by
    change Vᴴ * V = 1 at hu
    rw [← Matrix.mul_assoc Vᴴ (V * M) Vᴴ,← Matrix.mul_assoc Vᴴ V M,hu,Matrix.one_mul,
      Matrix.mul_assoc,hu,Matrix.mul_one]
  rw [he,neg_smul,smul_sub]
  abel

theorem spatial_eq {σ : ℝ} (hσ : σ*σ = 1) (w : Fields n) (hw : GroupFields w) :
    spatial (cfg σ w).1 (cfg σ w).2.1 = spatial w.1 w.2.1 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (-σ)*(-σ) = 1 := (neg_mul_neg σ σ).trans hσ
  have hu (x) := isUnitaryMat_conjTranspose (adjoint_unitary (hw a (mirror a x)))
  have ht (x : Sites n) := trPair_conjugate (hu x)
  simp only [covDiff_eq σ w hw,conjTranspose_smul,star_trivial,scalar_iso h,
    conjugate_dagger,ht]
  exact Equiv.sum_comp (edges n a) (fun x =>
    trPair (covariantDiff w.1 w.2.1 a x)ᴴ (covariantDiff w.1 w.2.1 a x) / 2)

theorem beta_sum (F : Fin 3 → IsoSpinor) : beta (∑ a, F a) = ∑ a, beta (F a) :=
  map_sum (spinMap betaSpin_linear) F Finset.univ

theorem dirac_eq (σ : ℝ) (c : Couplings) (hg : c.gY * σ = -c.gY) (w : Fields n) (x : Sites n) :
    dirac c (cfg σ w) x = beta (dirac c w (paritySite x)) := by
  simp only [dirac, cfg, jrDiracH_hopping, asMatrices, links, beta_onsite _ _ _ _ hg,
    beta_add,beta_smul,beta_sum,beta_act,beta_hop,neg_neg,mirror_before,
    conjTranspose_conjTranspose,paritySite_before,paritySite_after]
  simp only [mirror]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem potential_eq {σ : ℝ} (hσ : σ*σ = 1) (c : Couplings) (hg : c.gY * σ = -c.gY)
    (w : Fields n) (hw : GroupFields w) : potential c (cfg σ w) = potential c w := by
  have hl : wilson (cfg σ w).1 = wilson w.1 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cfg,plaquette_eq]
    exact Equiv.sum_comp (faces n a (a+1)) (fun x => wilsonPlaquetteAction w.1 a (a+1) x / 2)
  have hq : quartic c (cfg σ w).2.1 = quartic c w.2.1 := by
    simp only [quartic,cfg,Submodule.coe_smul,scalar_iso hσ]
    exact Equiv.sum_comp (sites n)
      (fun x => c.lam * (trPair (w.2.1 x).val (w.2.1 x).val - c.v ^ 2) ^ 2)
  have hm : matter c (cfg σ w) = matter c w := by
    change (∑ x, (jrInner (beta (w.2.2 (paritySite x))) (dirac c (cfg σ w) x)).re) = _
    simp only [dirac_eq σ c hg,beta_inner]
    exact Equiv.sum_comp (sites n) (fun x => (jrInner (w.2.2 x) (dirac c w x)).re)
  rw [potential,bosonic,hl,spatial_eq hσ w hw,hq,hm]
  rfl

theorem preserves {σ : ℝ} (hσ : σ*σ = 1) (c : Couplings) (hg : c.gY * σ = -c.gY)
    {W : Links n → ℝ} (hW : ∀ U, (∀ a x, IsSU2Mat (U a x)) → W (links U) = W U) :
    (pull hσ).Preserves c W := by
  constructor
  · intro w hw
    exact congrArg₂ (· + ·) (potential_eq hσ c hg w hw) (hW _ hw)
  · intro w hw p
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · funext a x
      exact backward_speed (adjoint_unitary (hw a (mirror a x))) (p.1 a (mirror a x))
    · funext x
      exact congrArg ((-Complex.I) • ·) (dirac_eq σ c hg w x)

end YMParity
end SeedCore.V5.CPTest
