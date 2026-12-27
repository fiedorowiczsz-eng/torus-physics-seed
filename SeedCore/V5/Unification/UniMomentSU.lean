import SeedCore.V5.Unification.UniHamilton
import SeedCore.V5.YangMills.B1YMMomentumMap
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
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

open SeedCore.V5.B1Restrict (linkPair)

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def colourPair (d : Model ι) (s : World n ι) (K : Scalar n) :=
  ∑ x, trPair (gaussSU d s x) (K x).val

def colourBosons (s : World n ι) : Phase n := (bare s.1,s.2.1)

def suAxis {s : World n ι} (h : valid s) (K : Scalar n) : Dir n ι :=
  ((orbitMom (bare s.1) (fun a x => adjoint_unitary (h a x)) K,
     gaugeMomentumRate K s.2.1),0,fun i => Complex.I • spinAction K (s.1.2.2 i))

theorem colourPair_split (d : Model ι) (s : World n ι) (K : Scalar n) :
    colourPair d s K = testGauss (colourBosons s) K +
      d.weight * ∑ i, ∑ x, (jrInner (s.1.2.2 i x)
        (isoActSpinor (K x).val (s.1.2.2 i x))).re := by
  have hh : testGauss (colourBosons s) K =
      ∑ x, trPair (SeedCore.V5.B1YM.flux (bare s.1) s.2.1 x) (K x).val := by
    rw [testGauss_eq]
    simp [colourBosons,bare,jrInner,diracInner,pairInner]
  rw [hh,Finset.sum_comm (f := fun i x => (jrInner (s.1.2.2 i x)
    (isoActSpinor (K x).val (s.1.2.2 i x))).re),Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [gaussSU,trPair_sub_left,trPair_smul_left,trPair_sum,charge_pair,
    Finset.sum_neg_distrib,mul_neg,sub_neg_eq_add,SeedCore.V5.B1YM.flux,bare]

omit [∀ a, NeZero (n a)] in
theorem bosons_rate {z : ℝ → World n ι} {X : Dir n ι} {t : ℝ}
    (hd : HasDerivAt z (embedDir (z t) X) t) :
    HasDerivAt (fun u => colourBosons (z u))
      (velocity (colourBosons (z t)) (X.1.1,0,X.1.2)) t := by
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  have hf := ((derivative_prod_iff _ _ _).mp hw).1
  obtain ⟨hl,hφ⟩ := (derivative_prod_iff _ _ _).mp hf
  rw [velocity_apply]
  exact (hl.prodMk (hφ.prodMk (hasDerivAt_const t (0 : DoubletField n)))).prodMk
    ((derivative_prod_iff _ _ _).mp hp).1

theorem su_moment (d : Model ι) {z : ℝ → World n ι} {X : Dir n ι} {t : ℝ}
    (hu : ∀ u, valid (z u)) (hd : HasDerivAt z (embedDir (z t) X) t) (K : Scalar n) :
    HasDerivAt (fun u => colourPair d (z u) K)
      (form d (z t) X (suAxis (hu t) K)) t := by
  have hb := momentum_map_rate (z := fun u => colourBosons (z u))
    (X := (X.1.1,0,X.1.2)) (fun u => hu u) (bosons_rate hd) K
  have hw := ((derivative_prod_iff _ _ _).mp hd).1
  have hψ := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hw).2).2
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    field_observable_rate (hasDerivAt_pi.mp hψ i) K
  simp only [colourPair_split]
  refine (hb.add (hs.const_mul d.weight)).congr_deriv ?_
  have hzero (A : LinkArray n) : linkPair 0 A = 0 := by simp [linkPair]
  have hψ₀ (v : DoubletField n) : spinArea 0 v = 0 := by rw [spinArea_skew,map_zero,neg_zero]
  simp only [omega,gaugeGenerator,colourBosons,form,suAxis,Prod.fst_zero,Prod.snd_zero,
    hzero,hψ₀,add_zero,sub_zero,embedDir]

end SeedCore.V5.Product
