import SeedCore.V5.YangMills.B1YMMoment
import SeedCore.V5.YangMills.B1YMHamiltonian
import SeedCore.V5.YangMills.B1YMElectricForce

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Związek więzu Gaussa z symetrią lokalną. Dla dowolnej krzywej
w przestrzeni fizycznej d⟨G,K⟩(X) = ω(X,Kᵖ), gdzie Kᵖ to generator
cechowania na pełnej przestrzeni fazowej. W szczególności nie jest tu
potrzebne równanie ruchu. Podstawienie równania Hamiltona i niezmienniczość
energii dają drugi, kanoniczny dowód zasady Noether. -/

theorem paired_path_rate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : X →L[ℝ] X →L[ℝ] ℝ) {p q : ℝ → X} {v w : X} {t : ℝ}
    (hp : HasDerivAt p v t) (hq : HasDerivAt q w t) :
    HasDerivAt (fun u => b (p u) (q u)) (b v (q t) + b (p t) w) t :=
  (b.hasFDerivAt.comp_hasDerivAt t hp).clm_apply hq

theorem bracket_transport {U : ℝ → Mat2} {t : ℝ} {A : Color}
    (hu : ∀ t, IsUnitaryMat (U t)) (hd : HasDerivAt U (linkSpeed (U t) A) t) (B : Color) :
    HasDerivAt (fun u => adj (hu u) B) (bracket (adj (hu t) B) A) t := by
  apply color_deriv_iff.mpr
  have he : HasDerivAt U (twist (-A) (U t)) t := by
    refine hd.congr_deriv ?_
    rw [twist,linkSpeed,Submodule.coe_neg,neg_mul,smul_neg,neg_smul]
  refine (outgoing_rate he B).congr_deriv ?_
  simp only [twistAdj,Submodule.coe_neg,neg_mul,mul_neg,neg_sub_neg,bracket,adj]

theorem bracket_right_rate {f : ℝ → Color} {t : ℝ} {v : Color}
    (hd : HasDerivAt f v t) (K : Color) :
    HasDerivAt (fun u => bracket K (f u)) (bracket K v) t := by
  apply color_deriv_iff.mpr
  have he := color_deriv_iff.mp hd
  exact ((he.const_mul K.val).sub (he.mul_const K.val)).const_smul Complex.I

theorem bracket_rate_split (A B K : Color) :
    bracket B A = bracket K A - bracket A (B - K) := by
  apply Subtype.ext
  simp only [Submodule.coe_sub,bracket,Matrix.mul_sub,Matrix.sub_mul,smul_sub]
  abel

theorem gauge_pair_skew (A B K : Color) :
    trPair A.val (bracket K B).val = -trPair B.val (bracket K A).val := by
  have he : (bracket A K).val = -(bracket K A).val := by
    simp only [bracket,← smul_neg,neg_sub]
  rw [← bracket_pair,he,trPair_comm _ B.val]
  simp only [trPair,Matrix.mul_neg,trace_neg,Complex.neg_re,neg_div]

theorem spin_observable_rate {ψ : ℝ → IsoSpinor} {v : IsoSpinor} {t : ℝ}
    (hd : HasDerivAt ψ v t) (K : Color) :
    HasDerivAt (fun u => (jrInner (ψ u) (isoActSpinor K.val (ψ u))).re)
      (2 * (jrInner v (isoActSpinor K.val (ψ t))).re) t := by
  have he : HasDerivAt (fun u => isoActSpinor K.val (ψ u)) (isoActSpinor K.val v) t :=
    (isoTensor K.val).hasFDerivAt.comp_hasDerivAt t hd
  refine (paired_path_rate jrReal hd he).congr_deriv ?_
  change (jrInner v (isoActSpinor K.val (ψ t))).re +
    (jrInner (ψ t) (isoActSpinor K.val v)).re = _
  rw [two_mul,jrInner_adj K.val (ψ t),herm,← jrInner_conj v,Complex.star_def,Complex.conj_re]

variable {n : Fin 3 → ℕ}

theorem gauge_metric_skew (p q : Mom n) (K : Scalar n) :
    metric p (gaugeMomentumRate K q) = -metric q (gaugeMomentumRate K p) := by
  simp only [metric_apply,momentumForm,gaugeMomentumRate]
  rw [neg_add,← Finset.sum_neg_distrib,← Finset.sum_neg_distrib]
  refine congrArg₂ (fun x y : ℝ => x+y) ?_ ?_
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => gauge_pair_skew _ _ _
  · exact Finset.sum_congr rfl fun _ _ => gauge_pair_skew _ _ _

theorem field_observable_rate {ψ : ℝ → DoubletField n} {v : DoubletField n} {t : ℝ}
    (hd : HasDerivAt ψ v t) (K : Scalar n) :
    HasDerivAt (fun u => ∑ x, (jrInner (ψ u x) (isoActSpinor (K x).val (ψ u x))).re)
      (spinArea v (Complex.I • spinAction K (ψ t))) t := by
  simp only [spinArea_apply,Pi.smul_apply,spinAction,jrInner_smul,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Finset.mul_sum]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    spin_observable_rate (hasDerivAt_pi.mp hd x) (K x)

variable [∀ a, NeZero (n a)]

theorem gauge_orbit_rate {z : ℝ → Phase n} {X : Variation n} {t : ℝ}
    (hu : ∀ u, Physical (z u)) (hd : HasDerivAt z (velocity (z t) X) t) (K : Scalar n) :
    HasDerivAt (fun u => orbitMom (z u).1 (hu u).unitary K)
      (gaugeMomentumRate K X.1 - frameBracket X.1 (orbitMom (z t).1 (hu t).unitary K)) t := by
  rw [velocity_apply] at hd
  have hw := ((derivative_prod_iff _ _ _).mp hd).1
  obtain ⟨hl,hr⟩ := (derivative_prod_iff _ _ _).mp hw
  have hφ := ((derivative_prod_iff _ _ _).mp hr).1
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => ?_
    have he := bracket_transport (fun u => (hu u).unitary a x)
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hl a) x) (K (after a x))
    exact (he.sub_const (K x)).congr_deriv (bracket_rate_split _ _ _)
  · refine hasDerivAt_pi.mpr fun x => ?_
    refine (bracket_right_rate (hasDerivAt_pi.mp hφ x) (K x)).congr_deriv ?_
    exact (sub_zero _).symm

/-- Różniczka każdej lokalnej składowej momentu, także poza rozwiązaniami. -/
theorem momentum_map_rate {z : ℝ → Phase n} {X : Variation n} {t : ℝ}
    (hu : ∀ u, Physical (z u)) (hd : HasDerivAt z (velocity (z t) X) t) (K : Scalar n) :
    HasDerivAt (fun u => testGauss (z u) K) (omega (z t) X (gaugeGenerator (hu t) K)) t := by
  have ho := gauge_orbit_rate hu hd K
  rw [velocity_apply] at hd
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  have hψ := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hw).2).2
  have hh (u : ℝ) := flux_pair (z u).1 (z u).2 (hu u).unitary K
  simp only [testGauss_eq,hh]
  refine ((paired_path_rate (metric (n := n)) hp ho).neg.add
    (field_observable_rate hψ K)).congr_deriv ?_
  let M := orbitMom (z t).1 (hu t).unitary K
  change -(metric X.2.2 M + metric (z t).2
    (gaugeMomentumRate K X.1 - frameBracket X.1 M)) +
    spinArea X.2.1 (Complex.I • spinAction K (z t).1.2.2) = _
  rw [map_sub,gauge_metric_skew (z t).2 X.1 K]
  simp only [omega,gaugeGenerator,M]
  ring

theorem HamiltonEquation.gauge_work {c : Couplings} {s : Phase n} {X : Variation n}
    (he : HamiltonEquation c s X) (hu : Physical s) (K : Scalar n) :
    omega s X (gaugeGenerator hu K) = 0 := by
  obtain ⟨g,_,hg,hd⟩ := gauge_generator_path hu K
  have h := he _ (fun t => gauge (g t) s) hg (fun t => hu.gauge (g t)) hd
  have hc : (fun t => hamiltonian c (gauge (g t) s)) = fun _ => hamiltonian c s :=
    funext fun t => hamiltonian_gauge c (g t) s
  rw [hc] at h
  exact h.unique (hasDerivAt_const _ _)

theorem hamilton_gauss_rate {c : Couplings} {z : ℝ → Phase n} {X : Variation n} {t : ℝ}
    (hu : ∀ u, Physical (z u)) (hd : HasDerivAt z (velocity (z t) X) t)
    (he : HamiltonEquation c (z t) X) (K : Scalar n) :
    HasDerivAt (fun u => testGauss (z u) K) 0 t :=
  (momentum_map_rate hu hd K).congr_deriv (he.gauge_work (hu t) K)

end SeedCore.V5.B1YM
