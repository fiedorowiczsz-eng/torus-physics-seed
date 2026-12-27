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

open SeedCore.V5.B1Restrict (linkPair sum_diff_by_parts)

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def electricPair (d : Model ι) (s : World n ι) (h : Sites n → ℝ) :=
  -(∑ x, h x * gaussR d s x)

def gradientR (h : Sites n → ℝ) : LinkArray n := fun a x => h (after a x) - h x

def localPhase (q : ℝ) (h : Sites n → ℝ) (X : DoubletField n) : DoubletField n :=
  fun x => (Complex.I * (↑(q * h x) : ℂ)) • X x

def realAxis (d : Model ι) (s : World n ι) (h : Sites n → ℝ) : Dir n ι :=
  (0,(gradientR h,0),fun i => localPhase (d.Q i) h (s.1.2.2 i))

theorem gradient_pair (E : LinkArray n) (h : Sites n → ℝ) :
    -(∑ x, h x * divergence E x) = linkPair (gradientR h) E := by
  simp only [divergence,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_diff_by_parts,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [← neg_mul,neg_sub,gradientR]

theorem electricPair_split (d : Model ι) (s : World n ι) (h : Sites n → ℝ) :
    electricPair d s h = linkPair (gradientR h) s.2.2 +
      d.weight * ∑ i, ∑ x, d.Q i * h x * jrDensity (s.1.2.2 i x) := by
  rw [electricPair,← gradient_pair,Finset.sum_comm (f := fun i x =>
    d.Q i * h x * jrDensity (s.1.2.2 i x)),Finset.mul_sum,← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [gaussR,mul_sub,neg_sub,sub_eq_neg_add]
  have hh : ∑ i, d.Q i * h x * jrDensity (s.1.2.2 i x) =
      h x * ∑ i, d.Q i * jrDensity (s.1.2.2 i x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh]
  ring

omit [∀ a, NeZero (n a)] in
theorem electric_rate {z : ℝ → LinkArray n} {V : LinkArray n} {t : ℝ}
    (hd : HasDerivAt z V t) (v : LinkArray n) :
    HasDerivAt (fun u => linkPair v (z u)) (linkPair v V) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd a) x).const_mul (v a x)

theorem density_velocity {ψ : ℝ → IsoSpinor} {v : IsoSpinor} {t : ℝ}
    (hd : HasDerivAt ψ v t) : HasDerivAt (fun u => jrDensity (ψ u))
      (2 * (jrInner v (ψ t)).re) t := by
  have hh := paired_path_rate jrReal hd hd
  have he (u : ℝ) : jrReal (ψ u) (ψ u) = jrDensity (ψ u) := by
    change (jrInner (ψ u) (ψ u)).re = _
    rw [jrInner_self,Complex.ofReal_re]
  simp only [he] at hh
  refine hh.congr_deriv ?_
  change (jrInner v (ψ t)).re + (jrInner (ψ t) v).re = _
  rw [two_mul,← jrInner_conj v,Complex.star_def,Complex.conj_re]

omit [∀ a, NeZero (n a)] in
theorem density_weighted {ψ : ℝ → DoubletField n} {v : DoubletField n} {t : ℝ}
    (hd : HasDerivAt ψ v t) (q : ℝ) (h : Sites n → ℝ) :
    HasDerivAt (fun u => ∑ x, q * h x * jrDensity (ψ u x))
      (spinArea v (localPhase q h (ψ t))) t := by
  simp only [spinArea_apply,localPhase,jrInner_smul,Complex.mul_im,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,Finset.mul_sum]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_
  exact ((density_velocity (hasDerivAt_pi.mp hd x)).const_mul (q * h x)).congr_deriv (by ring)

theorem real_moment (d : Model ι) {z : ℝ → World n ι} {X : Dir n ι} {t : ℝ}
    (hd : HasDerivAt z (embedDir (z t) X) t) (h : Sites n → ℝ) :
    HasDerivAt (fun u => electricPair d (z u) h)
      (form d (z t) X (realAxis d (z t) h)) t := by
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  have he := ((derivative_prod_iff _ _ _).mp hp).2
  have hψ := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hw).2).2
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    density_weighted (hasDerivAt_pi.mp hψ i) (d.Q i) h
  simp only [electricPair_split]
  refine ((electric_rate he (gradientR h)).add (hs.const_mul d.weight)).congr_deriv ?_
  have hzero (A : LinkArray n) : linkPair 0 A = 0 := by simp [linkPair]
  simp [form,realAxis,embedDir,hzero,frameBracket_zero]

end SeedCore.V5.Product
