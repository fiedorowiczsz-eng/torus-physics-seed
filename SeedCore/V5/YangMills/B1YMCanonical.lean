import SeedCore.V5.YangMills.B1YMVariation
import SeedCore.V5.YangMills.B1YMJR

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

/-! Postać kanoniczna w trywializacji U' = −i A U.
Człon od nawiasu ramy wynika z zależności kierunku łącza od U.
Dla spinorów używamy 2 Im ⟨v,w⟩. Poniżej sprawdzamy znaki, czynnik 2,
antysymetrię i niezdegenerowanie oraz wzór z formy Liouville'a. -/

variable {n : Fin 3 → ℕ}

def spinArea (v : DoubletField n) : DoubletField n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => 2 * ∑ x, jrReal (Complex.I • v x) (w x)
      map_add' := by
        intro u w
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c w
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }

theorem spinArea_apply (v w : DoubletField n) :
    spinArea v w = 2 * ∑ x, (jrInner (v x) (w x)).im := by
  change 2 * ∑ x, (jrInner (Complex.I • v x) (w x)).re = _
  refine congrArg (fun r : ℝ => 2*r) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← jrInner_conj,jrInner_smul,← jrInner_conj (v x)]
  simp

theorem spinArea_skew (v w : DoubletField n) : spinArea v w = -spinArea w v := by
  rw [spinArea_apply,spinArea_apply,← mul_neg,← Finset.sum_neg_distrib]
  refine congrArg (fun r : ℝ => 2*r) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← jrInner_conj,Complex.star_def,Complex.conj_im]

theorem spinArea_positive (v : DoubletField n) :
    spinArea v (Complex.I • v) = 2 * number v := by
  simp [spinArea_apply, number, jrInner_smul, jrInner_self]

theorem spinArea_ext {v w : DoubletField n} (h : ∀ u, spinArea v u = spinArea w u) :
    v = w := by
  let u := Complex.I • (v-w)
  have he : spinArea (v-w) u = 0 := by
    rw [spinArea_skew,map_sub,spinArea_skew u v,spinArea_skew u w,h,sub_self,neg_zero]
  have hz : number (v-w) = 0 := by
    rw [show u = Complex.I • (v-w) from rfl,spinArea_positive] at he
    linarith
  have hn := number_bound (v-w)
  rw [hz,Real.sqrt_zero] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

def frameBracket (p q : Mom n) : Mom n :=
  ((fun a x => bracket (p.1 a x) (q.1 a x)),0)

theorem frameBracket_skew (p q : Mom n) : frameBracket p q = -frameBracket q p := by
  apply Prod.ext
  · funext a x
    apply Subtype.ext
    simp only [frameBracket, Prod.fst_neg, Pi.neg_apply,Submodule.coe_neg,bracket,
      ← smul_neg,neg_sub]
  · simp [frameBracket]

theorem frameBracket_zero (p : Mom n) : frameBracket p 0 = 0 := by
  refine Prod.ext ?_ rfl
  funext a x
  apply Subtype.ext
  simp [frameBracket,bracket]

theorem frameBracket_add (p q r : Mom n) :
    frameBracket p (q+r) = frameBracket p q + frameBracket p r := by
  apply Prod.ext
  · funext a x
    apply Subtype.ext
    simp only [frameBracket,Prod.fst_add,Pi.add_apply,Submodule.coe_add,bracket,
      Matrix.mul_add,Matrix.add_mul,smul_sub,smul_add]
    abel
  · simp [frameBracket]

theorem frameBracket_smul (p q : Mom n) (c : ℝ) :
    frameBracket p (c • q) = c • frameBracket p q := by
  apply Prod.ext
  · funext a x
    apply Subtype.ext
    simp only [frameBracket,Prod.smul_fst,Pi.smul_apply,Submodule.coe_smul,bracket,
      Matrix.mul_smul,Matrix.smul_mul,← smul_sub,smul_comm c]
  · simp [frameBracket]

theorem frameBracket_kinetic (p q : Mom n) : metric p (frameBracket p q) = 0 := by
  rw [metric_apply,momentumForm]
  have he (A B : Color) : trPair A.val (bracket A B).val = 0 := by
    rw [← bracket_pair]
    simp [bracket,trPair]
  simp only [frameBracket,he,Finset.sum_const_zero,zero_add]
  simp [trPair]

/-- Parametryzacja kanonicznej formy symplektycznej na wektorach
opisanych w algebrze, z czynnikiem 2 w części zespolonej. -/
def omega (s : Phase n) (X Y : Variation n) : ℝ :=
  metric X.1 Y.2.2 - metric X.2.2 Y.1 + metric s.2 (frameBracket X.1 Y.1) +
    spinArea X.2.1 Y.2.1

theorem omega_skew (s : Phase n) (X Y : Variation n) : omega s X Y = -omega s Y X := by
  rw [omega,omega,metric_comm X.1,metric_comm X.2.2,frameBracket_skew,map_neg,
    spinArea_skew X.2.1]
  ring

theorem omega_add (s : Phase n) (X Y Z : Variation n) :
    omega s X (Y+Z) = omega s X Y + omega s X Z := by
  simp only [omega,Prod.fst_add,Prod.snd_add,frameBracket_add,map_add]
  ring

theorem omega_smul (s : Phase n) (X Y : Variation n) (c : ℝ) :
    omega s X (c • Y) = c * omega s X Y := by
  simp only [omega,Prod.smul_fst,Prod.smul_snd,frameBracket_smul,map_smul,smul_eq_mul]
  ring

theorem omega_momentum (s : Phase n) (X : Variation n) (q : Mom n) :
    omega s X (0,0,q) = metric X.1 q := by
  simp [omega,frameBracket_zero]

theorem omega_spin (s : Phase n) (X : Variation n) (v : DoubletField n) :
    omega s X (0,v,0) = spinArea X.2.1 v := by
  simp [omega,frameBracket_zero]

theorem omega_config (s : Phase n) (X : Variation n) (q : Mom n) :
    omega s X (q,0,0) = -metric X.2.2 q + metric s.2 (frameBracket X.1 q) := by
  simp [omega]

theorem omega_nondegenerate {s : Phase n} {X Y : Variation n}
    (h : ∀ V, omega s X V = omega s Y V) : X = Y := by
  have hc : X.1 = Y.1 := by
    apply metric_ext
    intro q
    rw [← omega_momentum s X q, ← omega_momentum s Y q,h]
  have hs : X.2.1 = Y.2.1 := by
    apply spinArea_ext
    intro v
    rw [← omega_spin s X v,← omega_spin s Y v,h]
  refine Prod.ext hc (Prod.ext hs (metric_ext ?_))
  intro q
  have hp := h (q,0,0)
  rw [omega_config,omega_config,hc] at hp
  exact neg_injective (add_right_cancel hp)

/-- Forma Liouville'a z wkładem −Im ⟨ψ,dψ⟩. -/
def liouville (s : Phase n) (X : Variation n) : ℝ :=
  metric s.2 X.1 + spinArea X.2.1 s.1.2.2 / 2

def liouvilleRate (X Y : Variation n) : ℝ :=
  metric X.2.2 Y.1 + spinArea Y.2.1 X.2.1 / 2

theorem liouville_rate {z : ℝ → Phase n} {X : Variation n} {t : ℝ}
    (hd : HasDerivAt z (velocity (z t) X) t) (Y : Variation n) :
    HasDerivAt (fun u => liouville (z u) Y) (liouvilleRate X Y) t := by
  rw [velocity_apply] at hd
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  have hψ := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hw).2).2
  have he : HasDerivAt (fun u => metric (z u).2 Y.1) (metric X.2.2 Y.1) t := by
    simp only [metric_comm _ Y.1]
    exact (metric Y.1).hasFDerivAt.comp_hasDerivAt t hp
  exact he.add (((spinArea Y.2.1).hasFDerivAt.comp_hasDerivAt t hψ).div_const 2)

/-- Wzór na −dθ w ramie o nawiasie wyliczonym w link_frame_bracket. -/
theorem omega_liouville (s : Phase n) (X Y : Variation n) :
    omega s X Y = liouvilleRate Y X - liouvilleRate X Y +
      liouville s (frameBracket X.1 Y.1,0,0) := by
  have hz : spinArea 0 s.1.2.2 = 0 := by rw [spinArea_skew,map_zero,neg_zero]
  simp only [omega,liouvilleRate,liouville,hz,metric_comm Y.2.2 X.1,
    spinArea_skew Y.2.1 X.2.1]
  ring

end SeedCore.V5.B1YM
