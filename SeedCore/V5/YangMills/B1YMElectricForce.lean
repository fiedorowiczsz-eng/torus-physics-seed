import SeedCore.V5.YangMills.B1YMSpatial
import SeedCore.V5.YangMills.B1YMMagnetic
import SeedCore.V5.YangMills.B1YMSources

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

/-! Jawna postać równania pędu elektrycznego. Na każdym łączu
występują składniki Wilsona, komutator Higgsa i prąd JR. -/

def twistAdj (K : Color) (A : Mat2) : Mat2 :=
  Complex.I • (K.val * A - A * K.val)

theorem outgoing_rate {U : ℝ → Mat2} {t : ℝ} {K : Color}
    (hu : HasDerivAt U (twist K (U t)) t) (B : Color) :
    HasDerivAt (fun u => U u * B.val * (U u)ᴴ)
      (twistAdj K (U t * B.val * (U t)ᴴ)) t := by
  have ha : HasDerivAt (fun u => (U u)ᴴ) (twist K (U t))ᴴ t := hu.star
  refine ((hu.mul_const B.val).mul ha).congr_deriv ?_
  rw [twist_conj]
  simp only [twist,twistAdj,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  rw [smul_sub,neg_smul,sub_eq_add_neg]

theorem torque_pair (A B K : Color) :
    trPair (A.val - B.val) (twistAdj K A.val) = trPair (bracket B A).val K.val := by
  have h : (bracket A K).val = -(bracket K A).val := by
    simp only [bracket,← smul_neg,neg_sub]
  change trPair (A.val - B.val) (bracket K A).val = _
  rw [trPair_sub_left,trPair_comm A.val,bracket_self_pair,zero_sub,bracket_pair,h]
  simp only [trPair,Matrix.mul_neg,trace_neg,Complex.neg_re,neg_div]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def linkResponse (U : Links n) (Φ : Scalar n) (a : Fin 3) (x : Sites n) (K : Color) : ℝ :=
  trPair (covariantDiff U Φ a x)
    (twistAdj K (U a x * (Φ (after a x)).val * (U a x)ᴴ))

theorem linkResponse_zero (U : Links n) (Φ : Scalar n) (a : Fin 3) (x : Sites n) :
    linkResponse U Φ a x 0 = 0 := by simp [linkResponse,twistAdj,trPair]

theorem linkResponse_eq (U : Links n) (Φ : Scalar n) (a : Fin 3) (x : Sites n) (K : Color)
    (h : IsUnitaryMat (U a x)) :
    linkResponse U Φ a x K = trPair (bracket (Φ x) (adj h (Φ (after a x)))).val K.val :=
  torque_pair (adj h (Φ (after a x))) (Φ x) K

theorem spatial_twist_rate {U : ℝ → Links n} {E : Electric n} {t : ℝ}
    (hd : ∀ a x, HasDerivAt (fun u => U u a x) (twist (E a x) (U t a x)) t)
    (Φ : Scalar n) :
    HasDerivAt (fun u => spatial (U u) Φ) (∑ a, ∑ x, linkResponse (U t) Φ a x (E a x)) t := by
  refine spatial_curve (U := U) (Φ := fun _ => Φ)
    (V := fun a x => twistAdj (E a x) (U t a x * (Φ (after a x)).val * (U t a x)ᴴ)) ?_
  exact fun a x => (outgoing_rate (hd a x) (Φ (after a x))).sub_const (Φ x).val

theorem spatial_link_rate (w : Fields n) (a : Fin 3) (x : Sites n) (K : Color) :
    HasDerivAt (fun t => spatial (linkCurve w a x K t).1 w.2.1)
      (linkResponse w.1 w.2.1 a x K) 0 := by
  have h := spatial_twist_rate (U := fun t => (linkCurve w a x K t).1)
    (E := (electricTest a x K).1) (linkCurve_links w a x K) w.2.1
  refine h.congr_deriv ?_
  rw [linkCurve_zero,Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single x]
    · simp [electricTest]
    · intro y _ hy
      simp [electricTest,hy,linkResponse_zero]
    · simp
  · intro b _ hb
    simp [electricTest,hb,linkResponse_zero]
  · simp

theorem electric_bosonic_slope (c : Couplings) (w : Fields n) (a : Fin 3)
    (x : Sites n) (K : Color) :
    -fderiv ℝ (bosonic c) w (tangent w (electricTest a x K)) =
      magneticForce w.1 a x K + linkResponse w.1 w.2.1 a x K := by
  have hd := ((bosonic_smooth c (n := n) (k := 1)).differentiable one_ne_zero
    (linkCurve w a x K 0)).hasFDerivAt.comp_hasDerivAt 0 (linkCurve_rate w a x K)
  have he := ((magnetic_force_rate w a x K).add
    (spatial_link_rate w a x K)).add_const (quartic c w.2.1)
  have hh := hd.unique he
  rw [linkCurve_zero,map_neg] at hh
  exact hh

/-- Równanie w kierunku dowolnego generatora hermitowskiego. -/
theorem electric_force_local (c : Couplings) (w : Fields n) (a : Fin 3) (x : Sites n)
    (K : Color) (hu : IsUnitaryMat (w.1 a x)) :
    trPair ((force c w).1 a x).val K.val =
      magneticForce w.1 a x K +
        trPair (bracket (w.2.1 x) (adj hu (w.2.1 (after a x)))).val K.val +
        jrCurrent K.val c.r w.1 w.2.2 a x := by
  rw [electric_source,electric_bosonic_slope,linkResponse_eq _ _ _ _ _ hu]

theorem electric_equation {c : Couplings} {z : ℝ → Phase n} (hd : Evolves c z)
    (t : ℝ) (hu : Physical (z t)) (a : Fin 3) (x : Sites n) (K : Color) :
    HasDerivAt (fun u => trPair ((z u).2.1 a x).val K.val)
      (magneticForce (z t).1.1 a x K +
        trPair (bracket ((z t).1.2.1 x) (adj (hu.unitary a x) ((z t).1.2.1 (after a x)))).val K.val +
        jrCurrent K.val c.r (z t).1.1 (z t).1.2.2 a x) t := by
  have hp := ((derivative_prod_iff _ _ _).mp (hd t)).2
  have he : HasDerivAt (fun u => (z u).2.1 a x) ((force c (z t).1).1 a x) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp hp).1 a) x
  have hr := trPair_rate (color_deriv_iff.mp he) (hasDerivAt_const t K.val)
  refine hr.congr_deriv ?_
  rw [electric_force_local _ _ _ _ _ (hu.unitary a x)]
  simp [trPair]

end SeedCore.V5.B1YM
