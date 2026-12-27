import SeedCore.V5.LiePotential.LieARadialFlow
import SeedCore.V5.YangMills.B1RestrictWard

/-!
# Ładunek i pełne testy Gaussa przy ruchu radialnym

Dla generatora H potencjał Yukawy nie wytwarza ładunku, bo [H,φH] = 0.
Także para φH i pH ma zerowy moment koloru. Na zbiorze stałym symetrii
dochodzi do tego zanik poprzecznej gęstości fermionów.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (axisSite axisLinks colourPair colourPair_smul_right
  colourPair_smul_left colourPair_symm orbitDirection orbit_axis gaussLaw gauss_split
  densityAligned linkDeriv_vector)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {q : ℝ} {z : ℝ → Radial n}

theorem RadialMotion.charge_rate (hd : RadialMotion c u q z) (hu : normSq u = 1)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => jrChargeDensity u q ((z s).1.1 x))
      (-divergence (jrChargeCurrent u c.r q (embed u q (z t).1.2.1) (z t).1.1) x) t := by
  let A := (z t).1.2.1
  let Φ := paintSite u (z t).2.1
  have hc (y : Sites n) : blochHiggs u * asMatrices Φ y = asMatrices Φ y * blochHiggs u := by
    rw [asMatrices, show Φ = paintSite u (z t).2.1 from rfl, paintSite, Submodule.coe_smul,
      Matrix.mul_smul,Matrix.smul_mul]
    rfl
  have hw := jrCurrent_stabilizer_continuity (blochHiggs_hermitian u)
    c.m c.r c.gY (embed u q A)
    (fun a y => adjoint_unitary (embed_stabilizes hu q A a y).1)
    (fun a y => (embed_stabilizes hu q A a y).2) (asMatrices Φ)
    (fun y => herm (Φ y)) hc (z t).1.1 x
  have hdiv (J : LinkArray n) : divergence ((-q) • J) x = (-q) * divergence J x := by
    simp only [divergence,diff,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_sub]
  refine (((hd.1 t x).observable (blochHiggs_hermitian u)).const_mul (-q)).congr_deriv ?_
  apply eq_neg_of_add_eq_zero_left
  rw [jrCharge_eq_axis hu,hdiv,← mul_add]
  exact congrArg ((-q) * ·) hw |>.trans (mul_zero _)

theorem RadialMotion.gauss (hd : RadialMotion c u q z) (hu : normSq u = 1)
    (b : Sites n → ℝ) (s t : ℝ) : jrGauss u q b (z s).1 = jrGauss u q b (z t).1 := by
  funext x
  apply fixed_on_line (f := fun v => jrGauss u q b (z v).1 x) _ s t
  intro τ
  let A := (z τ).1.2.1
  let J := jrChargeCurrent u c.r q (embed u q A) (z τ).1.1
  have he := linkDeriv_vector.mpr (hd.2 τ).2.2.1
  have hdiv : HasDerivAt (fun v => divergence (z v).1.2.2 x)
      (divergence (magnetic A - J) x) τ :=
    HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (he a x).sub (he a (before a x))
  have hs : divergence (magnetic A - J) x = divergence (magnetic A) x - divergence J x := by
    unfold divergence diff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [hs,divergence_magnetic,zero_sub] at hdiv
  exact (hdiv.sub ((hd.charge_rate hu τ x).sub_const (q*b x))).congr_deriv (sub_self _)

omit [∀ a, NeZero (n a)] in
theorem radial_zero_torque (u : SeedPair) (φ p : Sites n → ℝ) (x : Sites n) (K : Mat2) :
    colourPair (asMatrices (paintSite u p) x)
      (Complex.I • (K * asMatrices (paintSite u φ) x -
        asMatrices (paintSite u φ) x * K)) = 0 := by
  have he (f : Sites n → ℝ) : asMatrices (paintSite u f) x = (f x : ℂ) • blochHiggs u := by
    rw [Complex.coe_smul]
    rfl
  rw [he,he,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,smul_comm Complex.I,
    colourPair_smul_left,colourPair_smul_right,colourPair_symm]
  change p x * (φ x * SeedCore.V5.B1Restrict.axis u (orbitDirection u K)) = 0
  rw [orbit_axis,mul_zero,mul_zero]

def radialGauss (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (s : Radial n) : Prop :=
  gaussLaw q (axisSite u b) (embed u q s.1.2.1) (axisLinks u s.1.2.2)
    (asMatrices (paintSite u s.2.1)) (asMatrices (paintSite u s.2.2)) s.1.1

theorem radialGauss_of_aligned (hu : normSq u = 1) {s : Radial n} {b : Sites n → ℝ}
    (hG : jrGauss u q b s.1 = 0) (hρ : densityAligned u s.1.1) :
    radialGauss u q b s := by
  intro x K hK
  rw [radial_zero_torque,mul_zero,sub_zero,gauss_split hu,hρ x K hK,sub_self,mul_zero,add_zero]
  exact mul_eq_zero.mpr (Or.inr (congrFun hG x))

theorem Grading.radial_constraints (T : Grading n c) (hu : normSq u = 1)
    (q : ℝ) (s : Radial n) (hs : T.spinSymmetry u s.1.1 = s.1.1)
    (b : Sites n → ℝ) (hG : jrGauss u q b s.1 = 0) :
    ∃ y : ℝ → Radial n, y 0 = s ∧ RadialMotion c u q y ∧
      orbit c q (radialLift u s) = (fun t => radialLift u (y t)) ∧
      ∀ t, jrGauss u q b (y t).1 = 0 ∧ radialGauss u q b (y t) := by
  obtain ⟨y,h0,hd,hψ,ho,_⟩ := T.radial_global hu q s hs
  refine ⟨y,h0,hd,ho,fun t => ?_⟩
  have hh : jrGauss u q b (y t).1 = 0 := by rw [hd.gauss hu b t 0,h0,hG]
  exact ⟨hh,radialGauss_of_aligned hu hh (T.aligned hu (hψ t) q (y t).1.2.1).1⟩

end SeedCore.V5.LieA
