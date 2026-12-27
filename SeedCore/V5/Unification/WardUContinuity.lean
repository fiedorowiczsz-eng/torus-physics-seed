import SeedCore.V5.Unification.UniData
import SeedCore.V5.Unification.UniLocal
import SeedCore.V5.Unification.WardUSpin

set_option autoImplicit false
set_option maxHeartbeats 500000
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
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.WardU

/-!
Continuity before use of the field equations. The number current is a real
link array. Colour current is a functional on a generator in the frame of
the source site. The charge convention fixes the signs in colourExchange.
-/

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {d : Model ι} {z : ℝ → World n ι}

def colourExchange (d : Model ι) (w : Config n ι) (i : ι) (x : Sites n) (K : Color) : ℝ :=
  jrCovDiv K.val d.c.r (linksAt d w i) (w.2.2 i) x +
    sourceY d.mode (d.y i) (w.2.2 i x) (bracket K (w.1.2 x))

/-- The equation of just one spinor at one site and time suffices. -/
theorem number_rate {t : ℝ} {i : ι} {x : Sites n}
    (hψ : HasDerivAt (fun s => (z s).1.2.2 i x) ((-Complex.I) • spinH d (z t).1 i x) t) :
    HasDerivAt (fun s => jrDensity ((z s).1.2.2 i x))
      (-divergence (jrNumberCurrent d.c.r (linksAt d (z t).1 i) ((z t).1.2.2 i)) x) t := by
  have hd := (iso_deriv_iff.mpr hψ).observable
    (Matrix.conjTranspose_one (n := Fin 2) (α := ℂ))
  simp only [actSpinor_one, jrInner_self, Complex.ofReal_re] at hd
  exact hd.congr_deriv (number_balance d.mode d.c.m d.c.r (d.y i) (linksAt d (z t).1 i)
    (z t).1.1.2 ((z t).1.2.2 i) x)

/-- A fixed colour test, with no stabilizer restriction and no scalar
balance hypothesis. Only unitarity at the time of evaluation is used. -/
theorem colour_rate {t : ℝ} {i : ι} {x : Sites n}
    (hψ : HasDerivAt (fun s => (z s).1.2.2 i x) ((-Complex.I) • spinH d (z t).1 i x) t)
    (hu : ∀ a y, IsUnitaryMat ((z t).1.1.1 a y)) (K : Color) :
    HasDerivAt (fun s => trPair (charge ((z s).1.2.2 i x)).val K.val)
      (colourExchange d (z t).1 i x K) t := by
  simp only [charge_pair]
  have hd := (iso_deriv_iff.mpr hψ).observable (herm K)
  exact hd.neg.congr_deriv (colour_balance d.mode d.c.m d.c.r (d.y i) (linksAt d (z t).1 i)
    (linksAt_unitary d (z t).1 i hu) (z t).1.1.2 ((z t).1.2.2 i) x K)

variable [Fintype ι]

theorem currentR_divergence (d : Model ι) (w : Config n ι) (x : Sites n) :
    divergence (currentR d w) x =
      d.weight * ∑ i, d.Q i * divergence (jrNumberCurrent d.c.r (linksAt d w i) (w.2.2 i)) x := by
  simp only [divergence, diff, currentR, ← mul_sub, ← Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The same charge Q and weight occur in the charge density and the
current. No restriction is needed on the signs or sum of charges. -/
theorem real_continuity (h : LocalSystem d z) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => d.weight * ∑ i, d.Q i * jrDensity ((z s).1.2.2 i x))
      (-divergence (currentR d (z t).1) x) t := by
  have hψ := (h t).2.2.2.1
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (number_rate (z := z) (d := d) (i := i) (x := x) (hψ i x)).const_mul (d.Q i)).const_mul
      d.weight).congr_deriv ?_
  simp only [currentR_divergence, mul_neg, Finset.sum_neg_distrib]

/-- Local matter colour balance. The flux and the Yukawa torque are both
part of the source for the derivative of the fermionic colour charge. -/
theorem colour_continuity (h : LocalSystem d z) (t : ℝ)
    (hu : ∀ a y, IsUnitaryMat ((z t).1.1.1 a y)) (x : Sites n) (K : Color) :
    HasDerivAt (fun s => trPair (d.weight • ∑ i, (charge ((z s).1.2.2 i x)).val) K.val)
      (d.weight * ∑ i, colourExchange d (z t).1 i x K) t := by
  simp only [trPair_smul_left, trPair_sum]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    colour_rate (z := z) (d := d) (i := i) (x := x) ((h t).2.2.2.1 i x) hu K).const_mul
      d.weight

end SeedCore.V5.WardU
