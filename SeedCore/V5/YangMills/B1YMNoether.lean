import SeedCore.V5.YangMills.B1YMFlux

set_option autoImplicit false
set_option maxHeartbeats 400000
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

/-! Lokalna zasada zachowania Gaussa. Najpierw dowodzimy jej po sparowaniu
z dowolnym polem testowym, następnie z generatorem skupionym w jednym
wierzchołku. Nie wymaga się znikania początkowej wartości więzu. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def testGauss (s : Phase n) (K : Scalar n) : ℝ :=
  ∑ x, trPair (gauss s x) (K x).val

theorem testGauss_eq (s : Phase n) (K : Scalar n) :
    testGauss s K = (∑ x, trPair (flux s.1 s.2 x) (K x).val) +
      ∑ x, (jrInner (s.1.2.2 x) (isoActSpinor (K x).val (s.1.2.2 x))).re := by
  rw [testGauss, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [gauss,trPair_sub_left,charge_pair,sub_neg_eq_add]
  rfl

theorem testGauss_rate {c : Couplings} {z : ℝ → Phase n} (hd : Evolves c z)
    (t : ℝ) (hu : Physical (z t)) (K : Scalar n) :
    HasDerivAt (fun s => testGauss (z s) K) 0 t := by
  have hb : HasDerivAt (fun s => ∑ x, trPair (flux (z s).1 (z s).2 x) (K x).val)
      (∑ x, trPair (flux (z t).1 (force c (z t).1) x) (K x).val) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (testMatrix (K x)).hasFDerivAt.comp_hasDerivAt t (flux_rate hd t x)
  have hf : HasDerivAt (fun s => ∑ x, (jrInner ((z s).1.2.2 x)
        (isoActSpinor (K x).val ((z s).1.2.2 x))).re)
      (∑ x, 2 * (jrInner (isoActSpinor (K x).val ((z t).1.2.2 x))
        (dirac c (z t).1 x)).im) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (evolves_jr hd t x).observable (herm (K x))
  simp only [testGauss_eq]
  refine (hb.add hf).congr_deriv ?_
  rw [flux_pair _ _ hu.unitary, noether_work, ← Finset.mul_sum, neg_add_cancel]

theorem testGauss_local (s : Phase n) (x : Sites n) (A : Color) :
    testGauss s (fun y => if y = x then A else 0) = trPair (gauss s x) A.val := by
  unfold testGauss
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ h
    simp [h, trPair]
  · simp

theorem Evolves.gauss_conserved {c : Couplings} {z : ℝ → Phase n} (hd : Evolves c z)
    (h₀ : Physical (z 0)) (u v : ℝ) (x : Sites n) : gauss (z u) x = gauss (z v) x := by
  have hu := hd.physical h₀
  have he (K : Scalar n) : testGauss (z u) K = testGauss (z v) K :=
    fixed_on_line (f := fun t => testGauss (z t) K)
      (fun t => testGauss_rate hd t (hu t) K) u v
  let G (t : ℝ) : Color := ⟨gauss (z t) x, gauss_color (hu t) x⟩
  suffices G u = G v from congrArg Subtype.val this
  apply color_ext
  intro A
  have h := he (fun y => if y = x then A else 0)
  rw [testGauss_local, testGauss_local] at h
  exact h

theorem Evolves.gauss_law {c : Couplings} {z : ℝ → Phase n} (hd : Evolves c z)
    (h₀ : Physical (z 0)) (hg : GaussLaw (z 0)) (t : ℝ) : GaussLaw (z t) := by
  intro x
  rw [hd.gauss_conserved h₀ t 0 x, hg x]

end SeedCore.V5.B1YM
