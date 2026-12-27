import SeedCore.V5.FaceFlux.FaceBWard
import SeedCore.V5.FaceFlux.FaceBEnergy

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Różniczkujemy pełny moment z 36A, wraz z ładunkiem JR i momentem
Higgsa. Wykorzystujemy dowód dla dowolnej krzywej fizycznej. Człon
niezawierający ścian zeruje się przez niezmienniczość po odjęciu
Wilsona, pozostaje wyłącznie praca nowej siły na orbicie cechowania.
-/

open SeedCore.V5

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def variation (s : Side) (c : Couplings) (z : Extended n) : Variation n :=
  (z.1.2,(-Complex.I) • dirac c z.1.1,acceleration s c z.1.1 z.2)

theorem variation_eq (s : Side) (c : Couplings) (z : Extended n) :
    velocity z.1 (variation s c z) = (drive s c z).1 := by
  rw [drive,fieldsSpeed_split]
  rfl

theorem orbit_work (s : Side) (c : Couplings) (z : Extended n) (hu : Physical z.1)
    (K : Scalar n) :
    omega z.1 (variation s c z) (gaugeGenerator hu K) =
      ∑ x, trPair (source s z.1.1.1 z.2 x).val (K x).val := by
  have hb := B1Change.gauge_zero c removeWilson_c11 removeWilson_invariant hu K
  have he : omega z.1 (variation s c z) (gaugeGenerator hu K) =
      omega z.1 (B1Change.tangentVector c removeWilson z.1) (gaugeGenerator hu K) -
        metric (curlAdj s z.1.1.1 z.2,0) (orbitMom z.1.1 hu.unitary K) := by
    simp only [omega,variation,B1Change.tangentVector,gaugeGenerator,acceleration,map_add,
      _root_.add_apply]
    ring
  rw [he,hb,zero_sub,source_pair s z.1.1 hu.unitary]

variable {s : Side} {c : Couplings} {z : ℝ → Extended n}

theorem Solves.test_rate (hd : Solves s c z) (hu : Physical (z 0).1) (t : ℝ) (K : Scalar n) :
    HasDerivAt (fun u => testGauss (z u).1 K)
      (∑ x, trPair (source s (z t).1.1.1 (z t).2 x).val (K x).val) t := by
  have hv : HasDerivAt (fun u => (z u).1) (velocity (z t).1 (variation s c (z t))) t := by
    rw [variation_eq]
    exact ((derivative_prod_iff _ _ _).mp (hd t)).1
  exact (momentum_map_rate (z := fun u => (z u).1) (hd.physical hu) hv K).congr_deriv
    (orbit_work s c (z t) (hd.physical hu t) K)

/-- Pełna lokalna macierz, bez rzutowania na wybraną oś. -/
theorem Solves.gauss_rate (hd : Solves s c z) (hu : Physical (z 0).1) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun u => gauss (z u).1 x) (source s (z t).1.1.1 (z t).2 x).val t := by
  let G (u : ℝ) : Color := ⟨gauss (z u).1 x,gauss_color (hd.physical hu u) x⟩
  suffices HasDerivAt G (source s (z t).1.1.1 (z t).2 x) t from color_deriv_iff.mp this
  apply trPair_deriv_iff.mpr
  intro L
  have h := hd.test_rate hu t (fun y => if y = x then L else 0)
  simp only [testGauss_local,local_test (fun y => (source s (z t).1.1.1 (z t).2 y).val)] at h
  exact h

theorem Solves.gauss_right_rate (hd : Solves .right c z) (hu : Physical (z 0).1)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (fun v => gauss (z v).1 x)
      (∑ a, (((z t).2 a x).val - (plaquette (z t).1.1.1 a (a+1) x)ᴴ *
        ((z t).2 a x).val * plaquette (z t).1.1.1 a (a+1) x)) t :=
  (hd.gauss_rate hu t x).congr_deriv
    (source_right _ (hd.physical hu t).unitary (z t).2 x)

theorem Solves.gauss_left_rate (hd : Solves .left c z) (hu : Physical (z 0).1)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (fun v => gauss (z v).1 x)
      (∑ a, (plaquette (z t).1.1.1 a (a+1) x * ((z t).2 a x).val *
        (plaquette (z t).1.1.1 a (a+1) x)ᴴ - ((z t).2 a x).val)) t :=
  (hd.gauss_rate hu t x).congr_deriv
    (source_left _ (hd.physical hu t).unitary (z t).2 x)

theorem Solves.gauss_deriv (hd : Solves s c z) (hu : Physical (z 0).1) (t : ℝ) (x : Sites n) :
    deriv (fun u => gauss (z u).1 x) t = (source s (z t).1.1.1 (z t).2 x).val :=
  (hd.gauss_rate hu t x).deriv

theorem Solves.single_face_iff (hd : Solves s c z) (hu : Physical (z 0).1)
    (t : ℝ) (x : Sites n) (a : Fin 3) (h : ∀ b, b ≠ a → (z t).2 b x = 0) :
    deriv (fun u => gauss (z u).1 x) t ≠ 0 ↔
      ((z t).2 a x).val * plaquette (z t).1.1.1 a (a+1) x -
        plaquette (z t).1.1.1 a (a+1) x * ((z t).2 a x).val ≠ 0 := by
  rw [hd.gauss_deriv hu,← source_single_iff s (hd.physical hu t).unitary _ x a h]
  exact not_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem Solves.gauss_constant_iff (hd : Solves s c z) (hu : Physical (z 0).1) :
    (∀ t x, gauss (z t).1 x = gauss (z 0).1 x) ↔
      ∀ t x, source s (z t).1.1.1 (z t).2 x = 0 := by
  constructor
  · intro h t x
    have hc : (fun u => gauss (z u).1 x) = fun _ => gauss (z 0).1 x := funext fun u => h u x
    have hr := hd.gauss_rate hu t x
    rw [hc] at hr
    exact Subtype.ext (hr.unique (hasDerivAt_const _ _))
  · intro h t x
    exact fixed_on_line (f := fun u => gauss (z u).1 x) (fun u => by
      have hr := hd.gauss_rate hu u x
      rw [h u x,Submodule.coe_zero] at hr
      exact hr) t 0

theorem Solves.gauss_law_iff (hd : Solves s c z) (hu : Physical (z 0).1)
    (h0 : GaussLaw (z 0).1) :
    (∀ t, GaussLaw (z t).1) ↔ ∀ t x, source s (z t).1.1.1 (z t).2 x = 0 := by
  rw [← hd.gauss_constant_iff hu]
  unfold GaussLaw at h0 ⊢
  simp only [h0]

end SeedCore.V5.FaceB
