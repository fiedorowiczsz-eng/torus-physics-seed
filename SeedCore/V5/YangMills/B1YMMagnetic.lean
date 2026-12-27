import SeedCore.V5.YangMills.B1YMWilson
import SeedCore.V5.YangMills.B1YMProbes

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

/-! Lokalna odpowiedź Wilsona. Dla każdej płaszczyzny zawierającej łącze
występują dwie sąsiednie plakietki ze znakami orientacji. Nie pozostaje
żadna suma po wszystkich wierzchołkach kraty. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def secondCorner (U : Links n) (a b : Fin 3) (x : Sites n) : Mat2 :=
  U b (after a x) * (U a (after b x))ᴴ * (U b x)ᴴ * U a x

def thirdCorner (U : Links n) (a b : Fin 3) (x : Sites n) : Mat2 :=
  (U b x)ᴴ * (U a x * U b (after a x) * (U a (after b x))ᴴ)

def planeAt (U : Links n) (a b : Fin 3) (x : Sites n) (K L : Color) : ℝ :=
  loopPair (plaquette U a b x) K + loopPair (secondCorner U a b (before a x)) L -
    loopPair (thirdCorner U a b (before b x)) K - loopPair (plaquette U a b x) L

theorem planeAt_zero (U : Links n) (a b : Fin 3) (x : Sites n) :
    planeAt U a b x 0 0 = 0 := by simp [planeAt,loopPair_zero]

theorem corner_shift (a : Fin 3) (P : Sites n → Mat2) (F : Scalar n) :
    (∑ x, loopPair (P x) (F (after a x))) =
      ∑ x, loopPair (P (before a x)) (F x) := by
  let f := fun x => loopPair (P x) (F (after a x))
  have he : (∑ x, f (before a x)) = ∑ x, f x := Equiv.sum_comp (translation (n := n) a).symm f
  simp only [f,after_before] at he
  exact he.symm

theorem plane_local (U : Links n) (E : Electric n) (a b : Fin 3) :
    planeResponse U E a b = ∑ x, planeAt U a b x (E a x) (E b x) := by
  change (∑ x, (loopPair (plaquette U a b x) (E a x) +
    loopPair (secondCorner U a b x) (E b (after a x)) -
    loopPair (thirdCorner U a b x) (E a (after b x)) -
    loopPair (plaquette U a b x) (E b x))) = _
  simp only [planeAt,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [corner_shift a (secondCorner U a b) (E b),corner_shift b (thirdCorner U a b) (E a)]

def magneticForce (U : Links n) (d : Fin 3) (x : Sites n) (K : Color) : ℝ :=
  ∑ a : Fin 3, planeAt U a (a+1) x (if a = d then K else 0) (if a+1 = d then K else 0)

theorem magneticForce_eq (U : Links n) (d : Fin 3) (x : Sites n) (K : Color) :
    (∑ a, planeResponse U (electricTest d x K).1 a (a+1)) = magneticForce U d x K := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [plane_local, Finset.sum_eq_single x]
  · simp [electricTest]
  · intro y _ hy
    simp [electricTest,hy,planeAt_zero]
  · simp

omit [∀ a, NeZero (n a)] in
theorem linkCurve_links (w : Fields n) (d : Fin 3) (x : Sites n) (K : Color)
    (a : Fin 3) (y : Sites n) :
    HasDerivAt (fun t => (linkCurve w d x K t).1 a y)
      (twist ((electricTest d x K).1 a y) ((linkCurve w d x K 0).1 a y)) 0 := by
  rw [linkCurve_zero,twist_eq]
  have h := ((derivative_prod_iff _ _ _).mp (linkCurve_rate w d x K)).1
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h a) y

theorem magnetic_force_rate (w : Fields n) (d : Fin 3) (x : Sites n) (K : Color) :
    HasDerivAt (fun t => wilson (linkCurve w d x K t).1) (magneticForce w.1 d x K) 0 := by
  have h := wilson_rate (U := fun t => (linkCurve w d x K t).1)
    (E := (electricTest d x K).1) (linkCurve_links w d x K)
  rw [linkCurve_zero,magneticForce_eq] at h
  exact h

theorem magnetic_flat {U : Links n} (hu : ∀ a x, U a x = 1)
    (d : Fin 3) (x : Sites n) (K : Color) : magneticForce U d x K = 0 := by
  simp [magneticForce,planeAt,plaquette,secondCorner,thirdCorner,hu,loopPair_one]

end SeedCore.V5.B1YM
