import SeedCore.L0_SpinorLorentz
import SeedCore.L5_SpinMagneticAndNoether
import SeedCore.Bridges.Matter_InvariantMass_Bridge

/-!
# SeedCore.L5_SeedLorentzLinks — G1 spięte z `su2ToSO3` i z `Matter_InvariantMass_Bridge`

Moduł łączy G1 z dwoma istniejącymi elementami.

1. **`SU(2) ⊂ SL(2,ℂ)`** (`lorentz_su2_*`). Dla `U` spełniającego `L5_SpinMagneticAndNoether.IsSU2Mat`
   macierz `Λ(U)` ma postać `1 ⊕ su2ToSO3 U`:
   * `Λ₀₀ = 1`;
   * `Λ₀ₐ = Λₐ₀ = 0`;
   * blok przestrzenny jest DOSŁOWNIE równy istniejącemu `su2ToSO3 U`.

   Jest tak, bo `τ_{a+1} = sigmaMat a` (`tau_succ`).
2. **Masa niezmiennicza mostu `Matter_InvariantMass_Bridge`.** Niech `P = Σ_i p(u_i)` będzie
   sumarycznym 4-wektorem Ziarna. Wtedy:
   * `invariantSq_eq_minkowski`: `η(P, P) = invariantSq f`;
   * `rest_sq_eq_minkowski`: `rest f ² = η(P, P)`;
   * `seedSum_time` i `seedSum_spatial_sq`: składowa czasowa `P` to `intensity f`,
     a kwadrat części przestrzennej to `momentumSq f`;
   * `minkowski_seedSum_dispersion`: ta niezależna droga daje `η(P, P) = intensity² − momentumSq`.

   Niezmienniczość masy spoczynkowej przy `SL(2,ℂ)` wynika teraz z G1 (`Λ ∈ SO⁺(1,3)`):
   * `invariantSq_spinorAct`: `invariantSq (M f) = |det M|² invariantSq f`.

   Most robi to wcześniejszym rachunkiem na klinie (`sl2c_invariant`).
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_SeedLorentzLinks

open SeedCore L0_Seed Matrix
open SeedCore.L0_SpinorLorentz
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat sigmaMat su2ToSO3)
open SeedCore.Bridges.Matter_InvariantMass_Bridge
  (intensity momentumSq invariantSq rest sq_rest hopf_momentum dispersion two_channels)

/-! ### 1. `Λ(U)` dla `U ∈ SU(2)` to `1 ⊕ su2ToSO3 U` -/

theorem tau_succ (a : Fin 3) : tau a.succ = sigmaMat a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> rfl

theorem trace_sigmaMat (a : Fin 3) : trace (sigmaMat a) = 0 := by
  fin_cases a <;> simp [sigmaMat, trace_fin_two]

theorem lorentz_su2_zero_zero {U : Mat2} (hU : IsSU2Mat U) : lorentz U 0 0 = 1 := by
  rw [lorentz_zero_zero_trace, hU.2.1, trace_one]
  norm_num

theorem lorentz_su2_zero_succ {U : Mat2} (hU : IsSU2Mat U) (b : Fin 3) :
    lorentz U 0 b.succ = 0 := by
  rw [lorentz, of_apply, tau_zero, tau_succ, Matrix.one_mul, trace_mul_comm,
    ← Matrix.mul_assoc, hU.1, Matrix.one_mul, trace_sigmaMat]
  simp

theorem lorentz_su2_succ_zero {U : Mat2} (hU : IsSU2Mat U) (a : Fin 3) :
    lorentz U a.succ 0 = 0 := by
  rw [lorentz, of_apply, tau_zero, tau_succ, Matrix.mul_one, Matrix.mul_assoc, hU.2.1,
    Matrix.mul_one, trace_sigmaMat]
  simp

/-- Blok przestrzenny `Λ(U)` jest dokładnie istniejącym `su2ToSO3 U` (dla dowolnego `U`). -/
theorem lorentz_succ_succ (U : Mat2) (a b : Fin 3) :
    lorentz U a.succ b.succ = su2ToSO3 U a b := by
  rw [lorentz, of_apply, tau_succ, tau_succ]
  rfl

theorem lorentz_su2_mem_SOplus13 {U : Mat2} (hU : IsSU2Mat U) : IsSOPlus13 (lorentz U) :=
  lorentz_SL2C_mem_SOplus13 hU.2.2

/-! ### 2. Masa niezmiennicza jako norma Minkowskiego sumarycznego 4-wektora Ziarna -/

variable {ι : Type*} [Fintype ι]

/-- Sumaryczny 4-wektor Ziarna `P = Σ_i p(u_i)`. -/
def seedSum (f : ι → SeedPair) : Vec4 := ∑ i, seedVec (f i)

theorem invariantSq_eq_minkowski (f : ι → SeedPair) :
    minkowski (seedSum f) (seedSum f) = invariantSq f := by
  rw [seedSum, minkowski_sum_seedVec]
  rfl

theorem rest_sq_eq_minkowski (f : ι → SeedPair) :
    rest f ^ 2 = minkowski (seedSum f) (seedSum f) := by
  rw [sq_rest, invariantSq_eq_minkowski]

theorem seedSum_time (f : ι → SeedPair) : seedSum f 0 = intensity f := by
  simp only [seedSum, Finset.sum_apply, seedVec_zero]
  rfl

theorem seedSum_spatial_sq (f : ι → SeedPair) :
    seedSum f 1 ^ 2 + seedSum f 2 ^ 2 + seedSum f 3 ^ 2 = momentumSq f := by
  rw [hopf_momentum]
  simp only [seedSum, Finset.sum_apply, seedVec_one, seedVec_two, seedVec_three]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  ring

/-- Druga, niezależna droga: `η(P, P) = intensity² − momentumSq` (zgodna z `dispersion`). -/
theorem minkowski_seedSum_dispersion (f : ι → SeedPair) :
    minkowski (seedSum f) (seedSum f) = intensity f ^ 2 - momentumSq f := by
  rw [minkowski_explicit, ← seedSum_spatial_sq, ← seedSum_time]
  ring

/-- Dwa kanały: `η(p(u) + p(v), p(u) + p(v)) = 4 |Ω(u, v)|² = rest ![u, v] ²`. -/
theorem two_channels_minkowski (u v : SeedPair) :
    minkowski (seedSum ![u, v]) (seedSum ![u, v]) = (2 * ‖canonicalWedge u v‖) ^ 2 := by
  rw [← rest_sq_eq_minkowski, two_channels]

theorem seedSum_spinorAct (M : Mat2) (f : ι → SeedPair) :
    seedSum (fun i => spinorAct M (f i)) = lorentz M *ᵥ seedSum f := by
  simp only [seedSum, seedVec_spinorAct, mulVec_sum]

/-- Niezmienniczość masy spoczynkowej jako wniosek z G1: `invariantSq (M f) = |det M|² invariantSq f`. -/
theorem invariantSq_spinorAct (M : Mat2) (f : ι → SeedPair) :
    invariantSq (fun i => spinorAct M (f i)) = ‖M.det‖ ^ 2 * invariantSq f := by
  rw [← invariantSq_eq_minkowski, ← invariantSq_eq_minkowski, seedSum_spinorAct,
    minkowski_lorentz]

theorem invariantSq_SL2C {M : Mat2} (hM : M.det = 1) (f : ι → SeedPair) :
    invariantSq (fun i => spinorAct M (f i)) = invariantSq f := by
  rw [invariantSq_spinorAct, hM, norm_one, one_pow, one_mul]

end SeedCore.L5_SeedLorentzLinks

#print axioms SeedCore.L5_SeedLorentzLinks.lorentz_succ_succ
#print axioms SeedCore.L5_SeedLorentzLinks.lorentz_su2_zero_succ
#print axioms SeedCore.L5_SeedLorentzLinks.invariantSq_eq_minkowski
#print axioms SeedCore.L5_SeedLorentzLinks.minkowski_seedSum_dispersion
#print axioms SeedCore.L5_SeedLorentzLinks.invariantSq_spinorAct
