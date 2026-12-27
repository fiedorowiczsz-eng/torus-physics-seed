import SeedCore.V5.Green.B8GreenCutoff
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # B8.1. Rzeczywista interpolacja jądra L5 w L² torusa

Model torusa i przyporządkowanie częstotliwości pochodzą z wielowymiarowej
bazy Fouriera Mathlib. Każda współrzędna ma okres jeden i miarę Haara
o masie jeden.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

local instance measure_B8GreenDensity : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8GreenDensity : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev ThreeTorus := UnitAddTorus (Fin 3)
abbrev torusMeasure := (volume : Measure ThreeTorus)
abbrev KernelSpace := Lp ℂ 2 torusMeasure

def project (y : Coord) : ThreeTorus := fun a => (y a : UnitAddCircle)

/-- Zgodność fazy stosowanej w SEED z bazą Fouriera na iloczynie okręgów. -/
theorem mFourier_project (k : Wave) (y : Coord) : mFourier k (project y) = phase k y := by
  change (∏ a, fourier (k a) (y a : UnitAddCircle)) = phase k y
  simp only [fourier_coe_apply, ← Complex.exp_sum, phase_exp, momentum]
  apply congrArg Complex.exp
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Po skalowaniu do gęstości K/h oraz podzieleniu współczynnika
analizy przez M³ nie pozostaje żaden dodatkowy czynnik h. -/
theorem density_amplitude (N : ℕ) (m : Dual N) :
    balancedAmp N (densityKernel (spacing N)) m =
      (((gridEigen N (balanced N m))⁻¹ : ℝ) : ℂ) := by
  have he : coefficient m (densityKernel (spacing N)) =
      coefficient m (lapGreen (centre (point 0))) / (spacing N : ℂ) := by
    simp only [coefficient, densityKernel, kernel_real, Complex.ofReal_re, Complex.ofReal_div,
      div_mul_eq_mul_div, Finset.sum_div]
  rw [balancedAmp, he, gridEigen, balanced_residue, scaledSymbol]
  by_cases hm : m = 0
  · rw [hm, green_mean_coefficient, symbol_zero]
    simp
  have hv : (Fintype.card (Grid N) : ℂ)⁻¹ = (spacing N : ℂ) ^ 3 := by
    have hr : (Fintype.card (Grid N) : ℝ)⁻¹ = spacing N ^ 3 :=
      inv_eq_of_mul_eq_one_right (cube_spacing_volume N)
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
      using congrArg Complex.ofReal hr
  have hh : (spacing N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (spacing_pos N).ne'
  have hs : (symbolSq m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (symbolSq_pos m hm).ne'
  have hw : planeWave (index m) (0 : Grid N) = 1 := by simp [planeWave, modePhase]
  rw [green_coefficient _ (centre_neutral _) m hm, centre_coefficient m hm, point_coefficient,
    hw, star_one, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_pow, inv_div,
    div_eq_mul_inv _ (Fintype.card (Grid N) : ℂ), hv]
  field_simp

/-- Para sprzężonych charakterów koduje wybór rzeczywistej części syntezy.
Na płaszczyznach Nyquista oba znaki są uwzględnione z wagą 1/2. -/
def densityContinuous (N : ℕ) : C(ThreeTorus, ℂ) :=
  ∑ m : Dual N, ((((gridEigen N (balanced N m))⁻¹ : ℝ) : ℂ) / 2) •
    (mFourier (balanced N m) + mFourier (-(balanced N m)))

theorem densityContinuous_project (N : ℕ) (y : Coord) :
    densityContinuous N (project y) = (extension N (densityKernel (spacing N)) y : ℂ) := by
  simp only [densityContinuous, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, smul_eq_mul, extension, source, packet, one_mul, tone,
    density_amplitude, Complex.re_ofReal_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mFourier_neg, mFourier_project, Complex.add_conj]
  push_cast
  ring

/-- W węzłach dokładnie K/h z wywołania oryginalnego operatora L5. -/
theorem densityContinuous_node (N : ℕ) (x : Grid N) :
    densityContinuous N (project (node N x)) =
      ((lapGreen (centre (point 0)) x / spacing N : ℝ) : ℂ) := by
  rw [densityContinuous_project, extension_nodes, densityKernel, kernel_real, Complex.ofReal_re]

def densityLp (N : ℕ) : KernelSpace := (densityContinuous N).toLp 2 torusMeasure ℂ

private theorem balanced_select (N : ℕ) (k : Wave) :
    (∑ m : Dual N, (((gridEigen N (balanced N m))⁻¹ : ℝ) : ℂ) *
      (if k = balanced N m then 1 else 0)) = (latticeCoeff N k : ℂ) := by
  rw [Finset.sum_eq_single_of_mem (residue N k) (Finset.mem_univ _)]
  · by_cases h : balanced N (residue N k) = k
    · simp [latticeCoeff, listed, h]
    · simp [latticeCoeff, listed, h, Ne.symm h]
  · intro m _ hm
    have hn : k ≠ balanced N m := by
      intro he
      exact hm (by rw [he, balanced_residue])
    rw [ite_eq_right hn, mul_zero]

/-- Współczynniki interpolacji w prawdziwej bazie Hilberta L². -/
theorem densityLp_repr (N : ℕ) (k : Wave) :
    mFourierBasis.repr (densityLp N) k = (densityCoeff N k : ℂ) := by
  have h (l : Wave) : inner ℂ (mFourierLp 2 k) ((mFourier l).toLp 2 torusMeasure ℂ) =
      if k = l then 1 else 0 := orthonormal_iff_ite.mp orthonormal_mFourier k l
  rw [HilbertBasis.repr_apply_apply, coe_mFourierBasis, densityLp, densityContinuous, map_sum,
    inner_sum, densityCoeff, Complex.ofReal_div, (by norm_num : ((2 : ℝ) : ℂ) = 2), Complex.ofReal_add,
    ← balanced_select, ← balanced_select, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_add, inner_smul_right, inner_add_right, h, h]
  simp only [neg_eq_iff_eq_neg]
  ring

end SeedCore.V5.B8Green

end
