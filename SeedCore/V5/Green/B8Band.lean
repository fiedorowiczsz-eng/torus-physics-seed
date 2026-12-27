import SeedCore.V5.Green.B8GreenWeak
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Sharp symbol bound on the whole frequency lattice. Only the frequency
chosen by the balanced residue section is retained. The Fourier source
is projected before inversion, so this construction never evaluates an
arbitrary L² representative at a node.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Multiplier

open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq)
open B8Green MeasureTheory UnitAddTorus Filter Topology Real

local instance measure_B8Band : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Band : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem nyquist_separation : (π^2)⁻¹ < nyquistConstant ∧ 1/12 < nyquistConstant := by
  have hh : (π^2)⁻¹ < 1 / 9 := by
    rw [one_div]
    exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr (by nlinarith [pi_gt_three])
  rw [nyquistConstant]
  constructor <;> linarith

theorem omitted {N : ℕ} {k : Wave} (ho : ¬ listed N k) :
    freeCoeff k ≤ (π^2)⁻¹ * spacing N ^ 2 := by
  have ha : k ∉ spectralBox (N / 2) := fun h => ho (listed_of_inner h)
  rw [mem_box,not_forall] at ha
  obtain ⟨i,hi⟩ := ha
  have hn : (N:ℝ) + 1 ≤ 2 * |(k i:ℝ)| := by
    have hh : N + 1 ≤ 2 * (k i).natAbs := by omega
    have hx : ((N + 1:ℕ):ℝ) ≤ ((2 * (k i).natAbs:ℕ):ℝ) := Nat.cast_le.mpr hh
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_natAbs,
      Int.cast_abs] using hx
  have h₁ : (π * ((N:ℝ) + 1))^2 ≤ eigen k :=
    calc
      _ ≤ |momentum k i|^2 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [momentum,abs_mul,abs_of_pos (by positivity : 0 < 2 * π)]
        nlinarith [mul_le_mul_of_nonneg_left hn pi_pos.le]
      _ = momentum k i ^ 2 := sq_abs _
      _ ≤ eigen k := Finset.single_le_sum (f := fun a => momentum k a ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have he := one_div_le_one_div_of_le (by positivity) h₁
  rw [freeCoeff,← one_div]
  exact he.trans_eq (by rw [spacing,mul_pow,div_pow,one_pow,one_div,mul_inv,one_div])

theorem whole_bound (N : ℕ) (k : Wave) :
    |latticeCoeff N k - freeCoeff k| ≤ nyquistConstant * spacing N ^ 2 := by
  by_cases hk : listed N k
  · rw [latticeCoeff,ite_eq_left hk]
    exact inverse_symbol_optimal (listed_resolved hk)
  rw [latticeCoeff,ite_eq_right hk,zero_sub,abs_neg,abs_of_nonneg (freeCoeff_nonneg k)]
  exact (omitted hk).trans (mul_le_mul_of_nonneg_right nyquist_separation.1.le (sq_nonneg _))

def scaledGap (N : ℕ) (k : Wave) : ℝ := (latticeCoeff N k - freeCoeff k) / spacing N ^ 2

theorem scaled_bound (N : ℕ) (k : Wave) : |scaledGap N k| ≤ nyquistConstant := by
  rw [scaledGap,abs_div,abs_of_nonneg (sq_nonneg (spacing N)),div_le_iff₀ (pow_pos (spacing_pos N) _)]
  exact whole_bound N k

theorem edge_gap (j : ℕ) :
    scaledGap (2*j+1) (axial (j+1)) = nyquistConstant := by
  have hk : listed (2*j+1) (axial (j+1)) := edge_balanced j
  rw [scaledGap,latticeCoeff,ite_eq_left hk,freeCoeff,edge_symbol,mul_div_cancel_right₀ _ (by
    exact pow_ne_zero 2 (spacing_pos _).ne')]

theorem eventually_listed (k : Wave) : ∀ᶠ N in atTop, listed N k := by
  have hh (i : Fin 3) : ∀ᶠ N : ℕ in atTop, (k i).natAbs ≤ N / 2 :=
    (eventually_ge_atTop (2 * (k i).natAbs)).mono fun _ h => by omega
  filter_upwards [eventually_all.mpr hh] with N hN
  exact listed_of_inner ((mem_box k _).mpr hN)

end SeedCore.V5.B8Multiplier
