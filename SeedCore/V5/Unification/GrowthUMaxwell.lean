import SeedCore.V5.Unification.UniData
import SeedCore.V5.YangMills.B1RestrictBound

/-!
Sharp coefficients for the abelian part in the sup norm.
To estimate the flux, apply the plaquette estimate to zero electric field,
so that the electric contribution remains available exactly once.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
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
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ}

theorem spinor_bound (d : Model ι) (s : World n ι) {N : ℝ} (h : particles d s ≤ N) :
    ‖s.1.2.2‖ ≤ Real.sqrt (N / d.weight) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (number_bound _).trans (Real.sqrt_le_sqrt ?_)
  apply (le_div_iff₀ d.positive).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j => number (s.1.2.2 j)) (fun _ _ => number_nonneg _) (Finset.mem_univ i))
    d.positive.le).trans h

theorem electric_square (E : LinkArray n) :
    ‖E‖ ^ 2 ≤ ∑ a, ∑ x, E a x ^ 2 := by
  let S := ∑ a, ∑ x, E a x ^ 2
  have ha (a : Fin 3) : 0 ≤ ∑ x, E a x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 ≤ S := Finset.sum_nonneg fun a _ => ha a
  have hb : ‖E‖ ≤ Real.sqrt S := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun x => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun y => E a y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans
        (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ a)))
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt hs)

variable [∀ a, NeZero (n a)]

theorem magnetic_square (A : LinkArray n) :
    ‖flux A‖ ^ 2 ≤ 2 * emEnergy A 0 := by
  have h (a b : Fin 3) (x : Sites n) :=
    SeedCore.V5.B1Restrict.flux_square_bound A 0 a b x
  have hs := (sq_nonneg _).trans (h 0 1 0)
  have hb : ‖flux A‖ ≤ Real.sqrt (2 * emEnergy A 0) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun b =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun x => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h a b x)
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt hs)

theorem em_fields (A E : LinkArray n) :
    ‖E‖ ^ 2 + ‖flux A‖ ^ 2 ≤ 2 * emEnergy A E := by
  refine (add_le_add (electric_square E) (magnetic_square A)).trans_eq ?_
  simp only [emEnergy, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero]
  ring

theorem em_electric (A E : LinkArray n) : ‖E‖ ^ 2 / 2 ≤ emEnergy A E := by
  linarith [em_fields A E, sq_nonneg ‖flux A‖]

theorem em_nonneg (A E : LinkArray n) : 0 ≤ emEnergy A E :=
  (div_nonneg (sq_nonneg _) (by norm_num)).trans (em_electric A E)

omit [Fintype ι] in
/-- The coloured momenta use the trace metric. The common constant four
also controls the product norm of both momentum sectors and the flux. -/
theorem momenta_flux (s : World n ι) :
    ‖s.2‖ ^ 2 + 2 * ‖flux s.1.2.1‖ ^ 2 ≤
      4 * (kinetic s.2.1 + emEnergy s.1.2.1 s.2.2) := by
  have h := kinetic_bound s.2.1
  have e := em_fields s.1.2.1 s.2.2
  have hp := sq_nonneg ‖s.2.1‖
  have he := sq_nonneg ‖s.2.2‖
  have hf := sq_nonneg ‖flux s.1.2.1‖
  rw [Prod.norm_def]
  rcases le_total ‖s.2.1‖ ‖s.2.2‖ with hl | hl
  · rw [max_eq_right hl]
    linarith
  · rw [max_eq_left hl]
    linarith

end SeedCore.V5.GrowthU
