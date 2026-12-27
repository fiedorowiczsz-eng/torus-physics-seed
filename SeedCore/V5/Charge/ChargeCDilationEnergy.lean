import SeedCore.V5.Charge.ChargeCDilation

/-!
# Dylatacja i konieczność warunku energetycznego

Dylatacja jest zgodna z pełnym SU(2). Jej działanie na polu razem
z odwrotnym działaniem na pędzie zachowuje parowanie i ładunek
koloru. Niezmienność energii bozonowej wymusza jednak k = 0.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open scoped Matrix.Norms.Frobenius

theorem dilation_probe_iff (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (c : Couplings) (k : ℝ) :
    BosonicProbe c (fun _ : Sites n => dilation k) ↔ k = 0 := by
  rw [bosonic_probe_iff (fun _ => dilation_start k) (fun _ => dilation_add k)
    (fun _ => dilation_equivariant k)]
  constructor
  · intro h
    exact ((dilation_fixed_iff pole_color_ne k 1).mp
      (h 0 1 (fromSeed pole))).resolve_right one_ne_zero
  · rintro rfl
    simp [dilation]

theorem dilation_length_iff {A : Color} (ha : A ≠ 0) (k t : ℝ) :
    trPair (dilation k t A).val (dilation k t A).val = trPair A.val A.val ↔
      k = 0 ∨ t = 0 := by
  rw [dilation,Submodule.coe_smul,trPair_smul_left,trPair_smul,← mul_assoc,← Real.exp_add]
  have hp := (trPair_pos ha).ne'
  constructor
  · intro h
    have hu := mul_right_cancel₀ hp (h.trans (one_mul _).symm)
    rw [Real.exp_eq_one_iff] at hu
    exact mul_eq_zero.mp (show k*t = 0 by linarith only [hu])
  · rintro (rfl | rfl) <;> simp

/-- Przy odwrotnej zmianie pędu zachowana jest forma kanoniczna
na wektorach stycznych i pędach. -/
theorem dilation_dual (k t : ℝ) (P A : Color) :
    trPair (dilation (-k) t P).val (dilation k t A).val = trPair P.val A.val := by
  rw [dilation,dilation,Submodule.coe_smul,Submodule.coe_smul,trPair_smul_left,
    trPair_smul,← mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]

/-- Zachowany pozostaje również składnik [Φ,Π] nieabelowego Gaussa. -/
theorem dilation_bracket (k t : ℝ) (A P : Color) :
    bracket (dilation k t A) (dilation (-k) t P) = bracket A P := by
  apply Subtype.ext
  simp only [dilation,bracket,Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,← Real.exp_add,neg_mul,neg_add_cancel,add_neg_cancel,Real.exp_zero,one_smul]

end SeedCore.V5.ChargeC
