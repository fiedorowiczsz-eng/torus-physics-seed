import SeedCore.V5.LiePotential.BchAPauli
import SeedCore.V5.LiePotential.BchALower
import SeedCore.V5.LiePotential.BchACut

/-!
# Odległość od dwóch logarytmów macierzy jednostkowej

Rozpatrujemy dwa prostopadłe logarytmy o tym samym niezerowym
promieniu. Jeśli nowa macierz jest poza centrum, oba wyniki muszą
leżeć na tej samej prostej. Nad −I przeszkodą jest parzystość
promienia w jednostkach π. Korzystamy z metryki trPair.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Displacement

open Mirror (X Y X_spec Y_spec)
open SeedCore.V5.B1Restrict (axis_self)
variable {u v w : SeedPair} {q : ℝ}

theorem int_square {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ (k : ℝ)^2 := by
  have hn : 1 ≤ k ∨ k ≤ -1 := by omega
  rcases hn with hp | hm
  · have h : (1 : ℝ) ≤ k := by exact_mod_cast hp
    nlinarith
  · have h : (k : ℝ) ≤ -1 := by exact_mod_cast hm
    nlinarith

theorem axis_unit (h : normSq u = 1) :
    trPair (fromSeed u).val (fromSeed u).val = 1 := axis_self h

theorem diff_length (hu : normSq u = 1) (hv : normSq v = 1) (a b : ℝ) :
    lengthSq (a • fromSeed u - b • fromSeed v) =
      a^2 + b^2 - 2*a*b*trPair (fromSeed u).val (fromSeed v).val := by
  simp only [lengthSq,Submodule.coe_sub,Submodule.coe_smul,trPair_sub_left,
    trPair_sub,trPair_smul_left,trPair_smul,axis_unit hu,axis_unit hv,
    trPair_comm (fromSeed v).val (fromSeed u).val]
  ring

theorem radial_comparison (hu : normSq u = 1) (hv : normSq v = 1) (a b : ℝ) :
    (a-b)^2 ≤ lengthSq (a • fromSeed u - b • fromSeed v) ∨
      (a+b)^2 ≤ lengthSq (a • fromSeed u - b • fromSeed v) := by
  rw [diff_length hu hv]
  rcases le_total 0 (a*b) with h | h
  · left
    have hn := trPair_nonneg (fromSeed u - fromSeed v)
    simp only [Submodule.coe_sub,trPair_sub_left,trPair_sub,axis_unit hu,axis_unit hv,
      trPair_comm (fromSeed v).val (fromSeed u).val] at hn
    linarith only [mul_nonneg h hn]
  · right
    have hn := trPair_nonneg (fromSeed u + fromSeed v)
    simp only [Submodule.coe_add,trPair_add_left,trPair_add,axis_unit hu,axis_unit hv,
      trPair_comm (fromSeed v).val (fromSeed u).val] at hn
    linarith only [mul_nonpos_of_nonpos_of_nonneg h hn]

theorem odd_bound {s : ℝ} {k : ℤ} (he : s = (2 * (k : ℝ) + 1) * Real.pi) :
    Real.pi^2 ≤ s^2 := by
  have hi := int_square (show 2*k+1 ≠ 0 by omega)
  push_cast at hi
  rw [he,mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) hi

/-- Odległość między włóknami centralnymi dla wszystkich promieni. -/
theorem opposite_centres {A B : Color} (ha : link q A = -1) (hb : link q B = 1) :
    Real.pi^2 ≤ q^2 * lengthSq (A-B) := by
  obtain ⟨u,hu,a,rfl⟩ := axis_of_color A
  obtain ⟨v,hv,b,rfl⟩ := axis_of_color B
  rw [link_axis hu,← hopf_pi u] at ha
  have hz : hopfRot 0 v = 1 := by simp [hopfRot]
  rw [link_axis hv,← hz] at hb
  obtain ⟨k,hk⟩ := (hopf_eq_iff_mod hu _ _).mp ha
  obtain ⟨j,hj⟩ := (hopf_eq_iff_mod hv _ _).mp hb
  rcases radial_comparison hu hv a b with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg q))
    rw [← mul_pow]
    apply odd_bound (k := k-j)
    push_cast
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg q))
    rw [← mul_pow]
    apply odd_bound (k := k+j)
    push_cast
    linarith

theorem orthogonal_axes : trPair (fromSeed X).val (fromSeed Y).val = 0 := by
  norm_num [trPair,fromSeed,X_spec.2,Y_spec.2,Mirror.pauli,Matrix.trace_fin_two]

theorem one_line (hw : normSq w = 1) (a b c : ℝ) :
    c^2 ≤ lengthSq (a • fromSeed w - c • fromSeed X) +
      lengthSq (b • fromSeed w - c • fromSeed Y) := by
  rw [diff_length hw X_spec.1,diff_length hw Y_spec.1]
  have hn := trPair_nonneg (c • fromSeed w - a • fromSeed X - b • fromSeed Y)
  simp only [Submodule.coe_sub,Submodule.coe_smul,trPair_sub_left,trPair_sub,trPair_smul_left,
    trPair_smul,axis_unit hw,axis_unit X_spec.1,axis_unit Y_spec.1,orthogonal_axes,
    trPair_comm (fromSeed X).val (fromSeed w).val,
    trPair_comm (fromSeed Y).val (fromSeed w).val,
    trPair_comm (fromSeed Y).val (fromSeed X).val] at hn
  linarith

theorem joint_projection {A B : Color} {U : Mat2} (hA : link q A = U)
    (hB : link q B = U) (hne : U ≠ 1) (hnm : U ≠ -1) (c : ℝ) :
    c^2 ≤ lengthSq (A - c • fromSeed X) + lengthSq (B - c • fromSeed Y) := by
  have hu : IsSU2Mat U := hA ▸ link_su2 q A
  obtain ⟨w,hw,t,ht,rfl⟩ := noncentral_hopf hu hne hnm
  rw [logarithm_on_axis hw ht hA,logarithm_on_axis hw ht hB]
  exact one_line hw _ _ _

end Displacement

end SeedCore.V5.BchA
