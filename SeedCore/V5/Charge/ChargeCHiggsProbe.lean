import SeedCore.V5.Charge.ChargeCHiggs
import SeedCore.V5.YangMills.B1YMEnergy

/-!
# Próby bozonowe na pojedynczym węźle

Dwa stałe pola łączy wystarczają do wykrycia każdej niezerowej osi.
Dla Higgsa wspartego w badanym węźle energia przestrzenna jest
dodatnia w przynajmniej jednej z tych prób. Na torusie jednopunktowym
zapewnia to brak przemienności z wybraną macierzą.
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

theorem central_colour_zero {A : Color} (hq : quarter * A.val = A.val * quarter)
    (he : exchange * A.val = A.val * exchange) : A = 0 := by
  have hc := two_tests_scalar hq.symm he.symm
  have ht := traceless A
  rw [hc,trace_smul,trace_fin_two] at ht
  have hz : A.val 0 0 = 0 := by
    simpa [two_mul] using ht
  apply Subtype.ext
  rw [hc,hz,zero_smul]
  rfl

theorem adjoint_zero {T : Color → Color} (h : AdjointEquivariant T) : T 0 = 0 := by
  have he (M : Mat2) (hm : IsSU2Mat M) : M * (T 0).val = (T 0).val * M := by
    apply (adjoint_axis_fixed hm _).mp
    rw [← h M hm,(adjoint_axis_fixed hm 0).mpr (by simp)]
  exact central_colour_zero (he _ quarter_su2) (he _ exchange_su2)

def TwoProbes (G : Mat2) : Prop := G = quarter ∨ G = exchange

theorem TwoProbes.physical {G : Mat2} (h : TwoProbes G) : IsSU2Mat G := by
  rcases h with rfl | rfl
  · exact quarter_su2
  · exact exchange_su2

theorem probe_moves_axis {L : Color} (hL : L ≠ 0) :
    ∃ G, TwoProbes G ∧ G * L.val * Gᴴ ≠ L.val := by
  by_contra! h
  have he (G : Mat2) (hg : TwoProbes G) : G * L.val = L.val * G := by
    apply (adjoint_axis_fixed hg.physical L).mp
    exact Subtype.ext (h G hg)
  exact hL (central_colour_zero (he quarter (Or.inl rfl)) (he exchange (Or.inr rfl)))

variable {n : Fin 3 → ℕ}

def higgsSpike (z : Sites n) (L : Color) : Scalar n := fun y => if y = z then L else 0

theorem spike_scale (z : Sites n) (L : Color) (a : ℝ) :
    higgsSpike z (a • L) = a • higgsSpike z L := by
  funext y
  by_cases hy : y = z <;> simp [higgsSpike,hy]

variable [∀ a, NeZero (n a)]

theorem spike_spatial_pos (z : Sites n) {L : Color} (hL : L ≠ 0) :
    ∃ G, TwoProbes G ∧ 0 < spatial (fun _ _ => G) (higgsSpike z L) := by
  obtain ⟨G,hg,hn⟩ := probe_moves_axis hL
  let U : Links n := fun _ _ => G
  let D := covariantDiff U (higgsSpike z L)
  have he : D 0 z ≠ 0 := by
    apply sub_ne_zero.mpr
    change G * (higgsSpike z L (after 0 z)).val * Gᴴ ≠ (higgsSpike z L z).val
    by_cases hz : after 0 z = z
    · simpa only [higgsSpike,hz,ite_true] using hn
    · have hne : L.val ≠ 0 := fun h => hL (Subtype.ext h)
      simpa [higgsSpike,hz] using hne.symm
  have hnn (a : Fin 3) (y : Sites n) : 0 ≤ trPair (D a y)ᴴ (D a y) / 2 := by
    rw [trPair_norm]
    positivity
  refine ⟨G,hg,Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun y _ => hnn a y) ?_⟩
  refine ⟨0,Finset.mem_univ _,Finset.sum_pos' (fun y _ => hnn 0 y) ?_⟩
  refine ⟨z,Finset.mem_univ _,?_⟩
  rw [trPair_norm]
  exact div_pos (div_pos (pow_pos (norm_pos_iff.mpr he) _) two_pos) two_pos

theorem spatial_scale (U : Links n) (Φ : Scalar n) (a : ℝ) :
    spatial U (a • Φ) = spatial U Φ * a^2 := by
  have he (b : Fin 3) (z : Sites n) :
      covariantDiff U (a • Φ) b z = a • covariantDiff U Φ b z := by
    rw [covariantDiff,covariantDiff,Pi.smul_apply,Pi.smul_apply,Submodule.coe_smul,
      Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  simp only [spatial,he,conjTranspose_smul,star_trivial,trPair_smul_left,trPair_smul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
  ring

end SeedCore.V5.ChargeC
