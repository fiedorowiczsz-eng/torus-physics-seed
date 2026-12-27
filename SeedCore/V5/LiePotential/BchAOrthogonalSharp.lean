import SeedCore.V5.LiePotential.BchAOrthogonalTotal
import SeedCore.V5.LiePotential.BchAUniform

/-!
# Ostre minimum przy dowolnym niezerowym ładunku

Dla wszystkich podniesień ustalonego cechowania zerowego potencjału
minimalna rotacja jest ta sama. Jawny potencjał realizuje to minimum.
Równość dotyczy rotacji, bez wymagania jednoznaczności potencjału.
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

namespace Orthogonal

open Mirror (X Y X_spec Y_spec)

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {P : Potential n}

def minimumCost (n : Fin 3 → ℕ) : ℝ := 3 * n 2 * Real.pi^2 / 2

def minimizer (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (q : ℝ) : Potential n :=
  q⁻¹ • chosen n

theorem cost_pos (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] : 0 < minimumCost n := by
  have hn := NeZero.pos (n 2)
  unfold minimumCost
  positivity

theorem scale_iff (q : ℝ) (P : Potential n) :
    Lifts q (frames n) 0 P ↔ Lifts 1 (frames n) 0 (q • P) := by
  have hz : project q (0 : Potential n) = project 1 0 := by
    funext i x
    simp [project,link_zero]
  rw [Lifts,Lifts,scale_project,one_mul,hz]

theorem minimizer_lifts (hq : q ≠ 0) : Lifts q (frames n) 0 (minimizer n q) := by
  rw [scale_iff,minimizer,smul_inv_smul₀ hq]
  exact chosen_lifts n

theorem minimizer_cost (ha : 1 < n 0) (hb : 1 < n 1) (hq : q ≠ 0) :
    q^2 * energy (minimizer n q) = minimumCost n := by
  rw [← scale_energy,minimizer,smul_inv_smul₀ hq,chosen_energy ha hb]
  rfl

theorem scale_curl (q : ℝ) (P : Potential n) : curl (q • P) = q • curl P := by
  funext i j x
  simp only [curl,Pi.smul_apply,smul_sub,smul_add]

theorem sharp_bound (ha : 1 < n 0) (hb : 1 < n 1) (hq : q ≠ 0)
    (hl : Lifts q (frames n) 0 P) :
    minimumCost n ≤ q^2 * energy P ∧
      (q^2 * energy P = minimumCost n ↔ curl P = curl (minimizer n q)) := by
  have he := chosen_compare ((scale_iff q P).mp hl)
  have hc : energy (chosen n) = minimumCost n := chosen_energy ha hb
  rw [hc,scale_energy,scale_curl] at he
  refine ⟨he.1,he.2.trans ?_⟩
  rw [minimizer,scale_curl]
  constructor
  · intro h
    rw [← h,inv_smul_smul₀ hq]
  · intro h
    rw [h,smul_inv_smul₀ hq]

theorem minimum_attained (ha : 1 < n 0) (hb : 1 < n 1) (hq : q ≠ 0) :
    IsLeast {r : ℝ | ∃ P : Potential n, Lifts q (frames n) 0 P ∧ q^2 * energy P = r}
      (minimumCost n) := by
  refine ⟨⟨minimizer n q,minimizer_lifts hq,minimizer_cost ha hb hq⟩,?_⟩
  rintro r ⟨P,hP,rfl⟩
  exact (sharp_bound ha hb hq hP).1

theorem total_sharp (ha : 1 < n 0) (hb : 1 < n 1) (hq : q ≠ 0)
    (hl : Lifts q (frames n) 0 P) (c : Couplings) (Φ : Scalar n) (Ψ : DoubletField n) (r : Mom n) :
    let δ := total q c P (moveHiggs (frames n) Φ) (moveSpin (frames n) Ψ) r - total q c 0 Φ Ψ 0
    minimumCost n ≤ q^2 * δ ∧
      (q^2 * δ = minimumCost n ↔ curl P = curl (minimizer n q) ∧ r = 0) := by
  dsimp only
  rw [total_change hl,energy_zero,sub_zero,kinetic,kinetic,map_zero,zero_div,sub_zero,mul_add]
  obtain ⟨hmin,he⟩ := sharp_bound ha hb hq hl
  have hn := mul_nonneg (sq_nonneg q) (div_nonneg (metric_nonneg r) (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨hmin.trans (le_add_of_nonneg_right hn),?_⟩
  constructor
  · intro h
    refine ⟨he.mp (by linarith),?_⟩
    by_contra hr
    have hp := mul_pos (sq_pos_of_ne_zero hq) (div_pos (metric_pos r hr) (by norm_num : (0 : ℝ) < 2))
    linarith
  · rintro ⟨hf,rfl⟩
    rw [he.mpr hf,map_zero,zero_div,mul_zero,add_zero]

end Orthogonal

end SeedCore.V5.BchA
