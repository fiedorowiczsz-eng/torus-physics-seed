import SeedCore.V5.Charge.ChargeCDataRigidity

/-!
# Dolna granica liczby smaków bez regularności wejściowej

Do równości liczby i prądu dodajemy zachowanie obu więzów
przy A = 0. Dane wejściowe wciąż mają spełniać jedynie abelowy
więz DW. Wymóg lokalności dotyczy argumentów F, a poszczególne
węzły mogą korzystać z różnych odwzorowań.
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
open SeedCore.V5.Product
open SeedCore.L5_DiracMaxwellTwoSpecies

def inputAxis (j : Fin 2) : DiracSpinor →ₗ[ℝ] IsoSpinor where
  toFun p i := if i = j then p else 0
  map_add' p v := by
    funext i
    by_cases h : i = j <;> simp [h]
  map_smul' t p := by
    funext i
    by_cases h : i = j <;> simp [h]

theorem input_left (p : DiracSpinor) : inputAxis 0 p = ![p,0] := by
  funext i
  fin_cases i <;> simp [inputAxis]

theorem input_right (p : DiracSpinor) : inputAxis 1 p = ![0,p] := by
  funext i
  fin_cases i <;> simp [inputAxis]

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {F : SiteEncoding n ι} {d : Model ι} {q : ℝ} {Φ : Scalar n}

theorem Observables.axis (h : Observables d q Φ F) (hq : q ≠ 0)
    (h3 : 3 ≤ Fintype.card (Sites n)) (x : Sites n) (j : Fin 2) :
    ∃ B : DiracSpinor →ₗ[ℝ] Multiplet ι, ∀ p, B p = F x (inputAxis j p) := by
  obtain ⟨L,hL⟩ := h.linear hq h3 x
  exact ⟨L.comp (inputAxis j),fun p => hL (inputAxis j p)⟩

theorem CurrentLift.vacuum (h : CurrentLift d q Φ F) (hq : q ≠ 0)
    (h3 : 3 ≤ Fintype.card (Sites n)) :
    VacuumLift d q (fun _ _ => 1) Φ 0 (fun x p v => F x ![p,v]) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_,fun x t p v i => ?_,h.law⟩
  · have he : (![0,0] : IsoSpinor) = 0 := by funext i; fin_cases i <;> rfl
    rw [he,h.toObservables.zero]
  · obtain ⟨B,hB⟩ := h.toObservables.axis hq h3 x 0
    simp only [input_left] at hB
    rw [← funext hB]
    exact B.toContinuousLinearMap.differentiableAt
  · obtain ⟨B,hB⟩ := h.toObservables.axis hq h3 x 1
    simp only [input_right] at hB
    rw [← funext hB]
    exact B.toContinuousLinearMap.differentiableAt
  · exact h.toObservables.gauge hq h3 x t ![p,v] i

theorem CurrentLift.multiplicities (h : CurrentLift d q Φ F) (hq : q ≠ 0)
    (h3 : 3 ≤ Fintype.card (Sites n)) :
    (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ i j, i ≠ j ∧ d.Q i = q ∧ d.Q j = q) := by
  obtain ⟨y,hxy,_⟩ := third_site h3 0 0
  exact (h.vacuum hq h3).multiplicities hq hxy

theorem CurrentLift.four_le (h : CurrentLift d q Φ F) (hq : q ≠ 0)
    (h3 : 3 ≤ Fintype.card (Sites n)) : 4 ≤ Fintype.card ι :=
  four_indices (d := d) hq (h.multiplicities hq h3).1 (h.multiplicities hq h3).2

end SeedCore.V5.ChargeC
