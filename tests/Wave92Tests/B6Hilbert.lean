import SeedCore.V5.Hydrogen.B6HilbertBasis
import SeedCore.V5.Hydrogen.B6HilbertBridge
import SeedCore.V5.Hydrogen.B6HilbertMatrix

/-!
# B6.1. Sprawdzenia w jednostkach atomowych oraz na konkretnych stanach
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert.Tests

open SeedCore.L5_HydrogenLevels Module UniformSpace
open scoped DirectSum

/-- Przejście do dopełnienia zachowuje wszystkie amplitudy, także na drugiej powłoce. -/
theorem completion_second_shell (u : Level 1) :
    (completionEquiv ((DirectSum.lof ℂ ℕ Level 1 u : BoundSpace) :
      Completion BoundSpace) 1).ofLp = u := by
  rw [completionEquiv_coe, includeBound_lof, lp.single_apply_self]
  rfl

/-- Przykład superpozycji wektorów o dwóch różnych energiach przy e = 1/2. -/
theorem two_shell_state :
    pauliH_hilbert (1 / 2) (shellUnit 0 + shellUnit 1) =
      (-(1 : ℂ) / 2) • shellUnit 0 + (-(1 : ℂ) / 8) • shellUnit 1 := by
  rw [map_add, shellUnit, shellUnit, pauliH_hilbert_shellVector, pauliH_hilbert_shellVector]
  norm_num [energy]

/-- Druga powłoka bez dodatkowego czynnika spinowego. -/
theorem second_shell_multiplicity :
    finrank ℂ (End.eigenspace (pauliH_hilbert (1 / 2) : End ℂ Hilbert) (-(1 : ℂ) / 8)) = 4 := by
  have he : (energy (1 / 2) 1 : ℂ) = -(1 : ℂ) / 8 := by norm_num [energy]
  rw [← he, pauliH_hilbert_multiplicity (by norm_num : (0 : ℝ) < 1 / 2) 1]
  norm_num

/-- Trzy pierwsze powłoki mają razem 14 stanów. -/
theorem first_three_rank :
    finrank ℂ (LinearMap.range (cutoffH (1 / 2) 3).toLinearMap) = 14 := by
  rw [cutoffH_finrank (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num [Finset.sum_range_succ]

/-- Pierwsza pominięta energia po obcięciu do dwóch powłok ma moduł 1/18. -/
theorem two_shell_error :
    ‖pauliH_hilbert (1 / 2) - cutoffH (1 / 2) 2‖ = 1 / 18 := by
  rw [cutoffH_error]
  norm_num

/-- Punkt między pierwszą i drugą energią należy do zbioru rezolwenty. -/
theorem gap_check : -(1 : ℂ) / 3 ∉ spectrum ℂ (pauliH_hilbert (1 / 2)) := by
  rw [pauliH_hilbert_spectrum]
  rintro (hz | ⟨k, hk⟩)
  · norm_num at hz
  cases k with
  | zero => norm_num [energy] at hk
  | succ k =>
    have h := norm_energy_antitone (1 / 2) (show 1 ≤ k + 1 from Nat.succ_pos k)
    change ‖(energy (1 / 2) (k + 1) : ℂ)‖ ≤ ‖(energy (1 / 2) 1 : ℂ)‖ at h
    change (energy (1 / 2) (k + 1) : ℂ) = -(1 : ℂ) / 3 at hk
    rw [hk, norm_energy] at h
    norm_num [norm_div] at h

/-- Zero pojawia się w widmie po dopełnieniu. -/
theorem zero_change :
    (0 : ℂ) ∉ spectrum ℂ (pauliH (1 / 2)) ∧
      (0 : ℂ) ∈ continuousSpectrum (pauliH_hilbert (1 / 2)) := by
  refine ⟨?_, zero_mem_continuousSpectrum (by norm_num)⟩
  rw [pauli_spectrum]
  rintro ⟨k, hk⟩
  exact energy_ne_zero (by norm_num : (0 : ℝ) < 1 / 2) k hk

/-- Macierz jednostkowa podnosi się do identyczności na wszystkich stanach. -/
theorem matrix_identity (x : Hilbert) :
    liftUnitary (fun k => shellUnitaryHom k 1) x = x := by
  refine lp.ext (funext fun k => ?_)
  rw [liftUnitary_apply, map_one]
  rfl

/-- Przeciwny znak na wszystkich powłokach daje ujemną identyczność. -/
theorem global_minus (x : Hilbert) :
    liftUnitary (fun _ => LinearIsometryEquiv.neg ℂ) x = -x :=
  lp.ext (funext fun _ => rfl)

/-- Sprawdzenie unitarności również w algebrze operatorów ograniczonych. -/
theorem unitary_as_operator (U : BlockUnitaries) :
    (liftUnitary U : Hilbert →L[ℂ] Hilbert) ∈ unitary (Hilbert →L[ℂ] Hilbert) :=
  (Unitary.linearIsometryEquiv.symm (liftUnitary U)).property

/-- Jawny stan z domknięcia obrazu jest poza samym obrazem. -/
theorem strict_range :
    tailState ∈ closure (Set.range (pauliH_hilbert (1 / 2))) ∧
    tailState ∉ Set.range (pauliH_hilbert (1 / 2)) := by
  have he : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨pauliH_hilbert_denseRange he tailState, tailState_not_in_range he⟩

end SeedCore.V5.B6Hilbert.Tests
end
