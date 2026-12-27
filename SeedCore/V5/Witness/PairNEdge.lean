import SeedCore.V5.Witness.PairNPlanar
import SeedCore.V5.Witness.PairNExcitation
import SeedCore.V5.YangMills.B1RestrictFlat

/-!
# Konieczne i wystarczające warunki wzbudzenia warstwy

Na torusie o okresie 1 w kierunku 0 cała warstwa jest jednorodna.
Może wtedy płynąć prąd elektryczny, lecz jego rotacja znika. Drugi
przypadek brzegowy to q = 0, dla którego znika cały prąd elektryczny.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict (zero_flux_trajectory_iff)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}
variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem strip_flat (hn : ¬1 < n 0) (B : LinkArray (strip n)) : flux B = 0 := by
  have he (y z : Sites (strip n)) : y = z := by
    funext a
    apply Fin.ext
    have hl : strip n a ≤ 1 := by unfold strip; split <;> omega
    have hy := (y a).isLt
    have hz := (z a).isLt
    omega
  funext i j x
  rw [flux,he (after i x) x,he (after j x) x,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply]
  ring

theorem Solution.short_flat (hu : normSq u = 1) (h : Solution u q 0 P D A E)
    (hn : ¬1 < n 0) (t : ℝ) : flux (A t) = 0 := by
  obtain ⟨X,Y,B,F,hs⟩ := solution_exists (n := strip n) hu q 0
  rw [← (repeated_solution h hs t).2.2.1]
  funext i j x
  rw [repeat_flux]
  exact congrFun (congrFun (congrFun (strip_flat hn (B t)) i) j) (collapse x)

theorem Solution.uncharged_flat (hu : normSq u = 1) (h : Solution u 0 0 P D A E) :
    ∀ t, flux (A t) = 0 := by
  have hz : flux (0 : LinkArray n) = 0 := by
    funext i j x
    exact flux_zero i j x
  apply (zero_flux_trajectory_iff (A := A) (E := E)
    (J := fun t => jrChargeCurrent u 0 0 (embed u 0 (A t)) (paired u P D t))
    h.l5.2.1 h.l5.2.2).mpr
  rw [h.initA,h.initE]
  refine ⟨hz,hz,fun t => ?_⟩
  rw [paired,jrCharge_twoSpecies hu,zero_smul]
  exact hz

theorem Solution.ever_nonflat_iff (hu : normSq u = 1) (h : Solution u q 0 P D A E) :
    (∃ t, flux (A t) ≠ 0) ↔ q ≠ 0 ∧ 1 < n 0 := by
  constructor
  · rintro ⟨t,ht⟩
    constructor
    · rintro rfl
      exact ht (h.uncharged_flat hu t)
    · by_contra hn
      exact ht (h.short_flat hu hn t)
  · rintro ⟨hq,hn⟩
    obtain ⟨t,_,_,ht⟩ := (h.excitation hu hq hn).immediate 1 one_pos
    exact ⟨t,fun hf => ht (congrFun (congrFun (congrFun hf 2) 0) 0)⟩

theorem Solution.excitation_iff (hu : normSq u = 1) (h : Solution u q 0 P D A E) :
    Excitation u q P D A E ↔ q ≠ 0 ∧ 1 < n 0 := by
  refine ⟨fun he => (h.ever_nonflat_iff hu).mp ?_,fun hh => h.excitation hu hh.1 hh.2⟩
  obtain ⟨t,_,_,ht⟩ := he.immediate 1 one_pos
  exact ⟨t,fun hf => ht (congrFun (congrFun (congrFun hf 2) 0) 0)⟩

end SeedCore.V5.PairN
