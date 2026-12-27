import SeedCore.V5.Witness.PairNSolution
import SeedCore.V5.YangMills.B1RestrictDeparture

/-!
# Rzeczywisty strumień wzbudzony prądem dubletu

Rotacja prądu ma określony znak i jest dokładnie drugą pochodną
wybranej składowej strumienia w chwili zerowej.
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
open SeedCore.V5.B1Restrict

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}
variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem flux_rate (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (t : ℝ) (a b : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => flux (A s) a b x) (-flux (E t) a b x) t := by
  simpa only [flux_neg, Pi.neg_apply] using
    flux_derivative (A := A) (D := -E t) (h.2.1 t) a b x

theorem flux_accel (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (t : ℝ) (a b : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => -flux (E s) a b x)
      (flux (jrChargeCurrent u 0 q (embed u q (A t)) (paired u P D t)) a b x -
        flux (magnetic (A t)) a b x) t := by
  refine (flux_derivative (A := E)
    (D := magnetic (A t) - jrChargeCurrent u 0 q (embed u q (A t)) (paired u P D t))
    (h.2.2 t) a b x).neg.congr_deriv ?_
  simp only [flux, Pi.sub_apply]
  ring

theorem Solution.excitation (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (h : Solution u q 0 P D A E) : Excitation u q P D A E := by
  have hf : flux (A 0) = 0 := by
    rw [h.initA]
    funext a b x
    exact flux_zero a b x
  let J := fun t => jrChargeCurrent u 0 q (embed u q (A t)) (paired u P D t)
  have hc : flux (J 0) 2 0 0 = -2 * q := by
    simp only [J, paired, h.initP, h.initD, h.initA]
    exact layer_curl_zero hu hn 0 q
  have hj : flux (J 0) 2 0 0 ≠ 0 := by rw [hc]; exact mul_ne_zero (by norm_num) hq
  refine ⟨hf, hc, ?_, fun t => flux_rate h.l5 t 2 0 0, ?_,
    fun _ hε => flux_initial_current (J := J) (A := A) (E := E)
      h.l5.2.1 h.l5.2.2 hf hj hε⟩
  · intro hz
    exact hj (by rw [show J 0 = 0 from hz, flux_zero])
  · refine (flux_accel h.l5 0 2 0 0).congr_deriv ?_
    rw [(magnetic_eq_zero_iff _).mpr hf, flux_zero, sub_zero]
    exact hc

theorem excitation_exists (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0) :
    ∃ (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      Solution u q 0 P D A E ∧ Excitation u q P D A E := by
  obtain ⟨P,D,A,E,h⟩ := solution_exists (n := n) hu q 0
  exact ⟨P,D,A,E,h,h.excitation hu hq hn⟩

end SeedCore.V5.PairN
