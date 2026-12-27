import SeedCore.V5.Sector.CPTestSheets
import SeedCore.V5.YangMills.B1RestrictDeparture

/-!
# Wzbudzenie strumienia przy symetrii parzystości i przesunięcia

Przykład dotyczy dokładnej dynamiki L5. Gauss nieabelowy i wyrównanie
wszystkich składowych są tu stwierdzeniami w t=0. Dalsza ewolucja L5
ma zerowy abelowy Gauss, dwie symetrie i strumień w dowolnie małej
dodatniej chwili. Sama symetria nie gwarantuje redukcji nieabelowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing

namespace Sheets

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

theorem empty_current (r q : ℝ) (A : LinkArray n) (v : DiracField n)
    (a : Fin 3) (x : Sites n) (h : v x = 0) : diracWilsonCurrent r q A v a x = 0 := by
  simp [diracWilsonCurrent,diracCurrent,chiralLinkCurrent,wilsonLinkCurrent,h,pairInner]

theorem empty (h : 2 < n 0) (x : Sites n) (hx : x 0 = 0) :
    P x = 0 ∧ D x = 0 := by
  have hn : (0 : Fin (n 0)) ≠ 1 := by
    intro he
    have hh := congrArg Fin.val he
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hh
    omega
  have hm : (0 : Fin (n 0)) ≠ -1 := fun hh => hn (by simpa using congrArg Neg.neg hh)
  simp [P,D,sheet,hx,hn,hm]

theorem empty_two (h : 2 < n 0) (r q : ℝ) (a : Fin 3) (x : Sites n)
    (hx : x 0 = 0) : twoSpeciesCurrent r q 0 D P a x = 0 := by
  obtain ⟨hp,hd⟩ := empty h x hx
  rw [twoSpeciesCurrent,empty_current _ _ _ _ _ _ hd,empty_current _ _ _ _ _ _ hp,sub_self]

theorem jet (r q : ℝ) :
    twoSpeciesCurrent (n := n) r q 0 D P 2 (after 0 0) = -2 := by
  norm_num [twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,chiralLinkCurrent,wilsonLinkCurrent,
    gridLink_zero,P,D,sheet,after,L,R,pairInner,pauli,linearStep]

theorem curl_current (h : 2 < n 0) (r q : ℝ) :
    flux (fun a x => q * twoSpeciesCurrent (n := n) r q 0 D P a x) 2 0 0 = 2 * q := by
  rw [flux,empty_two h r q 2 0 rfl,empty_two h r q 0 (after 2 0) (by simp [after]),
    jet,empty_two h r q 0 0 rfl]
  ring

theorem initial_tests (hu : normSq u = 1) (r q : ℝ) :
    gaussLaw q 0 (embed u q 0) (axisLinks u 0) (constantHiggs u) 0 (join (n := n) u P D) ∧
    densityAligned u (join (n := n) u P D) ∧
    currentAligned u r (embed u q 0) (join (n := n) u P D) ∧
    scalarBalanced u 0 1 0 (join (n := n) u P D) :=
  ⟨full_gauss hu q 0,density hu,current hu r q 0,fun _ _ _ => by simp [scalarResidual]⟩

theorem motion_flux (h : 2 < n 0) {q : ℝ} (hq : q ≠ 0) {m r : ℝ} {z : ℝ → State2 n}
    (hd : TwoFlow m r q z) (h₀ : z 0 = data n) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ flux (z t).2.1 2 0 0 ≠ 0 := by
  let J := fun t a x => q * twoSpeciesCurrent r q (z t).2.1 (z t).1.1 (z t).1.2 a x
  have hz : flux (z 0).2.1 = 0 := by
    rw [h₀]
    exact funext fun a => funext fun b => funext (flux_zero a b)
  have hc : flux (J 0) 2 0 0 ≠ 0 := by
    simp only [J,h₀,data,curl_current h]
    exact mul_ne_zero (by norm_num) hq
  exact flux_initial_current (A := fun t => (z t).2.1) (E := fun t => (z t).2.2)
    (J := J) hd.2.2.1 hd.2.2.2 hz hc hε

theorem symmetry_with_excitation (h : 2 < n 0) (m r : ℝ) {q : ℝ} (hq : q ≠ 0) :
    ∃ z : ℝ → State2 n, z 0 = data n ∧ TwoFlow m r q z ∧
      (∀ t, parityAxis (z t) = z t) ∧
      (∀ d : Sites n, d 0 = 0 → ∀ t, trans d (z t) = z t) ∧
      (∀ t, twoSpeciesGauss q (z t).1.1 (z t).1.2 (z t).2.2 = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (z t).2.1 2 0 0 ≠ 0) := by
  obtain ⟨z,h₀,hz⟩ := (twoSpecies_global_well_posed (n := n) m r q D P 0 0).exists
  have hi : z 0 = data n := h₀
  have hd : TwoFlow m r q z := hz
  refine ⟨z,hi,hd,hd.propagate hd.parity (by rw [hi,fixed_parity h]),
    fun d hd₀ => hd.propagate (hd.translated d) (by rw [hi,fixed_shift d hd₀]),
    fun t => ?_,fun _ hε => motion_flux h hq hd hi hε⟩
  have hg := twoSpecies_gauss_conserved m r q _ _ _ _ hz t 0
  rw [hi] at hg
  rw [hg]
  funext x
  simp [data,twoSpeciesGauss,(gram x).1,divergence,diff]

end Sheets
end SeedCore.V5.CPTest
