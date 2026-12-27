import SeedCore.V5.Witness.PairNEdge
import SeedCore.V5.Witness.PairNInformation
import SeedCore.V5.Witness.PairNConjugation
import SeedCore.V5.Witness.PairNUniform
import SeedCore.V5.Witness.PairNSharp
import SeedCore.V5.Witness.PairNInitial
import SeedCore.V5.YangMills.B1RestrictSources

/-!
# Testy niezależne warstwy i przypadki brzegowe

Znak prądu kontrolujemy także bez rozkładu L5, bezpośrednio na wiązaniu
macierzowym JR. Testy rozróżniają oba znaki q i długości 1, 2 i 3.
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
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)

namespace Tests

/-- Niezależny rachunek na macierzy SU(2), bez wzoru na dwa gatunki. -/
theorem direct_bond :
    jrBond 0 2 (blochHiggs pole) (join pole layerP layerD (0 : Sites twoSites))
      (join pole layerP layerD (after 2 (0 : Sites twoSites))) = -2 * Complex.I := by
  simp only [join, mix_as_iso, frame_pole, actSpinor_one, pole_matrix]
  simp [jrBond, jrInner, Fin.sum_univ_two, actSpinor_apply, onSpin, hop,
    layerP, layerD, layer, after, diracInner, pairInner, diag₂, pauli, linearStep, pole]
  ring

theorem opposite_sign :
    flux (jrChargeCurrent (n := twoSites) pole 0 (-3) (embed pole (-3) 0)
      (join pole layerP layerD)) 2 0 0 = 6 := by
  rw [layer_curl_zero pole_unit (by decide)]
  norm_num

theorem no_charge_no_curl :
    flux (jrChargeCurrent (n := twoSites) pole 0 0 (embed pole 0 0)
      (join pole layerP layerD)) 2 0 0 = 0 := by
  rw [layer_curl_zero pole_unit (by decide), mul_zero]

theorem single_site_no_excitation (A : LinkArray oneSite) : flux A = 0 := by
  funext i j x
  have ha (a : Fin 3) : after a x = x := Subsingleton.elim _ _
  simp only [flux, ha, Pi.zero_apply]
  ring

abbrev wide : Fin 3 → ℕ := fun i => (if i = 0 then 0 else 2) + 1

/-- Niezerowy prąd jednorodny na kracie 1 × 3 × 3. -/
theorem uniform_current_no_flux :
    ∃ (P D : ℝ → DiracField wide) (A E : ℝ → LinkArray wide),
      Solution pole 1 0 P D A E ∧
      jrChargeCurrent pole 0 1 (embed pole 1 (A 0)) (paired pole P D 0) 2 0 = -2 ∧
      ∀ t, flux (A t) = 0 := by
  obtain ⟨P,D,A,E,h⟩ := solution_exists (n := wide) pole_unit 1 0
  refine ⟨P,D,A,E,h,?_,h.short_flat pole_unit (by decide)⟩
  rw [h.initA,paired,h.initP,h.initD,layer_current pole_unit]
  norm_num [gridLink_zero]

theorem chiral_scalar_failure (lam v : ℝ) :
    ¬scalarBalanced (n := twoSites) pole lam v 1 (join pole layerP layerD) := by
  rw [layer_scalar_iff pole_unit]
  simp

theorem wilson_hop_breaks_purity {q : ℝ} {P D : ℝ → DiracField twoSites}
    {A E : ℝ → LinkArray twoSites}
    (hp : P 0 = layerP) (hd : D 0 = layerD) (ha : A 0 = 0)
    (h : embeddedJRMaxwell pole 0 1 0 q (paired pole P D) A E) :
    ¬∀ t, Split (P t) (D t) := by
  rw [layer_split_iff pole_unit (by decide) hp hd ha h]
  simp

theorem charge_conjugate_axis :
    diracWilsonCurrent (n := twoSites) 0 1 0 (fun x => chargeConj (layerP x)) 2 0 = 1 ∧
    diracWilsonCurrent (n := twoSites) 0 1 0 layerD 2 0 = -1 := by
  norm_num [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    gridLink_zero, chargeConj, kramersAntipode, layerP, layerD, layer, after, pole,
    pairInner, pauli, linearStep]

abbrev three : Fin 3 → ℕ := fun _ => 3

theorem conjugate_flat (m r q : ℝ) {P D : ℝ → DiracField three}
    {A E : ℝ → LinkArray three}
    (h : embeddedJRMaxwell pole m r 0 q (paired pole P D) A E)
    (hi : P 0 = conjugate (D 0)) (ha : A 0 = 0) (he : E 0 = 0) :
    ∀ t, flux (A t) = 0 := by
  apply (conjugate_no_excitation pole_unit h hi).2.mpr
  rw [ha,he]
  have hz : flux (0 : LinkArray three) = 0 := by
    funext a b x
    exact flux_zero _ _ _
  exact ⟨hz,hz⟩

theorem multiplicity : factor twoSites = 4 ∧ factor three = 3 := by
  have ha : (1 : Fin (twoSites 0)) + 1 = 0 := by decide
  have hb : (1 : Fin (three 0)) + 1 ≠ 0 := by decide
  simp only [factor, ite_eq_left ha, ite_eq_right hb, and_self]

theorem two_thresholds :
    capSmall pole 0 0 0 (-Real.pi / 8) (start (n := twoSites) pole 0) ∧
    ¬capSmall pole 0 0 0 (Real.pi / 4) (start (n := twoSites) pole 0) := by
  rw [capSmall_iff pole_unit, capSmall_iff pole_unit, layerSize_eq]
  norm_num [twoSites]
  constructor <;> nlinarith [sq_pos_of_pos Real.pi_pos]

theorem old_models_fail_at_three_pi :
    Mismatch pole 1 (wound (n := twoSites) 1 1) ∧
    flux (wound (n := twoSites) 1 1) 2 0 0 = 3 * Real.pi := by
  refine ⟨wound_mismatch (k := 1) pole_unit one_ne_zero (by decide) rfl,?_⟩
  rw [wound, sheet_flux (by decide), angle, Nat.cast_one, div_one]
  ring

theorem invisible_turn :
    embed pole 1 (wound (n := twoSites) 1 1) = embed pole 1 (wound 1 0) ∧
    deceleration twoSites 1 1 ≠ deceleration twoSites 1 0 := by
  refine ⟨wound_same_links pole_unit one_ne_zero 1 0,?_⟩
  rw [deceleration, deceleration, multiplicity.1]
  norm_num [angle]

theorem silent_compact_magnetism :
    wilsonMagnetic 1 (wound (n := twoSites) 1 1) = 0 ∧
    capMagnetic 1 (wound (n := twoSites) 1 1) = 0 ∧
    magnetic (wound (n := twoSites) 1 1) 2 0 = 6 * Real.pi := by
  obtain ⟨hw,hc,hm⟩ := wound_forces (n := twoSites) one_ne_zero (by decide) 1
  refine ⟨hw,hc,?_⟩
  rw [one_mul,angle,Nat.cast_one] at hm
  linarith

theorem repeated_cap :
    let q := Real.pi / 8
    ¬capSmall pole 0 0 0 q (start (n := three) pole 0) ∧
      ∃ (P D : ℝ → DiracField three) (A E : ℝ → LinkArray three),
        Solution pole q 0 P D A E ∧ Excitation pole q P D A E ∧
        SeedCore.V5.B1General.motion (params 1 1 zero_le_one) (capEnergy q) q
          (SeedCore.V5.B1Bridge.axisPath pole q (paired pole P D) A E) :=
  capSmall_not_necessary (n := three) pole_unit (by decide)
    (by rw [layerSize_eq]; norm_num [three]) zero_le_one (Or.inr (one_pow 2))

theorem joint_example :
    ∃ q : ℝ, 0 < q ∧
      (∃ (P D : ℝ → DiracField twoSites) (A E : ℝ → LinkArray twoSites),
        SmallWitness pole q (params 1 1 zero_le_one) P D A E) ∧
      ∀ M : ℝ, ∃ (k : ℕ) (P D : ℝ → DiracField twoSites) (A E : ℝ → LinkArray twoSites),
        LargeWitness pole q M k P D A E :=
  both_witnesses (n := twoSites) (by decide) zero_le_one (Or.inr (one_pow 2))

end Tests

end SeedCore.V5.PairN
