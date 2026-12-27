import SeedCore.V5.LiePotential.BchAOrthogonalRange
import SeedCore.V5.LiePotential.BchAWitness

/-!
# Dokładny zakres wzrostu Hamiltonianu przy zerowych pędach

Pełny zakres jest realizowany z każdą ustaloną materią. W szczególności
ta sama rodzina realizuje go na próbie z neutralnym dubletem z prądem
i pełnym więzem Gaussa 36A dla obu zwartych rzutów.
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

theorem projected_neutral (hl : Lifts q (frames n) 0 P) :
    let Ψ := population (identityGauge n)
    NeutralCurrent q 0 Ψ ∧ NeutralCurrent q P (moveSpin (frames n) Ψ) := by
  intro Ψ
  have he : Lifts q (identityGauge n) 0 0 := by
    funext i x
    simp [project,nonAbelianGaugeTransform,identityGauge]
  have hm (x : Sites n) : (frames n).val x = (frames n).val x * (identityGauge n).val x := by
    simp [identityGauge]
  refine ⟨neutral_on_pure he,?_⟩
  unfold Ψ
  rw [population_move hm]
  exact neutral_on_pure hl

theorem cost_change (hl : Lifts q (frames n) 0 P)
    (c : Couplings) (Φ : Scalar n) (Ψ : DoubletField n) :
    total q c P (moveHiggs (frames n) Φ) (moveSpin (frames n) Ψ) 0 - total q c 0 Φ Ψ 0 =
      energy P := by
  rw [total_change hl,energy_zero,sub_zero,sub_self,add_zero]

theorem full_spectrum (ha : 1 < n 0) (hb : 1 < n 1) (hq : q ≠ 0) (r : ℝ) :
    let g := frames n
    let Ψ := population (identityGauge n)
    minimumCost n ≤ r ↔
      NeutralCurrent q 0 Ψ ∧ ∃ F : ℝ → Potential n, Function.Injective F ∧
        ∀ a, Lifts q g 0 (F a) ∧ (∀ i j x, plaquette (project q (F a)) i j x = 1) ∧
          NeutralCurrent q (F a) (moveSpin g Ψ) ∧ q^2 * energy (F a) = r ∧
          ∀ (c : Couplings) (Φ : Scalar n) (Ξ : DoubletField n),
            q^2 * (total q c (F a) (moveHiggs g Φ) (moveSpin g Ξ) 0 - total q c 0 Φ Ξ 0) = r := by
  intro g Ψ
  constructor
  · intro hr
    obtain ⟨F,hi,hF⟩ := family ha hb hq hr
    refine ⟨(projected_neutral (hF 0).1).1,F,hi,?_⟩
    intro a
    obtain ⟨hL,hE⟩ := hF a
    refine ⟨hL,lift_pure_plaquette hL,(projected_neutral hL).2,hE,?_⟩
    intro c Φ Ξ
    unfold g
    rw [cost_change hL,hE]
  · rintro ⟨_,F,_,hF⟩
    obtain ⟨hl,_,_,he,_⟩ := hF 0
    exact (sharp_bound ha hb hq hl).1.trans_eq he

theorem total_spectrum (ha : 1 < n 0) (hb : 1 < n 1) (hq : q ≠ 0)
    (c : Couplings) (Φ : Scalar n) (Ψ : DoubletField n) :
    {r : ℝ | ∃ (P : Potential n) (p : Mom n), Lifts q (frames n) 0 P ∧
      q^2 * (total q c P (moveHiggs (frames n) Φ) (moveSpin (frames n) Ψ) p - total q c 0 Φ Ψ 0) = r}
        = Set.Ici (minimumCost n) := by
  ext r
  constructor
  · rintro ⟨P,p,hP,rfl⟩
    exact (total_sharp ha hb hq hP c Φ Ψ p).1
  · intro hr
    obtain ⟨F,_,hF⟩ := family ha hb hq hr
    refine ⟨F 0,0,(hF 0).1,?_⟩
    rw [cost_change (hF 0).1,(hF 0).2]

end Orthogonal

end SeedCore.V5.BchA
