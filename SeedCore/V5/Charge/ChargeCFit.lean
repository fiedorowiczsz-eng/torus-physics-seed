import SeedCore.V5.Charge.ChargeCSwap

/-!
# Sztywność na dwóch sąsiednich łączach

Zgodność prądów przy dowolnych potencjałach łączy wymusza
przeplatanie lokalnych faz i liniowość rzeczywistą w węźle.
Dopuszczamy różne odwzorowania w węzłach oraz duże wartości |Qᵢ|.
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

variable {ι : Type} [Fintype ι] {d : Model ι} {q s : ℝ} {a : Fin 3}
variable {F G H : IsoSpinor → Multiplet ι}

def Fits (d : Model ι) (q s : ℝ) (a : Fin 3)
    (F G : IsoSpinor → Multiplet ι) : Prop :=
  ∀ X Y, MatchesLink d q s a (G X) (F Y) X Y

theorem Fits.test (h : Fits d q s a F G) (hq : q ≠ 0) (t : ℝ) :
    TestsHop (d.weight / 2) (twinQ d.Q) q d.c.r s a (conjugateTwin F d.Q q t) (twins G) := by
  intro X Y
  let V := turnDW q (-t) Y
  have he : turnDW q t V = Y := by unfold V; rw [← turnDW_add,add_neg_cancel,turnDW_start]
  have hp := (h X V).shift hq t
  have hm := (h (reverseDW X) (reverseDW V)).shift hq (-t)
  rw [← reverse_turn,he,reverse_hop,reverse_pair] at hm
  rw [he] at hp
  rw [conjugateTwin,twin_decompose]
  unfold V at hp hm
  linear_combination hp / 2 + hm / 2

theorem Fits.untwisted (h : Fits d q s a F G) (hq : q ≠ 0) :
    TestsHop (d.weight / 2) (twinQ d.Q) q d.c.r s a (twins F) (twins G) := by
  simpa only [twins_zero] using h.test hq 0

structure LinkFit (d : Model ι) (q : ℝ) (a : Fin 3)
    (F G H : IsoSpinor → Multiplet ι) : Prop where
  center : NumberBound (d.weight / 2) (twins F)
  left : NumberBound (d.weight / 2) (twins G)
  right : NumberBound (d.weight / 2) (twins H)
  incoming : Fits d q 1 a F G
  outgoing : Fits d q (-1) a F H

theorem LinkFit.linear (h : LinkFit d q a F G H) (hq : q ≠ 0) :
    ∃ L : IsoSpinor →ₗ[ℝ] Multiplet ι, ∀ X, L X = F X := by
  have hw := half_pos d.positive
  obtain ⟨L,hL⟩ := isometry_linear hw (hop_isometry hw h.center h.left h.right
    (h.incoming.untwisted hq) (h.outgoing.untwisted hq))
  refine ⟨{ toFun := fun X i => L X (true,i)
            map_add' := fun X Y => by rw [map_add]; rfl
            map_smul' := fun c X => by rw [map_smul]; rfl },fun X => ?_⟩
  funext i
  exact congrFun (hL X) (true,i)

theorem LinkFit.phase (h : LinkFit d q a F G H) (hq : q ≠ 0)
    (t : ℝ) (X : IsoSpinor) (i : ι) :
    F (turnDW q t X) i = phase (d.Q i) t • F X i := by
  have hw := half_pos d.positive
  let Y := turnDW q t X
  have hu := hop_transfer hw h.center h.left h.right
    (h.incoming.untwisted hq) (h.outgoing.untwisted hq) Y
  have hv := hop_transfer hw (twins_bound h.center d.Q q t) h.left h.right
    (h.incoming.test hq t) (h.outgoing.test hq t) Y
  have he := many_hop_separates d.c.r a (hu.1.symm.trans hv.1) (hu.2.symm.trans hv.2)
  have hy : turnDW q (-t) Y = X := by unfold Y; rw [← turnDW_add,neg_add_cancel,turnDW_start]
  rw [conjugateTwin,hy] at he
  exact congrFun he (true,i)

end SeedCore.V5.ChargeC
