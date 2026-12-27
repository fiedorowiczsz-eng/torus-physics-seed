import SeedCore.V5.Sector.AxisFNeutral
import SeedCore.V5.Sector.AxisFFlux
import SeedCore.V5.YangMills.B1RestrictLayer

/-!
# Wzbudzenie przez neutralną warstwę w pełnej dynamice

Na starcie pola P i D różnią się zamianą składowych Weyla. Posługujemy
się tą zamianą tylko w danych początkowych. Nie przypisujemy jej
własności symetrii całego ruchu. W szczególności nie korzystamy z tła
potrzebnego dla pojedynczej naładowanej warstwy.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

open SeedCore.L4_DiracWilsonWellPosed (coupledInitPsi)
open SeedCore.L4_DiracWilsonConservation (gridLink_zero)

variable [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings}

def secondLayer : DiracField n := fun x => betaSpin (chargeLayer x)

theorem layer_pair : NeutralPair (n := n) chargeLayer secondLayer := by
  have hh (x : Sites n) : (chargeLayer x).2 = 0 := by
    unfold chargeLayer
    split <;> rfl
  refine ⟨⟨hh,hh⟩,fun x => add_comm _ _,?_,?_⟩
  · intro he
    have hz := congrArg (fun P : DiracField n => (P 0).1.1) he
    simp [chargeLayer, coupledInitPsi] at hz
  · intro he
    have hz := congrArg (fun D : DiracField n => (D 0).2.1) he
    simp [secondLayer, betaSpin, chargeLayer, coupledInitPsi] at hz

theorem swap_current (P : DiracField n) (q : ℝ) :
    diracWilsonCurrent 0 q 0 (fun x => betaSpin (P x)) =
      -diracWilsonCurrent 0 (-q) 0 P := by
  funext a x
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    gridLink_zero, betaSpin, Pi.neg_apply]
  ring

theorem twice_current (hu : normSq u = 1) (q : ℝ) :
    jrChargeCurrent (n := n) u 0 q (embed u q 0) (join u chargeLayer secondLayer) =
      (2*q) • diracWilsonCurrent 0 q 0 secondLayer := by
  rw [jrCharge_join hu]
  unfold secondLayer
  rw [swap_current]
  funext a x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply]
  ring

theorem layer_curl (hu : normSq u = 1) (hn : 1 < n 0) (hr : c.r = 0) (q : ℝ) :
    sourceCurl u c q (axisState (n := n) u q (join u chargeLayer secondLayer) 0 0)
      2 0 0 = -2*q := by
  let J := (-q) • diracWilsonCurrent 0 (-q) 0 (chargeLayer (n := n))
  have he : jrChargeCurrent u 0 q (embed u q 0) (join u chargeLayer secondLayer) = J - -J := by
    rw [twice_current hu]
    unfold secondLayer
    rw [swap_current]
    funext a x
    simp only [J, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.neg_apply]
    ring
  change flux (jrChargeCurrent u c.r q (embed u q 0)
    (join u chargeLayer secondLayer)) 2 0 (0 : Sites n) = _
  rw [hr,he,flux_sub,flux_neg]
  simp only [Pi.sub_apply, Pi.neg_apply, J, chargeLayer_curl hn]
  ring

/-- Znak i współczynnik dwa dotyczą rzeczywistych składowych
przeskalowanego dubletu. -/
theorem twice_scaled_current (hu : normSq u = 1) (q a : ℝ) :
    jrChargeCurrent (n := n) u 0 q (embed u q 0)
      (join u (a • chargeLayer) (a • secondLayer)) =
      (2*q) • diracWilsonCurrent 0 q 0 (a • secondLayer) := by
  have he : a • (secondLayer (n := n)) = fun x => betaSpin ((a • chargeLayer) x) := rfl
  rw [jrCharge_join hu, he, swap_current]
  funext i x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply]
  ring


end SeedCore.V5.AxisF
