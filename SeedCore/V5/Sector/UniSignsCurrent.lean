import SeedCore.V5.Sector.UniSignsFixed
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.SignLock

open SeedCore.V5.Product SeedCore.V5.Product.Flavour SeedCore.V5.SpinU SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (axis currentAligned densityAligned scalarBalanced)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q : ℝ}

theorem scale_spin (M : Mat2) (z : ℂ) (X : IsoSpinor) :
    isoActSpinor M (z • X) = z • isoActSpinor M X := by
  funext i
  simp only [Pi.smul_apply,actSpinor_apply,smul_add,smul_smul]
  rw [mul_comm (M i 0) z,mul_comm (M i 1) z]

theorem scale_hop (r : ℝ) (i : Fin 3) (z : ℂ) (X : IsoSpinor) :
    onSpin (hop r 1 i) (z • X) = z • onSpin (hop r 1 i) X := by
  funext j
  simpa only [zero_smul,add_zero] using! hop_linear r 1 i z 0 (X j) 0

theorem scalar_inner (i : Fin 2) (M : Mat2) (X Y : IsoSpinor) :
    jrInner (sign i • X) (isoActSpinor M (sign i • Y)) = jrInner X (isoActSpinor M Y) := by
  rw [scale_spin,left_scale,jrInner_smul,← mul_assoc,unit i,one_mul]

theorem scalar_bond (r : ℝ) (k : Fin 3) (M : Mat2) (X Y : IsoSpinor) (i : Fin 2) :
    jrBond r k M (sign i • X) (sign i • Y) = jrBond r k M X Y := by
  rw [jrBond,scale_hop,scalar_inner,jrBond]

theorem scalar_current (i : Fin 2) (M : Mat2) (r : ℝ) (U : Links n) (X : DoubletField n) :
    jrCurrent M r U (sign i • X) = jrCurrent M r U X := by
  funext a x
  simp only [jrCurrent,Pi.smul_apply,scalar_bond]

theorem scalar_charge (i : Fin 2) (X : IsoSpinor) : charge (sign i • X) = charge X := by
  apply color_ext
  intro K
  rw [charge_pair,charge_pair]
  exact congrArg (fun z : ℂ => -z.re) (scalar_inner i K.val X X)

variable {s : Duo n}

omit [∀ a, NeZero (n a)] in
theorem Shape.along (h : Shape s) (i : Fin 2) (x : Sites n) : Along (charge (s.1.2.2 i x)) := by
  apply (reflectC_iff _).mp
  rw [← twist_charge,← scalar_charge i (twist _),h.signs]

omit [∀ a, NeZero (n a)] in
theorem Shape.density (h : Shape s) (i : Fin 2) : densityAligned pole (s.1.2.2 i) := by
  intro x K hK
  let X := s.1.2.2 i x
  have hc : trPair (charge X).val K = -SeedCore.V5.B1Restrict.colourDensity K X :=
    charge_pair X ⟨K,hK⟩
  have hz : coord (charge X) = -SeedCore.V5.B1Restrict.colourDensity Z X :=
    charge_pair X (fromSeed pole)
  have he : trPair K Z = axis pole K := rfl
  have hw : Along (charge X) := h.along i x
  rw [hw.reconstruct,Submodule.coe_smul,trPair_smul_left,hz] at hc
  change -SeedCore.V5.B1Restrict.colourDensity Z X * trPair Z K = _ at hc
  rw [trPair_comm,he] at hc
  change SeedCore.V5.B1Restrict.colourDensity K X =
    axis pole K * SeedCore.V5.B1Restrict.colourDensity Z X
  linarith

end SeedCore.V5.SignLock
