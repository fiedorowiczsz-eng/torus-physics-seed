import SeedCore.V5.Sector.JetBound
import SeedCore.V5.YangMills.B1RestrictMixed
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

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.B1Restrict (axis mixedDefect densityAligned currentAligned
  scalarBalanced densityAligned_iff currentAligned_iff mixed_inner_re
  axis_alg axis_self inFrame_higgs offdiag_zero_iff)

variable {X : Type} {A : Subalgebra ℝ (X → ℝ)} {v w : X → DiracSpinor}

theorem Dg.inner (hv : Dg A v) (hw : Dg A w) :
    Cg A (fun x => diracInner (v x) (w x)) :=
  (hv.1.pair hw.1).add (hv.2.pair hw.2)

theorem Dg.bond (hv : Dg A v) (r : ℝ) (i : Fin 3) :
    Dg A (fun x => hop r 1 i (v x)) :=
  ⟨((hv.1.pauli_apply i).scale (constantC A (-((1:ℝ):ℂ) * Complex.I))).sub
      (hv.2.scale (constantC A (r:ℂ))),
    ((hv.2.pauli_apply i).scale (constantC A (((1:ℝ):ℂ) * Complex.I))).sub
      (hv.1.scale (constantC A (r:ℂ)))⟩

theorem Cg.part_mem {v : X → ℂ} (hv : Cg A v) (i : Bool) : (fun x => part i (v x)) ∈ A := by
  cases i
  · exact hv.1
  · exact hv.2

theorem part_exact (v : ℂ) : (∀ i, part i v = 0) ↔ v = 0 := by
  refine ⟨fun h => Complex.ext (h false) (h true),?_⟩
  rintro rfl i
  cases i <;> rfl

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
theorem mixed_mem (q r : ℝ) (i : Fin 3) (x : Sites n) :
    Cg (generated q) (fun s : RadialState n => mixedDefect r s.1.1 s.1.2 i x) :=
  ((generated_spin q false x).inner ((generated_spin q true (after i x)).bond r i)).sub
    ((generated_spin q true x).inner ((generated_spin q false (after i x)).bond r i)).conj

end SeedCore.V5.Polynomial
