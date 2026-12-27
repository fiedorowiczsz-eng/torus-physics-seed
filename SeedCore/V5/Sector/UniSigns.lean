import SeedCore.V5.Sector.UniPhase
import SeedCore.V5.Sector.SpinUSymplectic
import SeedCore.V5.Sector.SpinUInitial
import SeedCore.V5.Witness.PullGridJoint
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

/-- The extra constant phase on the positive flavour reverses the order
of its two chiral colours. It acts on every field of that flavour. -/
def sign (i : Fin 2) : ℂ := pol i

theorem unit : IsPhase sign := by
  intro i
  fin_cases i <;> simp [sign,pol]

theorem square (i : Fin 2) : sign i * sign i = 1 := by
  fin_cases i <;> simp [sign,pol]

def mirror (s : Duo n) : Duo n := action sign (sigma s)

def onDir (X : Dir n (Fin 2)) : Dir n (Fin 2) :=
  Flavour.tangent sign (sigmaDir X)

omit [∀ a, NeZero (n a)] in
theorem commute (s : Duo n) : sigma (action sign s) = action sign (sigma s) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  funext i x
  exact twist_smul (sign i) (s.1.2.2 i x)

omit [∀ a, NeZero (n a)] in
theorem twice : Function.Involutive (mirror (n := n)) := by
  intro s
  rw [mirror,mirror,commute,sigma_sq]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  funext i
  exact (smul_smul (sign i) (sign i) (s.1.2.2 i)).trans (by rw [square,one_smul])

omit [∀ a, NeZero (n a)] in
theorem symplectic (d : Model (Fin 2)) (s : Duo n) (X Y : Dir n (Fin 2)) :
    form d (mirror s) (onDir X) (onDir Y) = form d s X Y :=
  (preserve unit d _ _ _).trans (sigma_form d s X Y)

theorem invariant_energy {d : Model (Fin 2)} (hm : d.c.m = 0) (hr : d.c.r = 0)
    (hy : d.c.gY = 0) (s : Duo n) : energy d (mirror s) = energy d s :=
  (Flavour.invariant unit d _).trans (sigma_energy hm hr hy s)

theorem equivariance {d : Model (Fin 2)} (hm : d.c.m = 0) (hr : d.c.r = 0)
    (hy : d.c.gY = 0) {z : ℝ → Duo n} (hz : Motion d z) : Motion d (mirror ∘ z) :=
  phase_motion unit (sigma_motion hm hr hy hz)

theorem invariant_set {d : Model (Fin 2)} (hm : d.c.m = 0) (hr : d.c.r = 0)
    (hy : d.c.gY = 0) {z : ℝ → Duo n} (hz : Motion d z) {u : ℝ}
    (hi : mirror (z u) = z u) (t : ℝ) : mirror (z t) = z t :=
  congrFun ((equivariance hm hr hy hz).equality hz (t₀ := u) hi) t

end SeedCore.V5.SignLock
