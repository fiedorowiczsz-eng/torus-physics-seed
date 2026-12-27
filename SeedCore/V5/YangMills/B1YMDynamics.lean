import SeedCore.V5.YangMills.B1YMEnergy
import SeedCore.V5.YangMills.B1YMKinematics

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Definicja równań z pochodnej Hamiltonianu. Używamy pędu elektrycznego
przy początku łącza oraz konwencji SEED A' = −E. Metryka kinetyczna jest
Ad-niezmiennicza. Własny człon komutatorowy elektryczności znika. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Obie siły to minus gradient całej energii potencjalnej, w tym energii JR. -/
def force (c : Couplings) (w : Fields n) : Mom n :=
  -(momentumDual (n := n)).symm ((fderiv ℝ (potential c) w).comp (tangent w))

theorem force_pair (c : Couplings) (w : Fields n) (p : Mom n) :
    metric (force c w) p = -fderiv ℝ (potential c) w (tangent w p) := by
  change momentumDual (force c w) p = _
  rw [force, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Równania U' = −i E U, Φ' = Π, Ψ' = −i H_JR Ψ. -/
def fieldsSpeed (c : Couplings) (w : Fields n) (p : Mom n) : Fields n :=
  (fun a x => linkSpeed (w.1 a x) (p.1 a x), p.2, (-Complex.I) • dirac c w)

theorem fieldsSpeed_split (c : Couplings) (w : Fields n) (p : Mom n) :
    fieldsSpeed c w p = tangent w p + spinDir ((-Complex.I) • dirac c w) := by
  simp [fieldsSpeed, tangent_apply, spinDir]

def rhs (c : Couplings) (s : Phase n) : Phase n :=
  (fieldsSpeed c s.1 s.2, force c s.1)

/-- Jedynym warunkiem na trajektorię jest układ równań różniczkowych. -/
def Evolves (c : Couplings) (z : ℝ → Phase n) : Prop :=
  ∀ t, HasDerivAt z (rhs c (z t)) t

/-- Formalna zgodność równania spinora z predykatem ewolucji JR z v4. -/
theorem evolves_jr {c : Couplings} {z : ℝ → Phase n} (h : Evolves c z) :
    jrEvolution c.m c.r c.gY (fun t => (z t).1.1)
      (fun t => asMatrices (z t).1.2.1) (fun t => (z t).1.2.2) := by
  intro t x
  have hw := ((derivative_prod_iff _ _ _).mp (h t)).1
  have hψ := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hw).2).2
  exact iso_deriv_iff.mpr (hasDerivAt_pi.mp hψ x)

end SeedCore.V5.B1YM
