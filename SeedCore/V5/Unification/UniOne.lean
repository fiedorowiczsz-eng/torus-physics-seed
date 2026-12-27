import SeedCore.V5.Unification.UniMaxwell
import SeedCore.L5_DiracMaxwellPhysics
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

open SeedCore.V5.RadialU
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def oneState (s : State n) := frozen 0 s.1 s.2.1 s.2.2

omit [∀ a, NeZero (n a)] in
theorem one_injective : Function.Injective (oneState (n := n)) := by
  intro u v h
  exact congrArg (fun w : World n Four =>
    (SeedCore.V5.LockU.readD w.1.2.2,w.1.2.1,w.2.2)) h

/-- A nonzero background is a different momentum level. It is never
silently included in the homogeneous constraint. -/
def Level (d : Model Four) (q : ℝ) (bg : Sites n → ℝ) (s : World n Four) :=
  (∀ x, gaussSU d s x = 0) ∧ (∀ x, gaussR d s x + q * bg x = 0)

theorem level_zero (d : Model Four) (q : ℝ) (s : World n Four) :
    Level d q 0 s ↔ Law d s := by simp [Level,Law]

theorem one_gauss (c : Couplings) (b : Mode) (q : ℝ) (bg : Sites n → ℝ) (s : State n) :
    Level (quartet c b q) q bg (oneState s) ↔ gaussDW q bg s.1 s.2.2 = 0 := by
  have he (x : Sites n) : gaussR (quartet c b q) (oneState s) x + q * bg x =
      gaussDW q bg s.1 s.2.2 x := by
    rw [oneState,frozen,gaussR_lock]
    have hz : diracDensity 0 = 0 := by simp [diracDensity,normSq]
    simp only [twoSpeciesGauss,Pi.zero_apply,hz,gaussDW]
    ring
  simp only [Level,he]
  refine ⟨fun h => funext h.2,fun h => ⟨fun x => gaussSU_lock _ _ _ _ _ _ _ _ _ x,?_⟩⟩
  exact fun x => congrFun h x

theorem single_no_background (c : Couplings) (b : Mode) {q : ℝ} (hq : q ≠ 0) (s : State n)
    (hg : Law (quartet c b q) (oneState s)) : s.1 = 0 := by
  rw [← level_zero _ q,one_gauss] at hg
  exact funext (SeedCore.L5_DiracMaxwellPhysics.singleSpecies_bgZero_forces_zero q hq s.1 s.2.2 hg)

theorem one_motion (c : Couplings) (b : Mode) (q : ℝ)
    (hy : c.gY = 0) (hv : vacuum c) (z : ℝ → State n) :
    Motion (quartet c b q) (oneState ∘ z) ↔ DiracMaxwellDynamics c.m c.r q
      (fun t => (z t).1) (fun t => (z t).2.1) (fun t => (z t).2.2) := by
  let d := fun t => (z t).1
  let a := fun t => (z t).2.1
  let e := fun t => (z t).2.2
  exact (exact_Maxwell c b q hy hv (fun t => ((d t,0),a t,e t))).trans
    ((embeddedJRMaxwell_iff_twoSpecies pole_unit c.m c.r q a e (fun _ => 0) d).symm.trans
      (embedded_single_iff pole_unit c.m c.r q a e d))

theorem one_energy (c : Couplings) (b : Mode) (q : ℝ)
    (hy : c.gY = 0) (hv : vacuum c) (s : State n) :
    energy (quartet c b q) (oneState s) = totalEnergy c.m c.r q s.1 s.2.1 s.2.2 :=
  (joined_exact_energy c b q 0 s.1 s.2.1 s.2.2 hy hv pole_unit).trans
    (jrTotalEnergy_lift pole_unit c.m c.r q s)

omit [∀ a, NeZero (n a)] in
theorem one_number (c : Couplings) (b : Mode) (q : ℝ) (s : State n) :
    particles (quartet c b q) (oneState s) = ∑ x, diracDensity (s.1 x) := by
  rw [oneState,frozen,lock_particles]
  simp [diracDensity,normSq]

end SeedCore.V5.Product
