import SeedCore.V5.Sector.JetRates
import SeedCore.V5.Sector.JetFiniteAdjoin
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

open SeedCore.V5.JetFinite SeedCore.V5.LockU
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Non-polynomial hoppings require the circle coordinates, but no
further variables arise under repeated Lie differentiation. -/
theorem closed (c : Couplings) (b : Mode) (q : ℝ) :
    Differential (system (n := n) c b q) (generated q) := by
  apply differential_adjoin
  rintro _ ⟨i,rfl⟩
  refine ⟨label_C1 q i,?_⟩
  rw [along_label]
  exact timeLabel_mem c b q i

def position (x : Sites n) (s : RadialState n) : ℝ := s.2.2.1 x
def momentum (x : Sites n) (s : RadialState n) : ℝ := s.2.2.2 x

theorem along_position (c : Couplings) (b : Mode) (q : ℝ) (x : Sites n) :
    along (system c b q) (position x) = momentum x :=
  along_label c b q (.radius false x)

theorem position_constant {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → RadialState n}
    (hz : Solves c b q z) (u : ℝ) :
    (∀ t, (z t).2.2.1 = (z u).2.2.1) ↔ ∀ t x, momentum x (z t) = 0 := by
  have hd (t : ℝ) (x : Sites n) :
      HasDerivAt (fun w => position x (z w)) (momentum x (z t)) t := by
    rw [← along_position c b q x]
    exact hasDerivAt_along ((closed c b q) _ (generated_phi q x)).1 (hz t)
  constructor
  · intro h t x
    have e : (fun w => position x (z w)) = fun _ => position x (z u) :=
      funext fun w => congrFun (h w) x
    have hh := hd t x
    rw [e] at hh
    exact hh.unique (hasDerivAt_const _ _)
  · intro h t
    funext x
    have he (v : ℝ) : HasDerivAt (fun w => position x (z w)) 0 v := by
      rw [← h v x]
      exact hd v x
    exact is_const_of_deriv_eq_zero (fun v => (he v).differentiableAt)
      (fun v => (he v).deriv) t u

theorem world_constant {s : RadialState n} {u : ℝ} {z : ℝ → World n Four}
    {c : Couplings} {b : Mode} {q : ℝ}
    (hm : Motion (quartet c b q) z) (hi : z u = toWorld s) :
    (∀ t, (z t).1.1.2 = radialField s.2.2.1 ∧ (z t).2.1.2 = 0) ↔
      ∀ t x, momentum x (observe (z t)) = 0 := by
  obtain ⟨hz,he⟩ := locked_solution hm hi
  constructor
  · intro h t x
    change amplitude (z t).2.1.2 x = 0
    have e : radialField (0 : Sites n → ℝ) = 0 := funext fun y => by simp [radialField]
    rw [(h t).2,← e,amplitude_radial]
    rfl
  · intro h t
    have hφ := (position_constant hz u).mpr h t
    rw [he] at hφ
    have hπ : (observe (z t)).2.2.2 = 0 := funext (h t)
    have hfix : toWorld (observe (z t)) = z t := congrFun (locked_forever hm hi) t
    rw [← hfix]
    change radialField (observe (z t)).2.2.1 = _ ∧ radialField (observe (z t)).2.2.2 = 0
    rw [show (observe (z t)).2.2.1 = _ from hφ,hπ]
    exact ⟨rfl,funext fun x => by simp [radialField]⟩

end SeedCore.V5.Polynomial
