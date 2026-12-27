import SeedCore.V5.YangMills.B1YMCanonical
import SeedCore.V5.YangMills.B1YMConservation

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

/-! Niezależna postać zasady Hamiltona. Testujemy energię na każdej
krzywej fizycznej. Klasę kierunków uzasadniają physical_velocity i
velocity_curve. Równanie wyznacza jednoznacznie prędkość w całej przestrzeni
stycznej, wraz z prędkością spinora. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def dynamicsVector (c : Couplings) (s : Phase n) : Variation n :=
  (s.2,(-Complex.I) • dirac c s.1,force c s.1)

theorem dynamics_velocity (c : Couplings) (s : Phase n) :
    velocity s (dynamicsVector c s) = rhs c s := by
  rw [velocity,rhs,fieldsSpeed_split]
  rfl

theorem spinArea_dirac (c : Couplings) (w : Fields n) (v : DoubletField n) :
    spinArea ((-Complex.I) • dirac c w) v = fderiv ℝ (potential c) w (spinDir v) := by
  rw [spinArea_apply,spin_variation]
  refine congrArg (fun r : ℝ => 2*r) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← jrInner_conj,Pi.smul_apply,jrInner_smul]
  simp

/-- Tożsamość ι_X ω = dH dla dowolnego kierunku próbnego. -/
theorem hamiltonian_rate (c : Couplings) {z : ℝ → Phase n} {Y : Variation n} {t : ℝ}
    (hd : HasDerivAt z (velocity (z t) Y) t) :
    HasDerivAt (fun u => hamiltonian c (z u)) (omega (z t) (dynamicsVector c (z t)) Y) t := by
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  have he := (potential_deriv c (z t).1).comp_hasDerivAt t hw
  refine ((kinetic_rate hp).add he).congr_deriv ?_
  change metric Y.2.2 (z t).2 + fderiv ℝ (potential c) (z t).1
    (tangent (z t).1 Y.1 + spinDir Y.2.1) = _
  simp only [omega,dynamicsVector,metric_comm Y.2.2 (z t).2,frameBracket_kinetic,
    force_pair,spinArea_dirac,map_add]
  ring

/-- Sformułowanie wariacyjne wykorzystuje jedynie Hamiltonian, formę
kanoniczną oraz pochodne wzdłuż krzywych przechodzących przez s. -/
def HamiltonEquation (c : Couplings) (s : Phase n) (X : Variation n) : Prop :=
  ∀ (Y : Variation n) (z : ℝ → Phase n), z 0 = s → (∀ u, Physical (z u)) →
    HasDerivAt z (velocity s Y) 0 →
    HasDerivAt (fun u => hamiltonian c (z u)) (omega s X Y) 0

theorem hamilton_equation_iff (c : Couplings) {s : Phase n} (hs : Physical s)
    (X : Variation n) :
    HamiltonEquation c s X ↔ X = dynamicsVector c s := by
  constructor
  · intro h
    apply omega_nondegenerate (s := s)
    intro Y
    obtain ⟨z,hz,hu,hd⟩ := velocity_curve hs Y
    have hh := h Y z hz hu hd
    have hv : HasDerivAt z (velocity (z 0) Y) 0 := by rw [hz]; exact hd
    have he := hamiltonian_rate c hv
    rw [hz] at he
    exact hh.unique he
  · rintro rfl Y z hz _ hd
    have hv : HasDerivAt z (velocity (z 0) Y) 0 := by rw [hz]; exact hd
    have he := hamiltonian_rate c hv
    rw [hz] at he
    exact he

theorem hamilton_unique (c : Couplings) {s : Phase n} (hs : Physical s) :
    ∃! X : Variation n, HamiltonEquation c s X := by
  exact ⟨dynamicsVector c s,(hamilton_equation_iff c hs _).mpr rfl,
    fun X => (hamilton_equation_iff c hs X).mp⟩

theorem evolves_hamilton_iff (c : Couplings) {z : ℝ → Phase n} (hu : ∀ t, Physical (z t)) :
    Evolves c z ↔ ∀ t, ∃ X : Variation n, HamiltonEquation c (z t) X ∧
      HasDerivAt z (velocity (z t) X) t := by
  constructor
  · intro hd t
    refine ⟨dynamicsVector c (z t),(hamilton_equation_iff c (hu t) _).mpr rfl,?_⟩
    rw [dynamics_velocity]
    exact hd t
  · intro h t
    obtain ⟨X,hX,hd⟩ := h t
    rw [(hamilton_equation_iff c (hu t) X).mp hX,dynamics_velocity] at hd
    exact hd

end SeedCore.V5.B1YM
