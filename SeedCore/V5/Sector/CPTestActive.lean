import SeedCore.V5.Sector.CPTestGradeAxis
import SeedCore.V5.Sector.CPTestAlternating

/-!
# Dodatni świadek pełnej dynamiki capEnergy z półokresem i H

Wszystkie założenia dotyczą danych początkowych i parametrów. Przyjmujemy
m = r = gY = 0, λ ≥ 0, λ = 0 lub v² = 1. Dla każdej dopuszczalnej kraty
istnieje q > 0 z oszacowania początkowego 36A. Pełny ruch nieabelowy
jest jednoznaczny bez założenia osiowości konkurencyjnych rozwiązań.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1General (motion total regular_cap regular_wilson regular_correction
  rescale correction conjugacy scale_total global_zero)
open SeedCore.V5.B1Bridge (units dilate)
open SeedCore.V5.B1Restrict (wilsonEnergy capEnergy faceSum)
open SeedCore.V5.B1Bridge (axisState axis_physical G G_iff)
open SeedCore.V5.B1Restrict (axisLinks axisSite axis_square ad_axis_back
  gaussLaw densityAligned currentAligned scalarBalanced constantHiggs)
open SeedCore.L5_DiracMaxwellTwoSpecies (State2)
open scoped Fin.CommRing

open SeedCore.V5.B1Restrict (capSmall cap_charge_exists openBranch capSmall_open lift_iff
  scalarBalanced_zero)
open SeedCore.V5.B1General (conserved invariant_cap)

namespace Alternating

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q lam v : ℝ}

def settings (hLam : 0 ≤ lam) (v : ℝ) : Couplings := ⟨0,0,0,lam,v,hLam⟩

def path (hu : normSq u = 1) (q : ℝ) (z : ℝ → State2 n) : ℝ → Phase n :=
  fun t => (push hu q (z t)).val

structure Active (hu : normSq u = 1) (hLam : 0 ≤ lam) (v q : ℝ) (z : ℝ → State2 n) : Prop where
  initial : z 0 = data n
  maxwell : TwoFlow 0 0 q z
  halfPeriod : ∀ t, halfAxis 0 (z t) = z t
  symmetry : ∀ t, shiftH hu (half n 0) (push hu q (z t)) = push hu q (z t)
  translated : ∀ d : Sites n, d 0 = 0 → ∀ t,
    (YMShift.pull d).onData (push hu q (z t)) = push hu q (z t)
  graded : ∀ t, Grade.sigma hu (push hu q (z t)) = push hu q (z t)
  fields : motion (settings hLam v) (capEnergy q) q (path hu q z)
  unique : ∀ y : ℝ → Phase n, y 0 = (push hu q (data n)).val →
    motion (settings hLam v) (capEnergy q) q y → y = path hu q z
  constraint : ∀ t x, G q (path hu q z t) x = 0
  matter : ∀ t, 0 < ∑ x, diracDensity ((z t).1.1 x) ∧ 0 < ∑ x, diracDensity ((z t).1.2 x)
  aligned : ∀ t, densityAligned u (Weyl.jr u (z t)).1 ∧
    currentAligned u 0 (embed u q (z t).2.1) (Weyl.jr u (z t)).1 ∧
    scalarBalanced u lam v 0 (Weyl.jr u (z t)).1
  bound : ∀ t, openBranch (2*q) (z t).2.1
  excitation : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (z t).2.1 2 0 0 ≠ 0
  obstruction : ¬motion (settings hLam v) (wilsonEnergy q) q (path hu q z)

theorem active (hu : normSq u = 1) (he : Even (n 0)) (hl : 2 < n 0)
    (hLam : 0 ≤ lam) (hv : lam = 0 ∨ v ^ 2 = 1)
    (hq : q ≠ 0) (hs : capSmall u 0 0 0 q (Weyl.jr u (data n))) :
    ∃ z : ℝ → State2 n, Active hu hLam v q z := by
  obtain ⟨z,h₀,hz⟩ := (SeedCore.L5_DiracMaxwellTwoSpecies.twoSpecies_global_well_posed
    0 0 q (data n).1.1 (data n).1.2 (data n).2.1 (data n).2.2).exists
  have hi : z 0 = data n := h₀
  have hd : TwoFlow 0 0 q z := hz
  have hp : Weyl.Opposite (z 0) := by rw [hi]; exact opposite
  have hsmall : capSmall u 0 0 0 q (Weyl.jr u (z 0)) := by rwa [hi]
  have hfix : ∀ t, halfAxis 0 (z t) = z t :=
    hd.propagate (hd.halfTurn 0) (by rw [hi,fixed he])
  have hm : motion (settings hLam v) (capEnergy q) q (path hu q z) :=
    Weyl.cap hu hq hv hd hp hsmall
  have hstart : path hu q z 0 = (push hu q (data n)).val := by rw [path,hi]
  have hem := Weyl.embedded hu hd
  refine ⟨z,hi,hd,hfix,?_,?_,?_,hm,?_,?_,positive hd hi,?_,?_,fun _ hε =>
    flux_near he hl hq hd hi hε,?_⟩
  · intro t
    rw [push_halfAxis,hfix]
  · intro d hd₀ t
    have hh := hd.propagate (hd.translated d) (by rw [hi,plane_shift d hd₀])
    rw [push_translation,hh]
  · exact fun t => (Grade.fixed_push_iff hu q _).mpr (Weyl.preserved hd hp t)
  · intro y hy hy'
    exact (global_zero (regular_cap q) hq (settings hLam v) _ (push hu q (data n)).property).unique
      ⟨hy,hy'⟩ ⟨hstart,hm⟩
  · intro t x
    rw [(conserved (regular_cap q) (invariant_cap q) hq hm t 0).2.2 x,hstart]
    exact (push_gauss hu q (data n)).mpr (gauss hu q) x
  · intro t
    have hc := Weyl.preserved hd hp t
    exact ⟨Weyl.density hu hc,Weyl.aligned hu q hc,(scalarBalanced_zero hu _ _ _).mpr hv⟩
  · exact fun t => capSmall_open hsmall (jrEM_uniform_bound hu hem t)
  · intro hw
    have hz' := ((lift_iff (lam := lam) (v := v) hu hq hem).mp hw).1
    obtain ⟨t,_,_,ht⟩ := flux_near he hl hq hd hi (show (0 : ℝ) < 1 by norm_num)
    exact ht (congrFun (congrFun (congrFun (hz' t) 2) 0) 0)

theorem exists_active (hu : normSq u = 1) (he : Even (n 0)) (hl : 2 < n 0)
    (hLam : 0 ≤ lam) (hv : lam = 0 ∨ v ^ 2 = 1) :
    ∃ (q : ℝ) (z : ℝ → State2 n), 0 < q ∧
      capSmall u 0 0 0 q (Weyl.jr u (data n)) ∧ Active hu hLam v q z := by
  obtain ⟨q,hq,hs⟩ := cap_charge_exists hu 0 0 0 (Weyl.jr u (data n))
  obtain ⟨z,hz⟩ := active hu he hl hLam hv hq.ne' hs
  exact ⟨q,z,hq,hs,hz⟩

end Alternating
end SeedCore.V5.CPTest
