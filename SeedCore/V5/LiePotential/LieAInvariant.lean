import SeedCore.V5.LiePotential.LieAFlow
import SeedCore.V5.LiePotential.LieAGauss
import SeedCore.V5.LiePotential.LieAForceRank
import SeedCore.V5.YangMills.B1RestrictOneFlow

/-!
# Niezmienniczość wśród wszystkich trajektorii

Najpierw podajemy warunek konieczny i wystarczający na
jednoznacznym rozwiązaniu zredukowanym. Następnie eliminujemy warunki
dla całej trajektorii w wybranych rodzinach danych początkowych.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (currentAligned currentAligned_pure scalarBalanced
  scalarBalanced_zero oneFlowFields plus_global)
open SeedCore.L4_DiracWilsonWellPosed (State diracMaxwell_global_well_posed)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {q : ℝ} {y : ℝ → JRState n}

/-- Ścisłe porównanie przepływów, łącznie z czasem ujemnym. -/
theorem orbit_lift_iff (hu : normSq u = 1) (hd : Reduced c u q y) :
    orbit c q (axisLift u (y 0)) = (fun t => axisLift u (y t)) ↔
      (∀ t, q = 0 ∨ RegularAligned u c.r q (y t).1 (y t).2.1) ∧
      (∀ t, scalarBalanced u c.lam c.v c.gY (y t).1) := by
  have he := dynamics_axis_regular_iff hu c q (fun t => (y t).1)
    (fun t => (y t).2.1) (fun t => (y t).2.2)
  constructor
  · intro h
    have hh := (orbit_spec c q (axisLift u (y 0))).2
    rw [h] at hh
    exact (he.mp hh).2
  · intro h
    exact ((he.mpr ⟨hd,h⟩).eq_orbit rfl).symm

theorem Reduced.lift_orbit (hd : Reduced c u q y) (hu : normSq u = 1)
    (hj : ∀ t, currentAligned u c.r (embed u q (y t).2.1) (y t).1)
    (hs : ∀ t, scalarBalanced u c.lam c.v c.gY (y t).1)
    {s : JRState n} (h0 : y 0 = s) :
    orbit c q (axisLift u s) = fun t => axisLift u (y t) := by
  have hh : Dynamics c q (fun t => axisLift u (y t)) := lift_maxwell hu hd hj hs
  exact (hh.eq_orbit (congrArg (axisLift u) h0)).symm

theorem Reduced.lift_unique (hd : Reduced c u q y) (hu : normSq u = 1)
    (hj : ∀ t, currentAligned u c.r (embed u q (y t).2.1) (y t).1)
    (hs : ∀ t, scalarBalanced u c.lam c.v c.gY (y t).1)
    (z : ℝ → Space n) :
    z 0 = axisLift u (y 0) ∧ HamiltonTrajectory c q z ↔ z = fun t => axisLift u (y t) := by
  rw [hamiltonTrajectory_iff]
  have hh : Dynamics c q (fun t => axisLift u (y t)) := lift_maxwell hu hd hj hs
  exact ⟨fun h => (global_unique c q _).unique h ⟨rfl,hh⟩, by rintro rfl; exact ⟨rfl,hh⟩⟩

theorem balance_at_minimum (hu : normSq u = 1) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (Ψ : DoubletField n) :
    scalarBalanced u c.lam c.v c.gY Ψ := by
  rw [hg]
  exact (scalarBalanced_zero hu _ _ _).mpr hv

/-- Przy q = 0 nie jest potrzebna zgodność kierunków prądu. -/
theorem zero_charge_orbit (hu : normSq u = 1) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (s : JRState n) :
    ∃ z : ℝ → JRState n, z 0 = s ∧ Reduced c u 0 z ∧
      orbit c 0 (axisLift u s) = fun t => axisLift u (z t) := by
  obtain ⟨z,⟨hz,hd⟩,_⟩ := reduced_global hu c 0 s
  refine ⟨z,hz,hd,?_⟩
  rw [← hz, orbit_lift_iff hu hd]
  exact ⟨fun _ => Or.inl rfl, fun _ => balance_at_minimum (c := c) hu hg hv _⟩

theorem plus_to_full (hu : normSq u = 1) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) {s : ℝ → State n}
    (hd : DiracMaxwellDynamics c.m c.r q (fun t => (s t).1)
      (fun t => (s t).2.1) (fun t => (s t).2.2)) :
    Dynamics c q (fun t => axisLift u (liftState u (s t))) := by
  have he : Reduced c u q (fun t => liftState u (s t)) := by
    rw [Reduced, hg]
    exact (embedded_single_iff hu c.m c.r q (fun t => (s t).2.1) (fun t => (s t).2.2)
      (fun t => (s t).1)).mpr hd
  exact lift_maxwell hu he (fun t => currentAligned_pure hu _ _ _ _)
    (fun t => balance_at_minimum (c := c) hu hg hv _)

/-- Dla danych z jednego gatunku na +q dowolny pełny start pozostaje
w sektorze. Jest to twierdzenie o ewolucji, bez postulowania prawa Gaussa. -/
theorem plus_initial_data (hu : normSq u = 1) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (q : ℝ) (s₀ : State n) :
    ∃ s : ℝ → State n, s 0 = s₀ ∧ DiracMaxwellDynamics c.m c.r q
      (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2) ∧
      orbit c q (axisLift u (liftState u s₀)) = fun t => axisLift u (liftState u (s t)) := by
  obtain ⟨s,⟨hs,hd⟩,_⟩ := diracMaxwell_global_well_posed c.m c.r q s₀.1 s₀.2.1 s₀.2.2
  exact ⟨s,hs,hd,((plus_to_full (c := c) hu hg hv (s := s) hd).eq_orbit
    (congrArg (fun y => axisLift u (liftState u y)) hs)).symm⟩

/-- Wersja z tłem b i wszystkimi warunkami OneFlow na tych samych polach. -/
theorem plus_oneFlow (hu : normSq u = 1) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (q : ℝ) (b : Sites n → ℝ) (s₀ : State n)
    (hG : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃ s : ℝ → State n, oneFlowFields c.m c.r q b s₀ s ∧
      orbit c q (axisLift u (liftState u s₀)) = (fun t => axisLift u (liftState u (s t))) ∧
      ∀ t, axisGauss u q b (orbit c q (axisLift u (liftState u s₀)) t) = 0 := by
  obtain ⟨s,⟨hs,_⟩,_⟩ := plus_global hu c.m c.r q b s₀ hG
  have he := ((plus_to_full (c := c) hu hg hv (s := s) hs.2.1).eq_orbit
    (congrArg (fun y => axisLift u (liftState u y)) hs.1)).symm
  refine ⟨s,hs,he,fun t => ?_⟩
  rw [he, axisGauss_lift hu, jrGauss_lift hu]
  exact hs.2.2.1 t

end SeedCore.V5.LieA
