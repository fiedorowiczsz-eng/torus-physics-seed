import SeedCore.L6_NonlinearCoupledContinuumGate
import SeedCore.L7_OneFlowTrajectory

/-! # Jedna trajektoria każdej kraty, niezależnie od bramki PDE

Składnik podłużny w danych początkowych ma ten sam czynnik q co źródło.
Na siatkach rozmiaru 1 i 2 zachowujemy faktyczną średnią. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_CanonicalFlow

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology

def preparedState (q : ℝ) (N : ℕ) : State (uniformDims N) :=
  (sampledInitPsi N, sampledInitA N, E0N q N)

def PhysicalGrid (q : ℝ) (N : ℕ) (s : ℝ → State (uniformDims N)) :=
  OneFlow (meshH N) 1 q (fun _ => meanN N) (preparedState q N) s

theorem unique_grid (q : ℝ) (N : ℕ) :
    ∃! s : ℝ → State (uniformDims N), PhysicalGrid q N s :=
  one_flow _ _ _ _ _ (start_grid_q q N)

def trajectory (q : ℝ) (N : ℕ) : ℝ → State (uniformDims N) :=
  (unique_grid q N).exists.choose

theorem trajectory_spec (q : ℝ) (N : ℕ) :
    OneFlow (meshH N) 1 q (fun _ => meanN N) (preparedState q N) (trajectory q N) :=
  (unique_grid q N).exists.choose_spec

theorem grid_iff (q : ℝ) (N : ℕ) (s : ℝ → State (uniformDims N)) :
    PhysicalGrid q N s ↔ s = trajectory q N :=
  ⟨fun h => (unique_grid q N).unique h (trajectory_spec q N),
   fun h => h.symm ▸ (show PhysicalGrid q N (trajectory q N) from trajectory_spec q N)⟩

theorem charge_grid {q : ℝ} (g : ChargeProblem q) : g.grid = trajectory q := by
  funext N
  have ht := trajectory_spec q N
  exact (SeedCore.L4_DiracWilsonWellPosed.diracMaxwell_global_well_posed (meshH N) 1 q
    (sampledInitPsi N) (sampledInitA N) (E0N q N)).unique
      ⟨g.start N, g.solves N⟩ ⟨ht.start, ht.dyn⟩

theorem free_grid (N : ℕ) :
    OneFlow (meshH N) 1 0 (fun _ => meanN N)
      (sampledInitPsi N, sampledInitA N, sampledInitE N) (linearWitness.grid N) := by
  have h := trajectory_spec 0 N
  rw [← charge_grid linearWitness, preparedState, E0N_zero] at h
  exact h

theorem charged_grid (N : ℕ) (hN : 2 ≤ N) :
    OneFlow (meshH N) 1 1 (fun _ => 2 * meshH N ^ 3)
      (sampledInitPsi N, sampledInitA N, sampledInitEB N) (trajectory 1 N) := by
  have h := trajectory_spec 1 N
  rw [mean_exact hN, preparedState, E0N_one] at h
  exact h

theorem gate_grid (g : GateV2) : g.latticeSeq = trajectory 1 :=
  charge_grid (fromGateV2 g)

theorem linear_all_nodes :
    AllNodes (trajectory 0) linearWitness.fields := by
  rw [← charge_grid linearWitness]
  exact linearWitness.uniform

/-- Przy pełnym starcie B i q=0 sama dynamika zachowuje defekt Gaussa. -/
theorem wrong_free_data (N : ℕ) (hN : 2 ≤ N) (s : ℝ → State (uniformDims N)) :
    ¬ OneFlow (meshH N) 1 0 (fun _ => meanN N)
      (sampledInitPsi N, sampledInitA N, sampledInitEB N) s := by
  intro h
  have hg := h.gauss 0
  rw [h.start] at hg
  exact VariantB.free_gauss_grid_false N hN _ _ hg

/-- Dosłowna granica w t=0 jest znana dla każdego q, bez dodatkowych przesłanek. -/
def start (q : ℝ) (y : Y) : Sample :=
  (contInitPsi y, fun a => contInitA a y, fun a => E0 q a y)

def blend (q : ℝ) (u v : Sample) : Sample :=
  (u.1, u.2.1, fun a => u.2.2 a + q * (v.2.2 a - u.2.2 a))

theorem blend_continuous (q : ℝ) : Continuous (fun z : Sample × Sample => blend q z.1 z.2) := by
  unfold blend
  fun_prop

theorem reconstructed_start (q : ℝ) (N : ℕ) (y : Y) :
    reconstructT (trajectory q) N 0 y =
    blend q (reconstructT linearWitness.grid N 0 y)
      (reconstructT (VariantB.path 1 1) N 0 y) := by
  unfold reconstructT
  rw [zero_div, (trajectory_spec q N).start, linearWitness.start, VariantB.path_init,
    E0N_zero, preparedState]
  refine Prod.ext rfl (Prod.ext rfl (funext fun a => ?_))
  simp only [blend, readState, E0N, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem initial_limit (q : ℝ) (y : Y) :
    Tendsto (fun N => reconstructT (trajectory q) N 0 y) atTop (𝓝 (start q y)) := by
  have hu := linearWitness.recover 0 y
  have hv : Tendsto (fun N => reconstructT (VariantB.path 1 1) N 0 y) atTop
      (𝓝 (VariantB.full.limit 1 0 y)) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    obtain ⟨j,hj⟩ := (VariantB.path_uniform 1 1).torus (VariantB.full.pde 1).joint
      (VariantB.full.limit_periodic 1) 0 ε le_rfl he
    exact ⟨j,fun N hN => hj N hN 0 (by simp) y⟩
  have h := ((blend_continuous q).tendsto _).comp (hu.prodMk_nhds hv)
  have he : linearWitness.fields 0 y = VariantB.neutral.limit 1 0 y := rfl
  simp only [Function.comp_def, he, VariantB.neutral_init, VariantB.full_init] at h
  simp only [reconstructed_start]
  exact h

end SeedCore.L7_CanonicalFlow
end

namespace SeedCore.L7_CanonicalFlow

/-! ## Audyt zależności -/

#print axioms preparedState
#print axioms PhysicalGrid
#print axioms unique_grid
#print axioms trajectory
#print axioms trajectory_spec
#print axioms grid_iff
#print axioms charge_grid
#print axioms free_grid
#print axioms charged_grid
#print axioms gate_grid
#print axioms linear_all_nodes
#print axioms wrong_free_data
#print axioms start
#print axioms blend
#print axioms blend_continuous
#print axioms reconstructed_start
#print axioms initial_limit

end SeedCore.L7_CanonicalFlow
