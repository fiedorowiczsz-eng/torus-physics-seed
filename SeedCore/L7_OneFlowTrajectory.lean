import SeedCore.L6_UnifiedGatesV2

/-!
# Jedna trajektoria Diraca–Wilsona–Maxwella na ustalonej siatce

`OneFlow` wiąże równania, start i trzy prawa zachowania z tymi samymi
parametrami i tą samą funkcją czasu. Wariant B ustala `m = h`, `r = q = 1`.
Globalne istnienie na każdej siatce z osobna pozostawia otwartą granicę PDE.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_OneFlowTrajectory

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L3_LatticeHodge SeedCore.L6_UnifiedGates
open SeedCore.L6_UnifiedGatesV2

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

structure OneFlow (m r q : ℝ) (b : ScalarField n) (s₀ : State n)
    (s : ℝ → State n) : Prop where
  start : s 0 = s₀
  dyn : DiracMaxwellDynamics m r q
    (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2)
  gauss : ∀ t, gaussDW q b (s t).1 (s t).2.2 = 0
  norm : ∀ t, (∑ x : Sites n, diracDensity ((s t).1 x)) = ∑ x : Sites n, diracDensity (s₀.1 x)
  energy : ∀ t, totalEnergy m r q (s t).1 (s t).2.1 (s t).2.2 =
    totalEnergy m r q s₀.1 s₀.2.1 s₀.2.2

theorem one_flow (m r q : ℝ) (b : ScalarField n) (s₀ : State n)
    (h : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃! s : ℝ → State n, OneFlow m r q b s₀ s := by
  obtain ⟨s,⟨hs,hd⟩,hu⟩ := diracMaxwell_global_well_posed m r q s₀.1 s₀.2.1 s₀.2.2
  have he : s 0 = s₀ := hs
  refine ⟨s,⟨he,hd,?_,?_,?_⟩, fun z hz => hu z ⟨hz.start,hz.dyn⟩⟩
  · intro t
    have hh := gaussDW_conserved m r q b _ _ _ hd t 0
    rw [hh,he,h]
  · intro t
    have hh := totalNorm_conserved m r q _ _ _ hd t 0
    rw [hh,he]
  · intro t
    have hh := totalEnergy_conserved m r q _ _ _ hd t 0
    rw [hh,he]

/-- Dla każdego boku co najmniej trzy start B ma dokładnie jedną trajektorię. -/
theorem one_flow_variantB (N : ℕ) (hN : N + 1 ≥ 3) :
    ∃! s : ℝ → State (uniformDims N),
      OneFlow (meshH N) 1 1 (fun _ => 2 * meshH N ^ 3)
        (sampledInitPsi N, sampledInitA N, sampledInitEB N) s :=
  one_flow _ _ _ _ _ (exact_start hN)

/-- Każdy ciąg dopuszczony przez `Base` ma na danej siatce właśnie tę trajektorię.
Identyfikacja używa jednoznaczności samego problemu początkowego. -/
theorem latticeSeq_iff_one_flow (g : Base) (N : ℕ) (hN : N + 1 ≥ 3)
    (s : ℝ → State (uniformDims N)) :
    OneFlow (meshH N) 1 1 (fun _ => 2 * meshH N ^ 3)
        (sampledInitPsi N, sampledInitA N, sampledInitEB N) s ↔ s = g.latticeSeq N := by
  have heq (u : ℝ → State (uniformDims N))
      (hu : OneFlow (meshH N) 1 1 (fun _ => 2 * meshH N ^ 3)
        (sampledInitPsi N, sampledInitA N, sampledInitEB N) u) : u = g.latticeSeq N :=
    (diracMaxwell_global_well_posed (meshH N) 1 1 (sampledInitPsi N)
      (sampledInitA N) (sampledInitEB N)).unique
      ⟨hu.start,hu.dyn⟩ ⟨g.lattice_init N,g.lattice_solves N⟩
  refine ⟨heq s, fun hs => ?_⟩
  obtain ⟨u,hu,_⟩ := one_flow_variantB N hN
  rwa [hs, ← heq u hu]

#print axioms one_flow
#print axioms one_flow_variantB
#print axioms latticeSeq_iff_one_flow

end SeedCore.L7_OneFlowTrajectory
