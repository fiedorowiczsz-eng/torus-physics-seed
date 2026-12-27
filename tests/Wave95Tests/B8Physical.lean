import SeedCore.V5.Green.B8Physical
import SeedCore.L6_VariantB

/-! Independent mode and physical-grid tests. -/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Checks

open SeedCore.L6_VariantB.Fourier.VariantB
open SeedCore.L5_OpticalMaxwellLattice

theorem constant_mode (x : EM) (n : ℕ) (t : ℝ) :
    (mStep (0 : Y) t)^[n] x = (x.1 - ((n:ℝ) * t) • x.2, x.2) := by
  have hz (v : Pol) : curlSq (0 : Y) v = 0 := by funext a; simp [curlSq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
    simp only [mStep, mE, mHalf, hz, smul_zero, add_zero, Prod.mk.injEq, and_true]
    module

theorem zero_spin_frequency (N n : ℕ) (r t : ℝ) (x : DiracSpinor) :
    (dStep 0 r N 0 t)^[n] x = x := by
  have hz : dFreq2 0 r N 0 = 0 := by simp [dFreq2, massN, sid, angle, freq]
  have hg (y : DiracSpinor) : dMode 0 r N 0 y = 0 := by
    simp [dMode, dGen_apply, dRhs, dHam, massN, sid, angle, freq]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [dStep, cayley, hz, hg]

theorem reversal (m r t : ℝ) (N : ℕ) (s : State (uniformDims N)) :
    splitStep m r N (-t) (splitStep m r N t s) = s := by
  rw [splitStep, splitStep, neg_div, strangStep1_time_reversible]

theorem half_safe (N : ℕ) : CFL (1/2) N (meshH N / 2) := by
  have hh := hpos N
  refine ⟨by norm_num,by norm_num,?_⟩
  rw [abs_of_pos (by positivity)]
  exact le_of_eq (by ring)

theorem half_safe_reverse (N : ℕ) : CFL (1/2) N (-(meshH N / 2)) := by
  simpa only [CFL,abs_neg] using half_safe N

theorem diagonal_excluded (N : ℕ) (c : ℝ) : ¬ CFL c N (meshH N) := by
  intro h
  have h' := h.lattice.2.1
  rw [div_self (hpos N).ne'] at h'
  norm_num at h'

theorem half_energy (m r : ℝ) (N : ℕ) (s : State (uniformDims N)) (n : ℕ) :
    let V := fun p : LinkArray (uniformDims N) × LinkArray (uniformDims N) =>
      opticalEnergy (fun _ _ => 1) (fun _ _ _ => 1) p.1 p.2
    V ((splitStep m r N (meshH N / 2))^[n] s).2 ≤ 4 * V s.2 := by
  have h := all_grid_energy m r (half_safe N) s n
  dsimp only at h ⊢
  exact h.trans_eq (by ring)

theorem neutral_all_nodes (m r T ε : ℝ) (he : 0 < ε) :
    ∃ j : ℕ, ∀ N ≥ j, ∀ t : ℝ, |t| ≤ meshH N/2 → ∀ n : ℕ, n * |t| ≤ T →
      ∀ x : X N, dist (readState N ((strangStep1 (meshH N*m) r 0 (t / meshH N))^[n]
        (sampledInitPsi N, sampledInitA N, sampledInitE N)) x)
        (neutral.limit m (n*t) (physCoord N x)) < ε := by
  obtain ⟨j,hj⟩ := exact_cfl neutral m r (1/2) T ε he
  refine ⟨j,fun N hN t ht n hn x => ?_⟩
  have h : CFL (1/2) N t := ⟨by norm_num,by norm_num,ht.trans_eq (by ring)⟩
  rw [← neutral_lattice_init m r N]
  exact (hj N hN t h n hn x).1

theorem neutral_interpolated (m r T ε : ℝ) (he : 0 < ε) :
    ∃ j : ℕ, ∀ N ≥ j, ∀ s : ℝ, |s| ≤ T → ∀ x : X N,
      dist (interpolated neutral m r N neutral.em (meshH N/2) s (readState N) x)
        (neutral.limit m s (physCoord N x)) < ε := by
  obtain ⟨j,hj⟩ := uniform_physical_time neutral m r (fun _ => neutral.em) 0
    (Filter.Eventually.of_forall fun _ _ => by simp) T ε he
  exact ⟨j,fun N hN s hs x => (hj N hN _ (half_pos (hpos N)) ⟨_,half_safe N⟩ s hs x).1⟩

end Checks
end SeedCore.V5.B8Time
