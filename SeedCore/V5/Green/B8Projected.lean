import SeedCore.V5.Green.B8PotentialOrder
import SeedCore.V5.Green.B8GreenCutoff
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

/-!
Conforming Fourier projection with no identification of opposite
Nyquist faces. All spinor and field amplitudes are allowed at input.
No further projection is applied during the evolution.
-/
open B8Green (spectralBox mem_box mem_box_neg)
abbrev Data3 := K → Initial

def band (N : ℕ) := spectralBox (N/2)
abbrev Index (N : ℕ) := {k : K // k ∈ band N}

theorem mem_neg (N : ℕ) (k : K) : -k ∈ band N ↔ k ∈ band N := mem_box_neg _ _

theorem in_band (k : K) : ∀ᶠ N in atTop, k ∈ band N := by
  have hh (i : Fin 3) : ∀ᶠ N : ℕ in atTop, (k i).natAbs ≤ N / 2 :=
    (eventually_ge_atTop (2 * (k i).natAbs)).mono fun _ h => by omega
  filter_upwards [eventually_all.mpr hh] with N hN
  exact (mem_box _ _).mpr hN

theorem injection {N : ℕ} (i j : Index N)
    (h : B8Green.residue N i.val = B8Green.residue N j.val) : i = j :=
  Subtype.ext ((B8Green.listed_of_inner (N := N) i.property).symm.trans
    ((congrArg (B8Green.balanced N) h).trans (B8Green.listed_of_inner j.property)))

theorem omitted_cost {N : ℕ} {k : K} (ho : k ∉ band N) (m r t : ℝ) :
    1 ≤ bandCost m r k ^3 * loss r N t := by
  rw [band,mem_box,not_forall] at ho
  obtain ⟨i,hi⟩ := ho
  have hn : (N:ℝ) + 1 ≤ 2 * |(k i:ℝ)| := by
    have hh : N + 1 ≤ 2 * (k i).natAbs := by omega
    have hx : ((N + 1:ℕ):ℝ) ≤ ((2 * (k i).natAbs:ℕ):ℝ) := Nat.cast_le.mpr hh
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_natAbs,
      Int.cast_abs] using hx
  have hF : (N:ℝ)+1 ≤ ‖freq k‖ := by
    refine hn.trans (le_trans ?_ (freq_abs k i))
    rw [freq,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg _)
  have he : 1 ≤ ‖freq k‖^2 * meshH N^2 := by
    rw [← mul_pow,meshH,mul_one_div]
    exact one_le_pow₀ ((one_le_div (by positivity)).mpr hF)
  exact he.trans (mul_le_mul (by linarith [(cost_pow m r k).1,sq_nonneg ‖freq k‖])
    ((spatial_le _ _).trans (le_add_of_nonneg_right (sq_nonneg _)))
    (sq_nonneg _) (pow_nonneg (zero_le_one.trans (cost_one _ _ _)) _))

def synthesis (N : ℕ) (w : K → Initial) :=
  pack N (Subtype.val : Index N → K) (Subtype.val : Index N → K)
    (fun i => (w i.val).1) (fun i => (w i.val).2)

def start (N : ℕ) (w : Data3) :=
  synthesis N fun k => ((w k).1,average N k (w k).2)

def scheme (m r : ℝ) (N : ℕ) (w : Data3) (t : ℝ) (n : ℕ) :=
  (splitStep m r N t)^[n] (start N w)

theorem evolve (m r : ℝ) (N : ℕ) (w : Data3) (t : ℝ) (n : ℕ) :
    scheme m r N w t n = synthesis N (fun k => gridState m r N k (w k) t n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scheme,Function.iterate_succ_apply',← scheme,ih,synthesis,split_pack]
    simp only [synthesis,gridState,Function.iterate_succ_apply']

def exactSeq (m : ℝ) (w : Data3) (s : ℝ) (k : K) : Observed := exactAt m k (w k) s

def approx (m r : ℝ) (N : ℕ) (w : Data3) (t : ℝ) (n : ℕ) (k : K) : Observed :=
  if k ∈ band N then gridAt m r N k (w k) t n else 0

def raw (w : Data3) (k : K) := ‖observe (freq k) (w k)‖

def weight3 (w : Data3) (k : K) := (1+‖freq k‖)^3 * raw w k

def constant (m r c T : ℝ) := polynomial T * (4 + |m| + 3*|r|)^3 * factor c

theorem constant_nonneg (m r c : ℝ) {T : ℝ} (ht : 0 ≤ T) : 0 ≤ constant m r c T := by
  unfold constant polynomial orderCost factor
  positivity

theorem projected_order {N n : ℕ} {c t T : ℝ} (h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T)
    (m r : ℝ) (w : Data3) (k : K) :
    ‖approx m r N w t n k - exactSeq m w (n*t) k‖ ≤
      constant m r c T * loss r N t * weight3 w k := by
  have ht := (abs_nonneg _).trans (clock hn)
  have hq : constant m r c T * loss r N t * weight3 w k =
      polynomial T * scaleError m r c N k (w k) t := by
    unfold scaleError constant weight3 mass raw bandCost
    ring
  rw [hq,approx,exactSeq]
  split
  · exact single_order h hn m r k _
  next ho =>
    rw [zero_sub,norm_neg]
    refine (exact_bound h.2.1 (clock hn) m k _).trans ?_
    have hp : (1+T) ≤ polynomial T := by unfold polynomial orderCost; nlinarith
    exact mul_le_mul hp (le_mul_of_one_le_left (mass_nonneg _ _ _) (omitted_cost ho _ _ _))
      (mass_nonneg _ _ _) (by linarith)

end SeedCore.V5.B8Energy
