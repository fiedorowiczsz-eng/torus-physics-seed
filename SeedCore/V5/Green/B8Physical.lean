import SeedCore.L6_LinearContinuum
import Mathlib.Tactic.Module
import SeedCore.L6_LinearGauss
import SeedCore.L5_SharpCFLAndFermatRay


/-!
Second-order propagation on a fixed Fourier support.

A third-order *uniform* defect on a bounded family of generators gives
a global second-order estimate. The step need not be an exponential,
invertible, or even linear. The bound will be used with the *actual* CN
and staggered leapfrog factors of the neutral lattice splitting.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Time
open NormedSpace
open SeedCore.L6_LinearContinuum.Fourier

section Algebra
variable {B : Type} [NormedRing B] [NormOneClass B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- The factor 1/6 is unnecessary for a uniform second-order bound. -/
theorem exp_remainder (X : B) :
    ‖exp X - (1 + X + (1/2 : ℝ) • X^2)‖ ≤ ‖X‖^3 * Real.exp ‖X‖ := by
  have he := (hasSum_nat_add_iff' 3).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) X)
  have he' : HasSum (fun n : ℕ => ((Nat.factorial (n+3) : ℝ)⁻¹) • X^(n+3))
      (exp X - (1 + X + (1/2 : ℝ) • X^2)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at he ⊢
    exact he
  rw [Real.exp_eq_exp_ℝ]
  refine he'.norm_le_of_bounded
    ((exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).mul_left (‖X‖^3)) fun n => ?_
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  have hi : ((Nat.factorial (n+3) : ℝ)⁻¹) ≤ (Nat.factorial n : ℝ)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n 3)
  refine (mul_le_mul hi (norm_pow_le X (n+3)) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

end Algebra

section Space
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def quadratic (G : E →L[ℂ] E) (t : ℝ) (x : E) : E :=
  x + t • G x + (t^2/2 : ℝ) • G (G x)

variable [CompleteSpace E] [Nontrivial E]

theorem flow_quadratic (G : E →L[ℂ] E) {t g : ℝ} (ht : |t| ≤ 1) (hg : ‖G‖ ≤ g)
    (x : E) :
    ‖flow G t x - quadratic G t x‖ ≤ (g^3 * Real.exp g) * |t|^3 * ‖x‖ := by
  have h0 := (norm_nonneg G).trans hg
  have hq : quadratic G t x =
      (1 + t • G + (1/2 : ℝ) • (t • G)^2 : E →L[ℂ] E) x := by
    simp only [quadratic, add_apply, one_apply_eq_self, smul_apply, smul_smul, sq,
      mul_apply_eq_comp, G.map_smul_of_tower]
    rw [show t*t/2 = (1/2:ℝ)*(t*t) by ring]
  rw [flow, hq, ← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right
    ((exp_remainder _).trans ?_) (norm_nonneg x))
  rw [norm_smul, Real.norm_eq_abs]
  have h : |t| * ‖G‖ ≤ g := (mul_le_of_le_one_left (norm_nonneg G) ht).trans hg
  calc
    _ ≤ (|t| *g)^3 * Real.exp g := by gcongr
    _ = _ := by ring

/-- Uniform local defect and growth constants. -/
def defect (g c : ℝ) : ℝ := c + g^3 * Real.exp g

def rate (T g c b : ℝ) : ℝ := T * defect g c * Real.exp (T * (g + defect g c)) * b

theorem defect_nonneg {g c : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c) : 0 ≤ defect g c := by
  unfold defect
  positivity

theorem rate_nonneg {T g c b : ℝ} (hT : 0 ≤ T) (hg : 0 ≤ g) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    0 ≤ rate T g c b := by
  unfold rate
  have := defect_nonneg hg hc
  positivity

/-- The exact flow controls the numerical iterates without an inverse estimate
in the mesh width. Time may have either sign. -/
theorem power_estimate (G : E →L[ℂ] E) (S : E → E) {g L t : ℝ}
    (hg : ‖G‖ ≤ g) (hL : 0 ≤ L) (ht : |t| ≤ 1)
    (hloc : ∀ x, ‖S x - flow G t x‖ ≤ L * |t|^3 * ‖x‖)
    (x : E) (n : ℕ) :
    ‖S^[n] x‖ ≤ Real.exp (n * |t| * (g + L)) * ‖x‖ ∧
    ‖S^[n] x - flow G (n * t) x‖ ≤
      n * L * |t|^3 * Real.exp (n * |t| * (g + L)) * ‖x‖ := by
  have hg0 := (norm_nonneg G).trans hg
  have hfs (y : E) : ‖flow G t y‖ ≤ Real.exp (|t| * g) * ‖y‖ := by
    exact (flow_size G y (le_refl |t|)).trans (by gcongr)
  have hle : Real.exp (|t| * g) + L * |t|^3 ≤ Real.exp (|t| * (g + L)) := by
    rw [mul_add, Real.exp_add]
    have h1 : |t|^3 ≤ |t| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg t) ht (show 1 ≤ 3 by decide)
    have h2 : 1 ≤ Real.exp (|t| * g) := Real.one_le_exp (by positivity)
    calc
      _ ≤ Real.exp (|t| * g) + Real.exp (|t| * g) * (L * |t|) :=
        add_le_add le_rfl ((mul_le_mul_of_nonneg_left h1 hL).trans
          (le_mul_of_one_le_left (by positivity) h2))
      _ = Real.exp (|t| * g) * (|t| * L + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have hs (y : E) : ‖S y‖ ≤ Real.exp (|t| * (g + L)) * ‖y‖ := by
    refine (norm_le_norm_sub_add (S y) (flow G t y)).trans ?_
    apply (add_le_add (hloc y) (hfs y)).trans
    rw [← add_mul, add_comm (L * |t|^3)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ,
      show ((n:ℝ)+1)*t = t + n*t by ring, flow_add,
      show ((n:ℝ)+1)*|t| *(g+L) = |t| *(g+L) + n*|t| *(g+L) by ring, Real.exp_add]
    constructor
    · rw [mul_assoc]
      exact (hs _).trans (mul_le_mul_of_nonneg_left ih.1 (by positivity))
    calc
      _ ≤ ‖S (S^[n] x) - flow G t (S^[n] x)‖ +
          ‖flow G t (S^[n] x) - flow G t (flow G (n*t) x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖S (S^[n] x) - flow G t (S^[n] x)‖ +
          ‖flow G t (S^[n] x - flow G (n*t) x)‖ := by simp only [flow, map_sub]
      _ ≤ L * |t|^3 * (Real.exp (n * |t| * (g + L)) * ‖x‖) +
          Real.exp (|t| * g) * (n * L * |t|^3 * Real.exp (n * |t| * (g + L)) * ‖x‖) :=
        add_le_add ((hloc _).trans (mul_le_mul_of_nonneg_left ih.1 (by positivity)))
          ((hfs _).trans (mul_le_mul_of_nonneg_left ih.2 (by positivity)))
      _ ≤ Real.exp (|t| * (g + L)) * (L * |t|^3 * (Real.exp (n * |t| * (g + L)) * ‖x‖)) +
          Real.exp (|t| * (g + L)) * (n * L * |t|^3 * Real.exp (n * |t| * (g + L)) * ‖x‖) := by
        apply add_le_add (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity)))
        gcongr
        exact le_add_of_nonneg_right hL
      _ = _ := by ring

theorem second_order (G : E →L[ℂ] E) (S : E → E) {T g c t b : ℝ}
    (hg : ‖G‖ ≤ g) (hc : 0 ≤ c) (ht : |t| ≤ 1)
    (hloc : ∀ x, ‖S x - quadratic G t x‖ ≤ c * |t|^3 * ‖x‖)
    (x : E) (hx : ‖x‖ ≤ b) (n : ℕ) (hn : n * |t| ≤ T) :
    ‖S^[n] x - flow G (n * t) x‖ ≤ rate T g c b * t^2 := by
  have hg0 := (norm_nonneg G).trans hg
  have h0 := defect_nonneg hg0 hc
  have hT : 0 ≤ T := le_trans (by positivity) hn
  have hb : 0 ≤ b := (norm_nonneg _).trans hx
  have h1 (y : E) : ‖S y - flow G t y‖ ≤ defect g c * |t|^3 * ‖y‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (quadratic G t y) _).trans ?_
    rw [norm_sub_rev (quadratic _ _ _), defect, add_mul, add_mul]
    exact add_le_add (hloc _) (flow_quadratic _ ht hg _)
  apply (power_estimate G S hg h0 ht h1 x n).2.trans
  calc
    _ = rate (n * |t|) g c ‖x‖ * t^2 := by
      unfold rate
      rw [pow_succ |t| 2, sq_abs]
      ring
    _ ≤ _ := by unfold rate; gcongr

end Space
end SeedCore.V5.B8Time
end



/-!
Physical-time modal versions of both factors. No lower bound on momentum,
discrete frequency, shell mass, or spacing is needed for either identity.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time

open SeedCore.L0_Seed SeedCore.L4_DiracWilsonMaxwell SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

section Cayley
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Cayley step for an invariant block with squared generator −b. -/
def cayley (G : E →L[ℂ] E) (b t : ℝ) (x : E) : E :=
  (1 + t^2*b/4)⁻¹ • ((1 - t^2*b/4) • x + t • G x)

theorem cayley_midpoint (G : E →L[ℂ] E) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ x, G (G x) = (-b) • x) (t : ℝ) (x : E) :
    cayley G b t x - (t/2) • G (cayley G b t x) = x + (t/2) • G x := by
  have hn : (1 + t^2*b/4) ≠ 0 := by positivity
  unfold cayley
  rw [G.map_smul_of_tower, smul_comm (t/2 : ℝ), ← smul_sub, inv_smul_eq_iff₀ hn,
    map_add, G.map_smul_of_tower, G.map_smul_of_tower, hs]
  module

theorem cayley_remainder (G : E →L[ℂ] E) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ x, G (G x) = (-b) • x) (t : ℝ) (x : E) :
    (1 + t^2*b/4) • (cayley G b t x - quadratic G t x) =
      (t^3/4) • G (G (G x)) + (t^4/8) • G (G (G (G x))) := by
  have hn : (1 + t^2*b/4) ≠ 0 := by positivity
  rw [smul_sub, cayley, smul_inv_smul₀ hn, quadratic, hs (G (G x)), hs (G x), hs x]
  module

def cayleyCost (g : ℝ) : ℝ := g^3/4 + g^4/8

theorem cayley_defect (G : E →L[ℂ] E) {b t g : ℝ} (hb : 0 ≤ b)
    (hs : ∀ x, G (G x) = (-b) • x) (ht : |t| ≤ 1) (hg : ‖G‖ ≤ g) (x : E) :
    ‖cayley G b t x - quadratic G t x‖ ≤ cayleyCost g * |t|^3 * ‖x‖ := by
  have hg0 := (norm_nonneg G).trans hg
  have hop (y : E) : ‖G y‖ ≤ g * ‖y‖ :=
    (G.le_opNorm y).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have h3 : ‖G (G (G x))‖ ≤ g^3 * ‖x‖ := by
    refine (hop _).trans ?_
    rw [show g^3 * ‖x‖ = g * (g * (g * ‖x‖)) by ring]
    exact mul_le_mul_of_nonneg_left ((hop _).trans (mul_le_mul_of_nonneg_left (hop _) hg0)) hg0
  have h4 : ‖G (G (G (G x)))‖ ≤ g^4 * ‖x‖ := by
    rw [pow_succ', mul_assoc]
    exact (hop _).trans (mul_le_mul_of_nonneg_left h3 hg0)
  have hpow : |t|^4 ≤ |t|^3 := pow_le_pow_of_le_one (abs_nonneg t) ht (by decide)
  calc
    _ ≤ ‖(1 + t^2*b/4) • (cayley G b t x - quadratic G t x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
    _ ≤ ‖(t^3/4) • G (G (G x))‖ + ‖(t^4/8) • G (G (G (G x)))‖ := by
      rw [cayley_remainder G hb hs]; exact norm_add_le _ _
    _ ≤ |t|^3/4 * (g^3 * ‖x‖) + |t|^3/8 * (g^4 * ‖x‖) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (show (0:ℝ)<4 by norm_num),
        abs_of_pos (show (0:ℝ)<8 by norm_num)]
      gcongr
    _ = _ := by unfold cayleyCost; ring

end Cayley

def dMode (m r : ℝ) (N : ℕ) (k : K) := dGen (massN m r N k) (sid N k)
def dFreq2 (m r : ℝ) (N : ℕ) (k : K) : ℝ :=
  (∑ a, sid N k a ^ 2) + massN m r N k ^ 2
def dSize (m r : ℝ) (k : K) : ℝ := ‖dGen m (freq k)‖ + dErr r k
def dStep (m r : ℝ) (N : ℕ) (k : K) (t : ℝ) :=
  cayley (dMode m r N k) (dFreq2 m r N k) t

theorem dSize_bound (m r : ℝ) (N : ℕ) (k : K) : ‖dMode m r N k‖ ≤ dSize m r k := by
  refine (norm_le_norm_sub_add _ (dGen m (freq k))).trans ?_
  unfold dSize
  rw [add_comm]
  exact add_le_add_right ((d_bound m r N k).trans (mul_le_of_le_one_right (dErr_nonneg r k) (hle N))) _

theorem dFreq_nonneg (m r : ℝ) (N : ℕ) (k : K) : 0 ≤ dFreq2 m r N k := by
  unfold dFreq2
  positivity

theorem d_square (m r : ℝ) (N : ℕ) (k : K) (x : DiracSpinor) :
    dMode m r N k (dMode m r N k x) = (-dFreq2 m r N k) • x := by
  rw [dMode, d_gen_sq, neg_smul, neg_smul, Complex.coe_smul]
  rfl

theorem d_midpoint (m r : ℝ) (N : ℕ) (k : K) (t : ℝ) (x : DiracSpinor) :
    dStep m r N k t x - (t/2) • dMode m r N k (dStep m r N k t x) =
    x + (t/2) • dMode m r N k x :=
  cayley_midpoint _ (dFreq_nonneg m r N k) (d_square m r N k) t x

def dCost (T m r : ℝ) (k : K) (x : DiracSpinor) :=
  rate T (dSize m r k) (cayleyCost (dSize m r k)) ‖x‖

theorem d_time (m r : ℝ) (N : ℕ) (k : K) (x : DiracSpinor) {t T : ℝ} (ht : |t| ≤ 1)
    (n : ℕ) (hn : n * |t| ≤ T) :
    ‖(dStep m r N k t)^[n] x - flow (dMode m r N k) (n * t) x‖ ≤ dCost T m r k x * t^2 := by
  have hg := dSize_bound m r N k
  have hg0 := (norm_nonneg _).trans hg
  exact second_order _ _ hg (by unfold cayleyCost; positivity) ht
    (cayley_defect _ (dFreq_nonneg m r N k) (d_square m r N k) ht hg) _ le_rfl _ hn

def mSize (k : K) : ℝ := ‖mGen (freq k)‖ + mErr k
def mMode (N : ℕ) (k : K) := mGen (sim N k)
def mHalf (t : ℝ) (x : EM) : Pol := x.1 - (t/2) • x.2
def mE (p : Y) (t : ℝ) (x : EM) : Pol := x.2 + t • curlSq p (mHalf t x)
def mStep (p : Y) (t : ℝ) (x : EM) : EM := (mHalf t x - (t/2) • mE p t x, mE p t x)

theorem mSize_bound (N : ℕ) (k : K) : ‖mMode N k‖ ≤ mSize k := by
  refine (norm_le_norm_sub_add _ (mGen (freq k))).trans ?_
  unfold mSize
  rw [add_comm]
  exact add_le_add_right ((m_bound N k).trans (mul_le_of_le_one_right (mErr_nonneg k)
    (pow_le_one₀ (hpos N).le (hle N)))) _

theorem curl_sq_sub (p : Y) (a e : Pol) (s : ℝ) :
    curlSq p (a - s • e) = curlSq p a - s • curlSq p e := by
  have h := congrArg Prod.snd (show mGen p ((a,0) - s • ((e,0) : EM)) =
      mGen p (a,0) - s • mGen p (e,0) by rw [map_sub, ContinuousLinearMap.map_smul_of_tower])
  exact h

theorem m_remainder (p : Y) (t : ℝ) (x : EM) :
    mStep p t x - quadratic (mGen p) t x = ((t^3/4) • curlSq p x.2, 0) := by
  have hneg : curlSq p (-x.2) = -curlSq p x.2 :=
    congrArg Prod.snd (map_neg (mGen p) ((x.2,0) : EM))
  apply Prod.ext <;>
    simp only [mStep, mE, mHalf, quadratic, mGen_apply, mRhs,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      curl_sq_sub, hneg] <;> module

theorem m_defect (N : ℕ) (k : K) (t : ℝ) (x : EM) :
    ‖mStep (sim N k) t x - quadratic (mMode N k) t x‖ ≤ mSize k/4 * |t|^3 * ‖x‖ := by
  have h0 := (norm_nonneg _).trans (mSize_bound N k)
  have h : ‖curlSq (sim N k) x.2‖ ≤ mSize k * ‖x‖ := by
    refine (norm_snd_le (mMode N k (x.2,0))).trans ?_
    refine ((mMode N k).le_opNorm _).trans ?_
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact mul_le_mul (mSize_bound N k) (norm_snd_le x) (norm_nonneg _) h0
  rw [mMode, m_remainder, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
    Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (show (0:ℝ)<4 by norm_num)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |t|^3 / 4)).trans_eq ?_
  ring

def mCost (T : ℝ) (k : K) (b : ℝ) := rate T (mSize k) (mSize k/4) b

theorem m_time (N : ℕ) (k : K) (x : EM) {t T b : ℝ} (hx : ‖x‖ ≤ b) (ht : |t| ≤ 1)
    (n : ℕ) (hn : n * |t| ≤ T) :
    ‖(mStep (sim N k) t)^[n] x - flow (mMode N k) (n * t) x‖ ≤ mCost T k b * t^2 := by
  have h0 := (norm_nonneg _).trans (mSize_bound N k)
  exact second_order _ _ (mSize_bound N k) (by positivity) ht
    (m_defect N k t) _ hx _ hn

end SeedCore.V5.B8Time
end


/-!
Intertwining the physical-time mode updates with the unmodified SEED
Strang–Crank–Nicolson–Yee step. No claim about nonzero charge is used.
-/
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


theorem spin_affine (N : ℕ) (k : ι → K) (u v : ι → DiracSpinor) (c : ℝ) :
    onSpin N k (fun i => u i + c • v i) = onSpin N k u + c • onSpin N k v := by
  have h (i : ι) : gridSpin N (k i) (u i + c • v i) =
      gridSpin N (k i) (u i) + c • gridSpin N (k i) (v i) := by
    funext x
    simp only [gridSpin, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (planeWave (k i) x) c]
  simp only [onSpin, h, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add,
    smul_comm (spinScale N) c]

theorem spin_sub (N : ℕ) (k : ι → K) (u v : ι → DiracSpinor) (c : ℝ) :
    onSpin N k (fun i => u i - c • v i) = onSpin N k u - c • onSpin N k v := by
  simpa only [neg_smul, sub_eq_add_neg] using spin_affine N k u v (-c)

/-- The factor h from the spatial generator cancels the 1/h in lattice time. -/
theorem cn_scaled (m r t : ℝ) (N : ℕ) (A : LinkArray (uniformDims N))
    (k : ι → K) (u : ι → DiracSpinor) :
    (Complex.I * (((t / meshH N / 2 : ℝ)) : ℂ)) •
      diracWilsonH (meshH N*m) r 0 A (onSpin N k u) =
      -((t/2) • onSpin N k (fun i => dMode m r N (k i) (u i))) := by
  have h : (-Complex.I) • diracWilsonH (meshH N*m) r 0 A (onSpin N k u) =
      meshH N • onSpin N k (fun i => dMode m r N (k i) (u i)) := by
    rw [onSpin, diracWilsonH_smul, dirac_sum, smul_comm (-Complex.I), onSpin,
      smul_comm (meshH N) (spinScale N)]
    apply congrArg (fun w : DiracField (uniformDims N) => spinScale N • w)
    rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => funext fun x => d_grid m r N (k i) (u i) A x
  have hc : t / meshH N / 2 * meshH N = t / 2 := by
    have := (hpos N).ne'
    field_simp
  rw [show Complex.I * ((t / meshH N / 2 : ℝ) : ℂ) =
      -(((t / meshH N / 2 : ℝ) : ℂ) * -Complex.I) by ring,
    neg_smul, mul_smul, h, Complex.coe_smul, smul_smul, hc]

theorem cn_onSpin (m r t : ℝ) (N : ℕ) (A : LinkArray (uniformDims N))
    (k : ι → K) (u : ι → DiracSpinor) :
    cnStep (meshH N*m) r 0 (t / meshH N) A (onSpin N k u) =
    onSpin N k (fun i => dStep m r N (k i) t (u i)) := by
  symm
  apply cnStep_unique
  let w := fun i => dStep m r N (k i) t (u i)
  let G := fun (v : ι → DiracSpinor) i => dMode m r N (k i) (v i)
  simp only [cnLeftOp, cnRightOp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply, diracWilsonHLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [cn_scaled, cn_scaled, ← sub_eq_add_neg, sub_neg_eq_add, ← spin_sub N k w (G w),
    ← spin_affine N k u (G u)]
  exact congrArg (onSpin N k) (funext fun i => d_midpoint m r N (k i) t (u i))

theorem link_affine (N : ℕ) (k : κ → K) (u v : κ → Pol) (c d : ℝ) :
    onLink N c k (fun i => u i + d • v i) = onLink N c k u + d • onLink N c k v := by
  have h (i : κ) : gridLinkMode N (k i) (u i + d • v i) =
      gridLinkMode N (k i) (u i) + d • gridLinkMode N (k i) (v i) := by
    funext a x
    simp only [Pi.add_apply, Pi.smul_apply, gridLink_eval, atLink, add_mul, Complex.add_re,
      Complex.real_smul, mul_assoc, Complex.re_ofReal_mul, smul_eq_mul]
  simp only [onLink, h, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_comm c d]

theorem link_half (N : ℕ) (k : κ → K) (a e : κ → Pol) (t : ℝ) :
    onLink N (meshH N) k a - (t/meshH N/2) • onLink N (meshH N^2) k e =
      onLink N (meshH N) k (fun i => a i - (t/2) • e i) := by
  have h : onLink N (meshH N) k (fun i => a i - (t/2) • e i) =
      onLink N (meshH N) k a - (t/2) • onLink N (meshH N) k e := by
    simpa only [neg_smul, sub_eq_add_neg] using link_affine N k a e (meshH N) (-(t/2))
  rw [h, onLink, onLink, onLink, smul_smul, smul_smul]
  have hc : t/meshH N/2 * meshH N^2 = t/2 * meshH N := by
    have := (hpos N).ne'
    field_simp
  rw [hc]

theorem link_kick (N : ℕ) (k : κ → K) (a e : κ → Pol) (t : ℝ) :
    onLink N (meshH N^2) k e + (t/meshH N) • magnetic (onLink N (meshH N) k a) =
      onLink N (meshH N^2) k (fun i => e i + t • curlSq (sim N (k i)) (a i)) := by
  rw [link_affine, onLink, onLink, magnetic_scale, magnetic_sum, onLink]
  simp only [m_grid, ← Finset.smul_sum, smul_smul]
  have hc : t/meshH N * (meshH N * meshH N^2) = t * meshH N^2 := by
    have := (hpos N).ne'
    field_simp
  rw [hc]

def pack (N : ℕ) (kd : ι → K) (km : κ → K) (u : ι → DiracSpinor) (v : κ → EM) :
    State (uniformDims N) :=
  (onSpin N kd u, onLink N (meshH N) km (fun i => (v i).1),
   onLink N (meshH N^2) km (fun i => (v i).2))

def splitStep (m r : ℝ) (N : ℕ) (t : ℝ) : State (uniformDims N) → State (uniformDims N) :=
  strangStep1 (meshH N * m) r 0 (t / meshH N)

theorem split_zero (m r : ℝ) (N : ℕ) (t : ℝ) (s : State (uniformDims N)) :
    splitStep m r N t s =
    let a := s.2.1 - (t / meshH N / 2) • s.2.2
    let e := s.2.2 + (t / meshH N) • magnetic a
    (cnStep (meshH N * m) r 0 (t / meshH N) a s.1, a - (t / meshH N / 2) • e, e) := by
  simp only [splitStep, strangStep1, zero_mul, sub_zero]
  rfl

/-- Exact conjugacy of one *full* split step on the image of the Fourier synthesis.
The map into the lattice is allowed to be non-injective. -/
theorem split_pack (m r : ℝ) (N : ℕ) (t : ℝ) (kd : ι → K) (km : κ → K)
    (u : ι → DiracSpinor) (v : κ → EM) :
    splitStep m r N t (pack N kd km u v) =
      pack N kd km (fun i => dStep m r N (kd i) t (u i))
        (fun i => mStep (sim N (km i)) t (v i)) := by
  rw [split_zero]
  simp only [pack, cn_onSpin, link_half, link_kick]
  rfl

def discrete (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (t : ℝ) (n : ℕ) :=
  (splitStep m r N t)^[n] (d.lattice m r N v 0)

def psiStep (d : Data ι κ) (m r : ℝ) (N : ℕ) (t : ℝ) (n : ℕ) (i : ι) :=
  (dStep m r N (d.kd i) t)^[n] (d.spin i)

def fieldStep (d : Data ι κ) (N : ℕ) (v : κ → EM) (t : ℝ) (n : ℕ) (i : κ) :=
  (mStep (sim N (d.km i)) t)^[n] (v i)

theorem intertwining (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (t : ℝ) (n : ℕ) :
    discrete d m r N v t n =
      pack N d.kd d.km (psiStep d m r N t n) (fieldStep d N v t n) := by
  induction n with
  | zero => exact d.lattice_init m r N v
  | succ n ih =>
    rw [discrete, Function.iterate_succ_apply', ← discrete, ih, split_pack]
    refine congrArg₂ (pack N d.kd d.km) (funext fun i => ?_) (funext fun i => ?_)
    · exact (Function.iterate_succ_apply' (dStep m r N (d.kd i) t) n (d.spin i)).symm
    · exact (Function.iterate_succ_apply' (mStep (sim N (d.km i)) t) n (v i)).symm

theorem discrete_gauss (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (t : ℝ)
    (n : ℕ) (bg : ScalarField (uniformDims N)) :
    let a := discrete d m r N v t n
    let z := d.lattice m r N v 0
    gaussDW 0 bg a.1 a.2.2 = gaussDW 0 bg z.1 z.2.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [discrete, Function.iterate_succ_apply', ← discrete]
    exact (strangStep1_gauss_exact (meshH N*m) r 0 (t / meshH N) bg
      (discrete d m r N v t n)).trans ih

end SeedCore.V5.B8Time
end


/-!
Physical readout estimates. Constants depend on the given finite lists of
frequencies and amplitudes, the mass, the Wilson coefficient and time horizon,
but on neither N nor the time step. No estimates are taken in a changing
basis of Fourier coefficients.
-/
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


theorem read_pack (N : ℕ) (kd : ι → K) (km : κ → K) (u : ι → DiracSpinor) (v : κ → EM)
    (x : X N) :
    readState N (pack N kd km u v) x =
      (sumSpin kd u (physCoord N x),
        across N km (fun i => (v i).1) (physCoord N x),
        across N km (fun i => (v i).2) (physCoord N x)) :=
  read_grid N kd km (fun _ => u) (fun _ => v) 0 x

theorem centered_pack (N : ℕ) (kd : ι → K) (km : κ → K) (u : ι → DiracSpinor) (v : κ → EM)
    (x : X N) :
    centeredRead N (pack N kd km u v) x =
      (sumSpin kd u (physCoord N x),
        averaged N km (fun i => (v i).1) (physCoord N x),
        averaged N km (fun i => (v i).2) (physCoord N x)) :=
  read_average N kd km (fun _ => u) (fun _ => v) 0 x

theorem compare_links (N : ℕ) (k : κ → K) (v u : κ → Pol) (y : Y) (a : Fin 3)
    (C : κ → ℝ) (δ : ℝ) (h : ∀ i, ‖v i - u i‖ ≤ C i * δ) :
    |across N k v y a - across N k u y a| ≤ (∑ i, C i) * δ ∧
    |averaged N k v y a - averaged N k u y a| ≤ (∑ i, C i) * δ := by
  constructor
  · rw [across, across, sumLink, sumLink, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (link_nonexpanding _ _ _ _ _).trans (h i))
  · rw [averaged, averaged, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      ((link_nonexpanding _ _ _ _ _).trans (h i))

def timeSpin (d : Data ι κ) (T m r : ℝ) : ℝ := ∑ i, dCost T m r (d.kd i) (d.spin i)
def timeEM (d : Data ι κ) (T : ℝ) (D : κ → ℝ) : ℝ :=
  ∑ i, mCost T (d.km i) (‖d.em i‖ + |D i|)
def timeCost (d : Data ι κ) (T m r : ℝ) (D : κ → ℝ) : ℝ :=
  max (timeSpin d T m r) (timeEM d T D)

theorem corrected_size (N : ℕ) (x y : EM) (D : ℝ) (h : ‖x - y‖ ≤ D * meshH N^2) :
    ‖x‖ ≤ ‖y‖ + |D| := by
  rw [add_comm]
  apply (norm_le_norm_sub_add x y).trans
  refine add_le_add (h.trans ?_) le_rfl
  exact (mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hpos N).le (hle N)))

/-- Time error, measured in the physical variables at all grid points.
Both the direct and the reconstructed midpoint-to-node readouts are allowed. -/
theorem time_error (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ 1) (n : ℕ)
    (hn : n * |t| ≤ T) (x : X N) :
    let a := discrete d m r N v t n
    let b := d.lattice m r N v (n*t / meshH N)
    dist (readState N a x) (readState N b x) ≤ timeCost d T m r D * t^2 ∧
    dist (centeredRead N a x) (centeredRead N b x) ≤ timeCost d T m r D * t^2 := by
  let c (i : κ) := mCost T (d.km i) (‖d.em i‖ + |D i|)
  let y := physCoord N x
  let w := fieldStep d N v t n
  let z := d.fieldN N v (n*t)
  have he (i : κ) : ‖w i - z i‖ ≤ c i * t^2 :=
    m_time N (d.km i) (v i) (corrected_size N _ _ _ (h i)) ht n hn
  have ha (a : Fin 3) := compare_links N d.km (fun i => (w i).1) (fun i => (z i).1)
    y a c (t^2) (fun i => (norm_fst_le (w i - z i)).trans (he i))
  have hb (a : Fin 3) := compare_links N d.km (fun i => (w i).2) (fun i => (z i).2)
    y a c (t^2) (fun i => (norm_snd_le (w i - z i)).trans (he i))
  have hs := spin_nonexpanding d.kd (psiStep d m r N t n) (d.psiN m r N (n*t)) y
    (fun i => dCost T m r (d.kd i) (d.spin i)) (t^2)
    (fun i => d_time m r N (d.kd i) (d.spin i) ht n hn)
  dsimp only
  rw [intertwining, read_pack, centered_pack, Data.lattice, read_grid, read_average, timeCost,
    max_mul_of_nonneg _ _ (sq_nonneg t)]
  constructor
  · rw [Prod.dist_eq]
    exact max_le_max hs (pair_dist (fun a => (ha a).1) (fun a => (hb a).1))
  · rw [Prod.dist_eq]
    exact max_le_max hs (pair_dist (fun a => (ha a).2) (fun a => (hb a).2))

def spaceCost (d : Data ι κ) (T m r : ℝ) (D : κ → ℝ) : ℝ :=
  max (d.CD m r T) (d.CR T D)

def centeredCost (d : Data ι κ) (T m r : ℝ) (D : κ → ℝ) : ℝ :=
  max (d.CD m r T) (d.CA T D)

theorem clock {t T : ℝ} {n : ℕ} (hn : n * |t| ≤ T) : |(n:ℝ)*t| ≤ T := by
  rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]

theorem joint_raw (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ 1)
    (n : ℕ) (hn : n * |t| ≤ T) (x : X N) :
    dist (readState N (discrete d m r N v t n) x) (d.limit m (n*t) (physCoord N x)) ≤
      timeCost d T m r D * t^2 + spaceCost d T m r D * meshH N :=
  (dist_triangle _ _ _).trans (add_le_add (time_error d m r N v D h ht n hn x).1
    (d.rates m r N v D h (clock hn) x).total)

/-- The spatial loss in the potential and electric components disappears after
the symmetric link readout, for *any* Wilson coefficient. -/
theorem joint_fields (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ 1)
    (n : ℕ) (hn : n * |t| ≤ T) (x : X N) :
    let a := discrete d m r N v t n
    dist (readState N a x).2 (d.midTarget m N (n*t) (physCoord N x)) ≤
        timeCost d T m r D * t^2 + d.CM T D * meshH N^2 ∧
    dist (centeredRead N a x).2 (d.limit m (n*t) (physCoord N x)).2 ≤
        timeCost d T m r D * t^2 + d.CA T D * meshH N^2 := by
  have hs := (d.rates m r N v D h (clock hn) x).maxwell
  have ht' := time_error d m r N v D h ht n hn x
  have hu := ht'.1
  have hw := ht'.2
  rw [Prod.dist_eq] at hu hw
  exact ⟨(dist_triangle _ _ _).trans (add_le_add (max_le_iff.mp hu).2 hs.1),
    (dist_triangle _ _ _).trans (add_le_add (max_le_iff.mp hw).2 hs.2.1)⟩

/-- At r=0 all components are second order with centered readout. -/
theorem joint_quadratic (d : Data ι κ) (m : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ 1)
    (n : ℕ) (hn : n * |t| ≤ T) (x : X N) :
    dist (centeredRead N (discrete d m 0 N v t n) x) (d.limit m (n*t) (physCoord N x)) ≤
      timeCost d T m 0 D * t^2 + centeredCost d T m 0 D * meshH N^2 := by
  refine (dist_triangle _ _ _).trans (add_le_add (time_error d m 0 N v D h ht n hn x).2 ?_)
  rw [Prod.dist_eq, centeredCost, max_mul_of_nonneg _ _ (sq_nonneg _)]
  exact max_le_max (d.no_wilson m N v (clock hn) x)
    (d.rates m 0 N v D h (clock hn) x).maxwell.2.1

theorem joint_centered (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ 1)
    (n : ℕ) (hn : n * |t| ≤ T) (x : X N) :
    dist (centeredRead N (discrete d m r N v t n) x) (d.limit m (n*t) (physCoord N x)) ≤
      timeCost d T m r D * t^2 + centeredCost d T m r D * meshH N := by
  refine (dist_triangle _ _ _).trans (add_le_add (time_error d m r N v D h ht n hn x).2 ?_)
  rw [Prod.dist_eq, centeredCost, max_mul_of_nonneg _ _ (hpos N).le]
  have hr := d.rates m r N v D h (clock hn) x
  refine max_le_max hr.spin (hr.maxwell.2.1.trans ?_)
  have ha := (dist_nonneg.trans hr.maxwell.2.1)
  have hc : 0 ≤ d.CA T D := nonneg_of_mul_nonneg_left ha (pow_pos (hpos N) _)
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (hpos N).le (hle N) (by decide)) hc

end SeedCore.V5.B8Time
end




/-!
Two quantifier orders. A fixed finite Fourier list converges even along paths
with unbounded Courant ratio. The full-grid energy estimate below is instead
valid under the strict vacuum CFL inequality, uniformly in the initial state.
-/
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


open Filter Topology
open SeedCore.L6_LinearGauss.Fourier
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_DiscreteOpticalInvariants
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (vacuumStep vacuum_step_eq)

/-- Closeness for every mesh, time step, integer clock reading and site in the window. -/
def CloseAt (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (t T ε : ℝ) : Prop :=
  ∀ n : ℕ, n * |t| ≤ T → ∀ x : X N,
    let s := discrete d m r N v t n
    let y := d.limit m (n*t) (physCoord N x)
    dist (readState N s x) y < ε ∧ dist (centeredRead N s x) y < ε

/-- A genuine two-parameter limit. Neither threshold depends on the other
discretization parameter, site, or integer number of steps. -/
theorem joint_limit (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ N ≥ N₀, ∀ t : ℝ, |t| ≤ δ →
      CloseAt d m r N (v N) t T ε := by
  let c := timeCost d T m r D
  let b := spaceCost d T m r D
  let a := centeredCost d T m r D
  have ht : Tendsto (fun t : ℝ => c * t^2) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).pow 2).const_mul c
  have hb : Tendsto (fun N => b * meshH N) atTop (𝓝 0) := by simpa using hlim.const_mul b
  have ha : Tendsto (fun N => a * meshH N) atTop (𝓝 0) := by simpa using hlim.const_mul a
  have he2 := half_pos he
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1
    (h.and ((hb.eventually (gt_mem_nhds he2)).and (ha.eventually (gt_mem_nhds he2))))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds he2))
  refine ⟨N₀, min 1 (δ/2), by positivity, fun N hN t hst n hn x => ?_⟩
  have ht1 := (le_min_iff.mp hst).1
  have htc : c * t^2 < ε/2 := hh (y := t) (by
    rw [Real.dist_eq, sub_zero]; linarith [(le_min_iff.mp hst).2])
  obtain ⟨hv,hr,ha'⟩ := hN₀ N hN
  exact ⟨(joint_raw d m r N (v N) D hv ht1 n hn x).trans_lt
    ((add_lt_add htc hr).trans_eq (add_halves ε)),
    (joint_centered d m r N (v N) D hv ht1 n hn x).trans_lt
    ((add_lt_add htc ha').trans_eq (add_halves ε))⟩

/-- Strict stability on the full Brillouin zone with a prescribed safety margin. -/
def CFL (c : ℝ) (N : ℕ) (t : ℝ) : Prop :=
  0 < c ∧ 3*c^2 < 1 ∧ |t| ≤ c * meshH N

theorem CFL.lattice {c t : ℝ} {N : ℕ} (h : CFL c N t) :
    3 * (t / meshH N)^2 ≤ 3*c^2 ∧ 3 * (t / meshH N)^2 < 1 ∧ |t| ≤ 1 := by
  obtain ⟨hc,hm,ht⟩ := h
  have hh := hpos N
  have he : |t / meshH N| ≤ c := by
    rw [abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr ht
  have hp : 3 * (t / meshH N)^2 ≤ 3*c^2 := by
    rw [← sq_abs (t / meshH N)]
    gcongr
  exact ⟨hp, hp.trans_lt hm, ht.trans ((mul_le_of_le_one_left hh.le (by nlinarith)).trans (hle N))⟩

theorem vacuum_intertwining (m r : ℝ) (N : ℕ) (t : ℝ) (s : State (uniformDims N)) (n : ℕ) :
    ((splitStep m r N t)^[n] s).2 = (vacuumStep (t / meshH N))^[n] s.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, split_zero, vacuum_step_eq]
    simp only [neg_smul, sub_eq_add_neg]

/-- The neutral field energy of the *whole grid* is bounded for every n, with
constant 1/(1−3c²). No truncation or charge constraint is used in this lemma. -/
theorem all_grid_energy (m r : ℝ) {N : ℕ} {t c : ℝ} (hc : CFL c N t)
    (s : State (uniformDims N)) (n : ℕ) :
    let V := fun p : LinkArray (uniformDims N) × LinkArray (uniformDims N) =>
      opticalEnergy (fun _ _ => 1) (fun _ _ _ => 1) p.1 p.2
    V ((splitStep m r N t)^[n] s).2 ≤ V s.2 / (1 - 3*c^2) := by
  intro V
  have hz : 0 ≤ V s.2 := by unfold V opticalEnergy; positivity
  obtain ⟨h1,h2,_⟩ := hc.lattice
  rw [vacuum_intertwining]
  have h := opticalYeeStep_cfl_energy_stable_general (t / meshH N)
    (ne := fun _ _ => 1) (np := fun _ _ _ => 1)
    (ne_min := 1) (np_min := 1) one_pos one_pos
    (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => rfl)
    (by simpa only [one_mul] using h2) s.2 n
  simp only [one_mul, div_one] at h
  exact h.trans (div_le_div_of_nonneg_left hz (sub_pos.mpr hc.2.1) (sub_le_sub_left h1 _))

theorem invariants (m r : ℝ) (N : ℕ) (t : ℝ) (s : State (uniformDims N)) (n : ℕ) :
    let z := (splitStep m r N t)^[n] s
    let H := fun p : State (uniformDims N) =>
      shadowEnergy (t / meshH N) (fun _ _ => 1) (fun _ _ _ => 1) p.2.1 p.2.2
    (∑ x, diracDensity (z.1 x)) = ∑ x, diracDensity (s.1 x) ∧ H z = H s ∧
    ∀ bg, gaussDW 0 bg z.1 z.2.2 = gaussDW 0 bg s.1 s.2.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
  | succ n ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    let u := (splitStep m r N t)^[n] s
    refine ⟨(strangStep1_norm_exact (meshH N*m) r 0 (t / meshH N) u).trans ih.1,
      Eq.trans ?_ ih.2.1, fun bg =>
      (strangStep1_gauss_exact (meshH N*m) r 0 (t / meshH N) bg u).trans (ih.2.2 bg)⟩
    have hu : (splitStep m r N t u).2 = vacuumStep (t / meshH N) u.2 :=
      vacuum_intertwining m r N t u 1
    change shadowEnergy _ _ _ (splitStep m r N t u).2.1 (splitStep m r N t u).2.2 = _
    rw [hu]
    exact opticalYeeStep_shadowEnergy_exact (t / meshH N) (ne := fun _ _ => 1)
      (np := fun _ _ _ => 1) (fun _ _ => one_ne_zero) (fun _ _ _ => rfl) u.2

theorem joint_cfl (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (c T ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, CFL c N t → CloseAt d m r N (v N) t T ε := by
  obtain ⟨N₀,δ,hδ,hh⟩ := joint_limit d m r v D h T ε he
  have hh' : Tendsto (fun N => c * meshH N) atTop (𝓝 0) := by simpa using hlim.const_mul c
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 (hh'.eventually (gt_mem_nhds hδ))
  exact ⟨max N₀ N₁, fun N hN t hc => hh N ((max_le_iff.mp hN).1) t
    (hc.2.2.trans (hN₁ N (max_le_iff.mp hN).2).le)⟩

theorem exact_cfl (d : Data ι κ) (m r c T ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, CFL c N t → CloseAt d m r N d.em t T ε :=
  joint_cfl d m r (fun _ => d.em) 0 (Eventually.of_forall fun _ _ => by simp) c T ε he

/-- Prepared data satisfy the actual lattice Gauss law at every step, as
well as the continuum law, and converge uniformly at all clock readings. -/
theorem prepared_cfl (d : Data ι κ) (m r : ℝ)
    (hd : ∀ y, divLink d.km (fun i => (d.em i).2) y = 0) (c T ε : ℝ) (he : 0 < ε) :
    (∀ t b, GaussQ 0 (fun y => (d.limit m t y).1)
        (fun a y => (d.limit m t y).2.2 a) b) ∧
    (∀ N t n bg, let a := discrete d m r N (Data.prepared d N) t n; gaussDW 0 bg a.1 a.2.2 = 0) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, CFL c N t →
      CloseAt d m r N (Data.prepared d N) t T ε := by
  obtain ⟨h1,h2⟩ := Data.gauss_free d m r hd
  refine ⟨h1, fun N t n bg => ?_, joint_cfl d m r (Data.prepared d) (Data.adjustment d)
    ((eventually_resolved d.km).mono fun N hr => Data.prepared_bound d N hr) c T ε he⟩
  exact (discrete_gauss d m r N (Data.prepared d N) t n bg).trans (h2 N 0 bg)

end SeedCore.V5.B8Time
end


/-!
Between clock readings. Linear interpolation is applied to physical output,
not to the Hamiltonian or to a different stepper. Its temporal cost is second
order, also in the centered readout. The constants stay uniform on the torus.
-/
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


section Chord
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def blend (u : ℝ) (x y : E) : E := (1-u) • x + u • y

theorem blend_dist {u C : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) {x y a b : E}
    (hx : dist x a ≤ C) (hy : dist y b ≤ C) :
    dist (blend u x y) (blend u a b) ≤ C := by
  rw [dist_eq_norm] at hx hy ⊢
  rw [blend, blend, add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hv), Real.norm_of_nonneg hu]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hv))
    (mul_le_mul_of_nonneg_left hy hu)).trans_eq (by ring)

theorem blend_linear (x v : E) (u t : ℝ) :
    blend u x (x + t • v) = x + (u * t) • v := by
  unfold blend
  module

end Chord

section Flow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] [CompleteSpace E]

def linearCost (g : ℝ) := g^3 * Real.exp g + g^2 / 2

theorem linear_defect (G : E →L[ℂ] E) (x : E) {t : ℝ} (ht : |t| ≤ 1) :
    dist (flow G t x) (x + t • G x) ≤ linearCost ‖G‖ * ‖x‖ * t^2 := by
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (quadratic G t x) _).trans ?_
  have h3 : |t|^3 ≤ t^2 := by
    rw [pow_succ, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) ht
  have h2 : ‖G (G x)‖ ≤ ‖G‖^2 * ‖x‖ := by
    rw [sq, mul_assoc]
    exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (G.le_opNorm _) (norm_nonneg _))
  apply (add_le_add (flow_quadratic G ht le_rfl x) le_rfl).trans
  rw [quadratic, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (‖G‖^3 * Real.exp ‖G‖) * t^2 * ‖x‖ + t^2/2 * (‖G‖^2 * ‖x‖) := by gcongr
    _ = _ := by unfold linearCost; ring

def chordCost (T g b : ℝ) := 2 * linearCost g * Real.exp (T*g) * b

theorem flow_chord (G : E →L[ℂ] E) (x : E) {T s t u : ℝ}
    (hs : |s| ≤ T) (ht : |t| ≤ 1) (hu : 0 ≤ u) (hv : u ≤ 1) :
    dist (blend u (flow G s x) (flow G (s+t) x)) (flow G (s+u*t) x) ≤
      chordCost T ‖G‖ ‖x‖ * t^2 := by
  let y := flow G s x
  have hle : |u*t| ≤ |t| := by
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_of_le_one_left (abs_nonneg _) hv
  have hp : (u*t)^2 ≤ t^2 := by rw [← sq_abs, ← sq_abs t]; gcongr
  have hc : 0 ≤ linearCost ‖G‖ := by unfold linearCost; positivity
  have hz : dist y y ≤ linearCost ‖G‖ * ‖y‖ * t^2 := by rw [dist_self]; positivity
  have ha := blend_dist hu hv hz (linear_defect G y ht)
  rw [blend_linear] at ha
  have hb := (linear_defect G y (hle.trans ht)).trans
    (mul_le_mul_of_nonneg_left hp (mul_nonneg hc (norm_nonneg _)))
  rw [add_comm s t, add_comm s (u*t), flow_add, flow_add]
  refine (dist_triangle _ _ _).trans ((add_le_add ha ((dist_comm _ _).trans_le hb)).trans ?_)
  have hy : ‖y‖ ≤ Real.exp (T * ‖G‖) * ‖x‖ := flow_size G x hs
  rw [← two_mul, chordCost]
  calc
    _ ≤ 2 * (linearCost ‖G‖ * (Real.exp (T*‖G‖) * ‖x‖) * t^2) := by gcongr
    _ = _ := by ring

end Flow

theorem blend_node (u : ℝ) (kd : ι → K) (km : κ → K)
    (p p' : ι → DiracSpinor) (v v' : κ → EM) (y : Y) :
    blend u (atNode kd km p v y) (atNode kd km p' v' y) =
      atNode kd km (fun i => blend u (p i) (p' i)) (fun i => blend u (v i) (v' i)) y := by
  apply Prod.ext
  · simp only [blend, atNode, Prod.fst_add, Prod.smul_fst, sumSpin, atSpin, Finset.smul_sum,
      smul_add, ← Finset.sum_add_distrib, smul_comm (phase _ _) (1-u),
      smul_comm (phase _ _) u]
  · apply Prod.ext <;> funext a <;>
      simp only [blend, atNode, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, sumLink, atLink, Complex.real_smul, add_mul, mul_assoc,
        Complex.add_re, Complex.re_ofReal_mul, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]

theorem sum_links_dist (k : κ → K) (v w : κ → Pol) (y : Y) (a : Fin 3)
    {C : κ → ℝ} {b : ℝ} (h : ∀ i, ‖v i - w i‖ ≤ C i * b) :
    |sumLink k v a y - sumLink k w a y| ≤ (∑ i, C i) * b := by
  rw [sumLink, sumLink, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (link_nonexpanding _ _ _ _ _).trans (h i))

theorem node_dist (kd : ι → K) (km : κ → K) (p p' : ι → DiracSpinor) (v v' : κ → EM)
    (y : Y) {C : ι → ℝ} {K' : κ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, dist (p i) (p' i) ≤ C i * b) (h' : ∀ i, dist (v i) (v' i) ≤ K' i * b) :
    dist (atNode kd km p v y) (atNode kd km p' v' y) ≤ max (∑ i, C i) (∑ i, K' i) * b := by
  simp only [dist_eq_norm] at h h'
  rw [Prod.dist_eq, max_mul_of_nonneg _ _ hb]
  refine max_le_max (spin_nonexpanding kd p p' y C b h) ?_
  exact pair_dist (fun a => sum_links_dist km (fun i => (v i).1) (fun i => (v' i).1) y a
    (fun i => (norm_fst_le (v i - v' i)).trans (h' i)))
    (fun a => sum_links_dist km (fun i => (v i).2) (fun i => (v' i).2) y a
      (fun i => (norm_snd_le (v i - v' i)).trans (h' i)))

def chartCost (d : Data ι κ) (T m : ℝ) : ℝ :=
  max (∑ i, chordCost T ‖dGen m (freq (d.kd i))‖ ‖d.spin i‖)
    (∑ i, chordCost T ‖mGen (freq (d.km i))‖ ‖d.em i‖)

theorem limit_chord (d : Data ι κ) (m : ℝ) (y : Y) {T s t u : ℝ}
    (hs : |s| ≤ T) (ht : |t| ≤ 1) (hu : 0 ≤ u) (hv : u ≤ 1) :
    dist (blend u (d.limit m s y) (d.limit m (s+t) y)) (d.limit m (s+u*t) y) ≤
      chartCost d T m * t^2 := by
  rw [Data.limit, Data.limit, Data.limit, blend_node]
  exact node_dist _ _ _ _ _ _ _ (sq_nonneg t)
    (fun i => flow_chord (dGen m (freq (d.kd i))) (d.spin i) hs ht hu hv)
    (fun i => flow_chord (mGen (freq (d.km i))) (d.em i) hs ht hu hv)

end SeedCore.V5.B8Time
end


/-!
Physical-time output. For either sign of the desired observation time s,
use the two adjacent integer readings with step of length δ in that direction.
No integer divisibility condition on s or T is introduced.
-/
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


open Filter Topology

def ticks (s δ : ℝ) : ℕ := ⌊|s| / δ⌋₊
def fraction (s δ : ℝ) : ℝ := |s| / δ - ticks s δ
def signedStep (s δ : ℝ) : ℝ := if s < 0 then -δ else δ

theorem partition {s δ T : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hs : |s| ≤ T) :
    let n := ticks s δ
    let u := fraction s δ
    let t := signedStep s δ
    0 ≤ u ∧ u ≤ 1 ∧ |t| = δ ∧ (n:ℝ) * t + u*t = s ∧
      (n:ℝ)*|t| ≤ T ∧ ((n:ℝ)+1)*|t| ≤ T+1 := by
  have hf : (ticks s δ : ℝ) ≤ |s| / δ := Nat.floor_le (by positivity)
  have hg : |s| / δ < (ticks s δ : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : |signedStep s δ| = δ := by
    unfold signedStep
    split <;> simp only [abs_neg, abs_of_pos hd]
  have hn := ((le_div_iff₀ hd).mp hf).trans hs
  dsimp only
  rw [ht]
  refine ⟨sub_nonneg.mpr hf, sub_le_iff_le_add.mpr (by linarith), rfl, ?_, hn, ?_⟩
  · rw [← add_mul, fraction, show (ticks s δ : ℝ) + (|s| / δ - ticks s δ) = |s| / δ by ring]
    unfold signedStep
    split
    next h => rw [abs_of_neg h, mul_neg, div_mul_cancel₀ _ hd.ne', neg_neg]
    next h => rw [abs_of_nonneg (le_of_not_gt h), div_mul_cancel₀ _ hd.ne']
  · rw [add_mul, one_mul]
    exact add_le_add hn hd1

def interpolated (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (δ s : ℝ)
    (read : State (uniformDims N) → X N → Sample) (x : X N) : Sample :=
  let f := fun n => read (discrete d m r N v (signedStep s δ) n) x
  blend (fraction s δ) (f (ticks s δ)) (f (ticks s δ + 1))

theorem interpolate_bound (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) {δ s T B : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hs : |s| ≤ T)
    (read : State (uniformDims N) → X N → Sample) (x : X N)
    (h : ∀ t : ℝ, |t| = δ → ∀ n : ℕ, n * |t| ≤ T + 1 →
      dist (read (discrete d m r N v t n) x) (d.limit m (n*t) (physCoord N x)) ≤ B) :
    dist (interpolated d m r N v δ s read x) (d.limit m s (physCoord N x)) ≤
      B + chartCost d T m * δ^2 := by
  let t := signedStep s δ
  let n := ticks s δ
  obtain ⟨hu,hv,ht,he,hn,hn'⟩ := partition hd hd1 hs
  have h0 := h t ht n (hn.trans (le_add_of_nonneg_right zero_le_one))
  have h1 := h t ht (n+1) (by rwa [Nat.cast_add, Nat.cast_one])
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h1
  have hb := blend_dist hu hv h0 h1
  have hc := limit_chord d m (physCoord N x) (clock hn) (ht.trans_le hd1) hu hv
  rw [he, ← sq_abs (signedStep s δ), ht] at hc
  exact (dist_triangle _ _ _).trans (add_le_add hb hc)

def temporal (d : Data ι κ) (T m r : ℝ) (D : κ → ℝ) :=
  timeCost d (T+1) m r D + chartCost d T m

theorem all_times (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {s δ T : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hs : |s| ≤ T) (x : X N) :
    dist (interpolated d m r N v δ s (readState N) x) (d.limit m s (physCoord N x)) ≤
        temporal d T m r D * δ^2 + spaceCost d (T+1) m r D * meshH N ∧
    dist (interpolated d m r N v δ s (centeredRead N) x) (d.limit m s (physCoord N x)) ≤
        temporal d T m r D * δ^2 + centeredCost d (T+1) m r D * meshH N := by
  unfold temporal
  constructor
  · rw [add_mul, add_right_comm]
    apply interpolate_bound d m r N v hd hd1 hs
    intro t ht n hn
    have hr := joint_raw d m r N v D h (ht.trans_le hd1) n hn x
    rwa [← sq_abs t, ht] at hr
  · rw [add_mul, add_right_comm]
    apply interpolate_bound d m r N v hd hd1 hs
    intro t ht n hn
    have hr := joint_centered d m r N v D h (ht.trans_le hd1) n hn x
    rwa [← sq_abs t, ht] at hr

theorem all_times_quadratic (d : Data ι κ) (m : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {s δ T : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hs : |s| ≤ T) (x : X N) :
    dist (interpolated d m 0 N v δ s (centeredRead N) x) (d.limit m s (physCoord N x)) ≤
      temporal d T m 0 D * δ^2 + centeredCost d (T+1) m 0 D * meshH N^2 := by
  rw [temporal, add_mul, add_right_comm]
  apply interpolate_bound d m 0 N v hd hd1 hs
  intro t ht n hn
  have hr := joint_quadratic d m N v D h (ht.trans_le hd1) n hn x
  rwa [← sq_abs t, ht] at hr

/-- All times, all nodes, both readouts, and one threshold for all allowed
ratios. The prepared family is permitted to depend on N. -/
theorem uniform_physical_time (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ δ : ℝ, 0 < δ → (∃ c, CFL c N δ) →
      ∀ s : ℝ, |s| ≤ T → ∀ x : X N,
      dist (interpolated d m r N (v N) δ s (readState N) x) (d.limit m s (physCoord N x)) < ε ∧
      dist (interpolated d m r N (v N) δ s (centeredRead N) x) (d.limit m s (physCoord N x)) < ε := by
  let g := |temporal d T m r D|
  let b := max (spaceCost d (T+1) m r D) (centeredCost d (T+1) m r D)
  have hl : Tendsto (fun N => g * meshH N^2 + b * meshH N) atTop (𝓝 0) := by
    simpa using (hlim_sq.const_mul g).add (hlim.const_mul b)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (h.and (hl.eventually (gt_mem_nhds he)))
  refine ⟨N₀, ?_⟩
  rintro N hN δ hd ⟨c,hc⟩ s hs x
  obtain ⟨hp,he'⟩ := hN₀ N hN
  have hδ : δ ≤ meshH N := (le_abs_self _).trans
    (hc.2.2.trans (mul_le_of_le_one_left (hpos N).le (by nlinarith [hc.2.1])))
  have ht : temporal d T m r D * δ^2 ≤ g * meshH N^2 :=
    mul_le_mul (le_abs_self _) (by gcongr) (sq_nonneg _) (abs_nonneg _)
  have hh := all_times d m r N (v N) D hp hd (hδ.trans (hle N)) hs x
  exact ⟨hh.1.trans_lt ((add_le_add ht (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hpos N).le)).trans_lt he'),
    hh.2.trans_lt ((add_le_add ht (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (hpos N).le)).trans_lt he')⟩

end SeedCore.V5.B8Time
end
