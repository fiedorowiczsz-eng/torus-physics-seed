import SeedCore.Bridges.Matter_InvariantMass_Bridge
import SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
import SeedCore.Bridges.Gravity_ClockRedshift_Bridge
import SeedCore.Bridges.Book_LekcjaModulo_CircleBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
A single input and an empty channel are mixed once. The two outputs then follow
possibly different clock histories. This is a proposed additional geometry, not an
extra mass parameter. Both outputs together still carry the original intensity.
The simple 60-tick restriction has a falsifiable upper bound for a mass ratio.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.Bridges.Matter_DelayGeometry_Bridge
open SeedCore L0_Seed
open SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
open SeedCore.Bridges.Gravity_ClockRedshift_Bridge
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge
open SeedCore.Bridges.Matter_InvariantMass_Bridge

def branches (κ a b : ℝ) (u : SeedPair) : Fin 2 → SeedPair :=
  ![Q a (gaugePairMix κ 0 u 0), Q b (gaugePairMix κ (-0) 0 u)]

theorem no_extra_intensity (κ a b : ℝ) (u : SeedPair) :
    intensity (branches κ a b u) = normSq u := by
  simp only [intensity, branches, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Q_preserves_normSq, gaugePairMix_sum_normSq]
  simp [normSq]

theorem relative_wedge (a b : ℝ) (u : SeedPair) :
    canonicalWedge (Q a u) (Q b u) =
      Complex.I * (Real.sin (b - a) : ℂ) * (u.1 ^ 2 - u.2 ^ 2) := by
  rw [← Q_preserves_wedge (-a), Q_reversible, Q_add, show -a + b = b - a by ring]
  unfold canonicalWedge Q
  ring

theorem branch_wedge (κ a b : ℝ) (u : SeedPair) :
    canonicalWedge (branches κ a b u 0) (branches κ a b u 1) =
      (Real.cos κ : ℂ) * (Complex.I * (Real.sin κ : ℂ)) * canonicalWedge (Q a u) (Q b u) := by
  simp only [branches, Matrix.cons_val_zero, Matrix.cons_val_one, gaugePairMix, neg_zero,
    rot_zero, Prod.fst_zero, Prod.snd_zero, Q, canonicalWedge]
  ring

/-- Only relative clock angle, splitting and initial polarization enter the invariant. -/
theorem formation_law (κ a b : ℝ) (u : SeedPair) :
    rest (branches κ a b u) =
      |Real.sin (2 * κ)| * |Real.sin (b - a)| * ‖u.1 ^ 2 - u.2 ^ 2‖ := by
  have he : rest (branches κ a b u) =
      2 * ‖canonicalWedge (branches κ a b u 0) (branches κ a b u 1)‖ :=
    two_channels _ _
  rw [he, branch_wedge, relative_wedge, Real.sin_two_mul]
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

theorem common_delay_null (κ a : ℝ) (u : SeedPair) : rest (branches κ a a u) = 0 := by
  simp [formation_law]

theorem axis_eigenstate_stays_null (κ a b : ℝ) (x : ℂ) :
    rest (branches κ a b (x,x)) = 0 := by simp [formation_law]

theorem balanced_pulse (a b : ℝ) :
    rest (branches (Real.pi / 4) a b (1,0)) = |Real.sin (b - a)| := by
  simp [formation_law, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]

theorem full_conversion :
    rest (branches (Real.pi / 4) 0 (Real.pi / 2) (1,0)) = 1 := by simp [balanced_pulse]

theorem reversible_conversion :
    rest (branches (Real.pi / 4) 0 Real.pi (1,0)) = 0 := by simp [balanced_pulse]

def history : List ℝ → SeedPair → SeedPair
  | [], u => u
  | a :: as, u => history as (Q a u)

theorem history_sum (as : List ℝ) (u : SeedPair) : history as u = Q as.sum u := by
  induction as generalizing u with
  | nil => simp [history, Q_zero]
  | cons a as ih => simp only [history, ih, Q_add, List.sum_cons, add_comm a]

def paths (κ : ℝ) (as bs : List ℝ) (u : SeedPair) : Fin 2 → SeedPair :=
  ![history as (gaugePairMix κ 0 u 0), history bs (gaugePairMix κ (-0) 0 u)]

theorem path_law (as bs : List ℝ) :
    rest (paths (Real.pi / 4) as bs (1,0)) = |Real.sin (bs.sum - as.sum)| := by
  simp only [paths, history_sum]
  exact balanced_pulse as.sum bs.sum

/-- Geometry is supplied by two evolving profiles of the existing redshift clock. -/
def redshiftPath (ω : ℝ) (geometry : List ℝ) : List ℝ :=
  geometry.map (fun φ => clockTempo φ * ω)

theorem clock_geometry_law (ω : ℝ) (left right : List ℝ) :
    rest (paths (Real.pi / 4) (redshiftPath ω left) (redshiftPath ω right) (1,0)) =
      |Real.sin (((right.map clockTempo).sum - (left.map clockTempo).sum) * ω)| := by
  have h (xs : List ℝ) : (redshiftPath ω xs).sum = (xs.map clockTempo).sum * ω := by
    induction xs with
    | nil => simp [redshiftPath]
    | cons x xs ih =>
      simp only [redshiftPath, List.map_cons, List.sum_cons, add_mul] at ih ⊢
      rw [ih]
  rw [path_law, h, h, sub_mul]

def tick (k : ℕ) := (k : ℝ) * (Real.pi / 60)
def tickPulse (k : ℕ) := paths (Real.pi / 4) [] (List.replicate k (Real.pi / 60)) (1,0)

theorem clock_is_60_periodic (k : ℕ) :
    L1_Clock12_60.phaseStep (Real.pi / 60) ^ (60 * k) = 1 := by
  rw [phaseStep_pow]
  push_cast
  rw [show 2 * (60 * (k : ℝ)) * (Real.pi / 60) = 2 * Real.pi * (k : ℝ) by ring]
  exact rot_two_pi_mul_nat k

theorem tick_mass (k : ℕ) : rest (tickPulse k) = |Real.sin (tick k)| := by
  rw [tickPulse, path_law, List.sum_replicate, nsmul_eq_mul, List.sum_nil, sub_zero, tick]

theorem tick_period (k : ℕ) : rest (tickPulse (k + 60)) = rest (tickPulse k) := by
  rw [tick_mass, tick_mass]
  have h : tick (k + 60) = tick k + Real.pi := by unfold tick; push_cast; ring
  rw [h, Real.sin_add_pi, abs_neg]

private theorem sin_min : (1 : ℝ) / 20 < Real.sin (Real.pi / 60) := by
  have h := Real.sin_gt_sub_cube (show 0 < Real.pi / 60 by positivity)
  have hlo : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d6]
  have hup : Real.pi / 60 < (1 : ℝ) / 10 := by linarith [Real.pi_lt_d6]
  have h3 := pow_lt_pow_left₀ hup (by positivity) (show (3 : ℕ) ≠ 0 by decide)
  linarith

theorem tick_lower {k : ℕ} (hk : 0 < k) (hu : k < 60) :
    (1 : ℝ) / 20 < rest (tickPulse k) := by
  rw [tick_mass]
  have hlo : Real.pi / 60 ≤ tick k := by
    simpa [tick] using (mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ k by exact_mod_cast hk) (by positivity : 0 ≤ Real.pi / 60))
  have hhi : tick k ≤ Real.pi - Real.pi / 60 := by
    have hu' : (k : ℝ) ≤ 59 := by exact_mod_cast (show k ≤ 59 by omega)
    unfold tick
    nlinarith [mul_le_mul_of_nonneg_right hu' Real.pi_pos.le]
  refine sin_min.trans_le (le_trans ?_ (le_abs_self _))
  by_cases h : tick k ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hlo
  · rw [← Real.sin_pi_sub (tick k)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)

/-- A single 60-tick delay cannot produce the observed muon/electron hierarchy
at fixed intensity, equal splitting and the same incoming polarization. -/
theorem single_delay_ratio_lt_twenty {k : ℕ} (hk : 0 < k) (hu : k < 60) (j : ℕ) :
    rest (tickPulse j) / rest (tickPulse k) < 20 := by
  have hm := tick_lower hk hu
  have hj : rest (tickPulse j) ≤ 1 := by rw [tick_mass]; exact Real.abs_sin_le_one _
  apply (div_lt_iff₀ (by linarith : 0 < rest (tickPulse k))).mpr
  linarith

end SeedCore.Bridges.Matter_DelayGeometry_Bridge
