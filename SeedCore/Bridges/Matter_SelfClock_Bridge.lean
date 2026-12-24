import SeedCore.Bridges.Matter_DelayGeometry_Bridge

/-!
Test of the archived reversible rule SeedCheck.H. The same rule acts at both
sites. Its angle is read from the local Bloch component. The component itself
is conserved on each path, so this is not yet a binding mechanism or a field
equation for the geometry.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.Bridges.Matter_SelfClock_Bridge
open SeedCore L0_Seed
open SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
open SeedCore.Bridges.Matter_InvariantMass_Bridge SeedCore.Bridges.Matter_DelayGeometry_Bridge

def H (a : ℝ) (u : SeedPair) := Q (a * blochX u / 2) u

theorem H_axis (a : ℝ) (u : SeedPair) : blochX (H a u) = blochX u :=
  Q_fixes_blochX _ _

theorem H_norm (a : ℝ) (u : SeedPair) : normSq (H a u) = normSq u :=
  Q_preserves_normSq _ _

theorem H_add (a b : ℝ) (u : SeedPair) : H a (H b u) = H (a + b) u := by
  simp only [H,Q_fixes_blochX,Q_add]
  congr 1
  ring

theorem H_reversible (a : ℝ) (u : SeedPair) : H (-a) (H a u) = u := by
  rw [H_add,neg_add_cancel]
  simp [H,Q_zero]

def advance : List ℝ → SeedPair → SeedPair
  | [], u => u
  | a :: as, u => advance as (H a u)

theorem advance_sum (as : List ℝ) (u : SeedPair) : advance as u = H as.sum u := by
  induction as generalizing u with
  | nil => simp [advance,H,Q_zero]
  | cons a as ih => simp only [advance,ih,H_add,List.sum_cons,add_comm a]

def splitEvolve (κ : ℝ) (as : List ℝ) (u : SeedPair) : Fin 2 → SeedPair :=
  ![advance as (gaugePairMix κ 0 u 0), advance as (gaugePairMix κ (-0) 0 u)]

theorem left_read (κ : ℝ) (u : SeedPair) :
    blochX (gaugePairMix κ 0 u 0) = Real.cos κ ^ 2 * blochX u := by
  simp only [blochX, gaugePairMix, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
    Complex.star_def, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,Complex.conj_im]
  ring

theorem right_read (κ : ℝ) (u : SeedPair) :
    blochX (gaugePairMix κ (-0) 0 u) = Real.sin κ ^ 2 * blochX u := by
  simp only [blochX,gaugePairMix,neg_zero,show rot 0 = 1 by simp [rot],Prod.fst_zero,Prod.snd_zero,
    mul_zero, zero_add, one_mul, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im]
  ring

theorem self_paths (κ : ℝ) (as : List ℝ) (u : SeedPair) :
    splitEvolve κ as u = branches κ
      (as.sum * (Real.cos κ ^ 2 * blochX u) / 2)
      (as.sum * (Real.sin κ ^ 2 * blochX u) / 2) u := by
  simp only [splitEvolve,advance_sum,H,left_read,right_read,branches]

theorem self_intensity (κ : ℝ) (as : List ℝ) (u : SeedPair) :
    intensity (splitEvolve κ as u) = normSq u := by
  rw [self_paths,no_extra_intensity]

theorem self_clock_law (κ : ℝ) (as : List ℝ) (u : SeedPair) :
    rest (splitEvolve κ as u) = |Real.sin (2*κ)| *
      |Real.sin (as.sum * Real.cos (2*κ) * blochX u / 2)| * ‖u.1^2 - u.2^2‖ := by
  rw [self_paths,formation_law,show as.sum * (Real.sin κ ^ 2 * blochX u) / 2 -
    as.sum * (Real.cos κ ^ 2 * blochX u) / 2 =
    -(as.sum * Real.cos (2*κ) * blochX u / 2) by rw [Real.cos_two_mul'];ring,
    Real.sin_neg,abs_neg]

theorem balanced_stays_null (as : List ℝ) (u : SeedPair) :
    rest (splitEvolve (Real.pi/4) as u) = 0 := by
  simp [self_clock_law, show 2*(Real.pi/4)=Real.pi/2 by ring]

theorem no_axis_signal (κ : ℝ) (as : List ℝ) (u : SeedPair) (h : blochX u = 0) :
    rest (splitEvolve κ as u) = 0 := by simp [self_clock_law,h]

theorem polarized_shape (u : SeedPair) :
    blochX u ^ 2 + ‖u.1 ^ 2 - u.2 ^ 2‖ ^ 2 = normSq u ^ 2 := by
  rw [← bloch_radius_identity, sq_sub_sq]
  simp only [norm_mul,blochC,norm_star]

theorem positive_example :
    0 < rest (splitEvolve (Real.pi/8) [1] (1,1/2)) := by
  have hx : blochX (1,1/2) = 1 := by norm_num [blochX, Complex.star_def, div_eq_mul_inv]
  have h₁ : 0 < Real.pi / 4 := by positivity
  have h₂ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi / 4) ⟨by linarith,h₂⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi h₁ (by linarith)
  have ht := Real.sin_pos_of_pos_of_lt_pi
    (by positivity : 0 < Real.cos (Real.pi / 4) / 2)
    (by linarith [Real.cos_le_one (Real.pi / 4), Real.pi_gt_three])
  have hz : (1 : ℂ)^2 - (1/2 : ℂ)^2 ≠ 0 := by norm_num
  rw [self_clock_law, hx,show 2*(Real.pi/8)=Real.pi/4 by ring]
  simp only [List.sum_cons,List.sum_nil,add_zero,one_mul,mul_one]
  exact mul_pos (mul_pos (abs_pos.mpr hs.ne') (abs_pos.mpr ht.ne')) (norm_pos_iff.mpr hz)

theorem self_upper_bound (κ : ℝ) (as : List ℝ) (u : SeedPair) :
    rest (splitEvolve κ as u) ≤ |as.sum| * normSq u ^ 2 / 8 := by
  have hs : |Real.sin (2*κ)| * |Real.cos (2*κ)| ≤ 1 / 2 := by
    have h := Real.abs_sin_le_one (2 * (2*κ))
    rw [Real.sin_two_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith
  have hu : |blochX u| * ‖u.1^2 - u.2^2‖ ≤ normSq u ^ 2 / 2 := by
    have h := sq_nonneg (|blochX u| - ‖u.1^2 - u.2^2‖)
    rw [sub_sq, sq_abs] at h
    linarith [polarized_shape u]
  rw [self_clock_law]
  calc
    _ ≤ |Real.sin (2*κ)| * |as.sum * Real.cos (2*κ) * blochX u / 2| *
        ‖u.1^2 - u.2^2‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
          (abs_nonneg _)) (norm_nonneg _)
    _ = |as.sum| / 2 * (|Real.sin (2*κ)| * |Real.cos (2*κ)|) *
        (|blochX u| * ‖u.1^2 - u.2^2‖) := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        ring
    _ ≤ |as.sum| / 2 * (1/2) * (normSq u ^ 2 / 2) := by gcongr
    _ = _ := by ring

end SeedCore.Bridges.Matter_SelfClock_Bridge
