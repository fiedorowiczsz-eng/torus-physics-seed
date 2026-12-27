import SeedCore.V5.Optics.B5CFLBoundary
import SeedCore.V5.Optics.B5ShapiroBridge

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Sensitivity
open B5CFL B5Shapiro
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracWilsonWellPosed (waveOmega0 waveK0)
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_DiscreteOpticalInvariants
open Filter Topology Real

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {dt : ℝ}

def step (dt : ℝ) : State n → State n := opticalYeeStep dt (fun _ _ => 1) (fun _ _ _ => 1)

def wave (dt : ℝ) (m : ℤ) (φ : ℝ) : State n := plane 0 1 dt 1 (waveK0 n m) φ

omit [∀ a, NeZero (n a)] in
theorem axial_band (h : 3*dt^2 = 1) (m : ℤ) :
    |dt * waveOmega0 n m / 2| < 1 := by
  rw [waveOmega0, show dt * (2*sin (waveK0 n m / 2)) / 2 =
    dt * sin (waveK0 n m / 2) by ring,abs_mul]
  have ha : |dt| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) ha

def waveBound (n : Fin 3 → ℕ) (dt : ℝ) (m : ℤ) : ℝ :=
  let w := omega 1 (waveK0 n m)
  linkL2 (n := n) (fun _ _ => 1) +
    linkL2 (n := n) (fun _ _ => |w / clockCos dt w|)

omit [∀ a, NeZero (n a)] in
theorem link_bound {u : LinkArray n} {C : ℝ} (h : ∀ a x, |u a x| ≤ C) :
    linkL2 u ≤ linkL2 (n := n) (fun _ _ => C) := by
  rw [← sq_le_sq₀ (show 0 ≤ linkL2 u from norm_nonneg _)
    (show 0 ≤ linkL2 (n := n) (fun _ _ => C) from norm_nonneg _),linkL2_sq,linkL2_sq]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ =>
    sq_le_sq.mpr ((h a x).trans (le_abs_self _))

omit [∀ a, NeZero (n a)] in
theorem wave_bound (dt : ℝ) (m : ℤ) (φ : ℝ) :
    stateL2 (wave (n := n) dt m φ) ≤ waveBound n dt m := by
  let s := wave (n := n) dt m φ
  have ha : 0 ≤ linkL2 s.1 := norm_nonneg _
  have hb : 0 ≤ linkL2 s.2 := norm_nonneg _
  have he : stateL2 s ≤ linkL2 s.1 + linkL2 s.2 := by
    nlinarith [stateL2_sq s]
  refine he.trans (add_le_add (link_bound ?_) (link_bound ?_))
  · intro a x
    simp only [s,wave,plane,liftState,liftField]
    split
    · exact abs_cos_le_one _
    · simp
  · intro a x
    simp only [s,wave,plane,liftState,liftField]
    split
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    · simp

theorem bounded_orbit (h : 3*dt^2 = 1) (m : ℤ) (hc : 0 < cos (waveK0 n m / 2))
    (φ : ℝ) (j : ℕ) :
    stateL2 ((step dt)^[j] (wave (n := n) dt m φ)) ≤ waveBound n dt m ∧
    opticalGauss (fun _ _ => 1) ((step dt)^[j] (wave (n := n) dt m φ)).2 = 0 := by
  have ht : dt ≠ 0 := by intro hh; rw [hh] at h; norm_num at h
  obtain ⟨he,_,hg⟩ := (seed_shapiro_bridge m ht hc (axial_band h m)).2.1 j φ
  exact ⟨(congrArg stateL2 he).le.trans (wave_bound _ _ _),hg⟩

end SeedCore.V5.B5Sensitivity
