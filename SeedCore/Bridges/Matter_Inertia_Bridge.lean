import SeedCore.Bridges.Matter_RestFrame_Bridge
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The energy and length/time calibrations are explicit. Two readings give the same
kinematic inertia: curvature of the positive energy branch at zero momentum and
the local slope of momentum versus group speed along an actual frame change.
This is not a dynamical measurement of the acceleration of a bound excitation.
-/
set_option autoImplicit false
set_option maxHeartbeats 110000
noncomputable section

namespace SeedCore.Bridges.Matter_Inertia_Bridge
open SeedCore L0_Seed
open SeedCore.Bridges.Matter_InvariantMass_Bridge SeedCore.Bridges.Matter_RestFrame_Bridge

variable {ι : Type*} [Fintype ι]

theorem wedge_observers_iff (a b c d : ℂ) :
    (∀ u v, canonicalWedge (linearStep a b c d u) (linearStep a b c d v)
      = canonicalWedge u v) ↔ a*d-b*c = 1 := by
  constructor
  · intro h
    simpa [linearStep, canonicalWedge, mul_comm c b] using h (1,0) (0,1)
  · intro h u v
    rw [linearStep_wedge,h,one_mul]

structure Units where
  ε : ℝ
  c : ℝ
  he : 0 < ε
  hc : 0 < c

variable (s : Units)

def energy (f : ι → SeedPair) := s.ε * intensity f
def pSquared (f : ι → SeedPair) := (s.ε / s.c) ^ 2 * momentumSq f
def mass (f : ι → SeedPair) := s.ε * rest f / s.c ^ 2
def pz (f : ι → SeedPair) := s.ε / s.c * (upWeight f - downWeight f)

theorem calibrated_shell (f : ι → SeedPair) :
    energy s f ^ 2 = s.c ^ 2 * pSquared s f + s.c ^ 4 * mass s f ^ 2 := by
  have hc := s.hc.ne'
  unfold energy mass pSquared
  rw [mul_pow, dispersion]
  field_simp

theorem mass_at_rest (f : ι → SeedPair) (h : momentumSq f = 0) :
    energy s f = mass s f * s.c ^ 2 := by
  rw [mass, (rest_eq_intensity_iff f).mpr h, div_mul_cancel₀ _ (pow_ne_zero _ s.hc.ne')]
  rfl

theorem ratio {κ : Type*} [Fintype κ] (f : ι → SeedPair) (g : κ → SeedPair)
    (hg : 0 < rest g) : mass s f / mass s g = rest f / rest g := by
  have hc := s.hc.ne'
  have he := s.he.ne'
  have hn := hg.ne'
  unfold mass
  field_simp

theorem scale_not_fixed (f : ι → SeedPair) (hf : 0 < rest f) (m : ℝ) (hm : 0 < m) :
    ∃ t : Units, t.c = s.c ∧ mass t f = m := by
  have hc := s.hc
  refine ⟨⟨m * s.c ^ 2 / rest f, s.c, by positivity, hc⟩, rfl, ?_⟩
  change m * s.c ^ 2 / rest f * rest f / s.c ^ 2 = m
  rw [div_mul_cancel₀ _ hf.ne',mul_div_cancel_right₀ _ (pow_ne_zero _ hc.ne')]

/-- At fixed rest invariant, the positive one-dimensional energy shell. -/
def shell (f : ι → SeedPair) (p : ℝ) :=
  Real.sqrt ((s.ε * rest f) ^ 2 + s.c ^ 2 * p ^ 2)

def groupSpeed (f : ι → SeedPair) (p : ℝ) := s.c ^ 2 * p / shell s f p

theorem shell_zero (f : ι → SeedPair) : shell s f 0 = s.ε * rest f := by
  simp [shell,Real.sqrt_sq (mul_nonneg s.he.le (rest_nn f))]

theorem shell_derivative (f : ι → SeedPair) (hf : 0 < rest f) (p : ℝ) :
    HasDerivAt (shell s f) (groupSpeed s f p) p := by
  have he := s.he
  have hn : 0 < (s.ε * rest f) ^ 2 + s.c ^ 2 * p ^ 2 := by positivity
  have h := ((((hasDerivAt_id' p).pow 2).const_mul (s.c ^ 2)).const_add
    ((s.ε * rest f) ^ 2)).sqrt hn.ne'
  convert h using 1
  · rfl
  simp only [groupSpeed, shell, Pi.pow_apply]
  ring

theorem curvature (f : ι → SeedPair) (hf : 0 < rest f) :
    HasDerivAt (groupSpeed s f) (mass s f)⁻¹ 0 := by
  have he := s.he
  have hn : shell s f 0 ≠ 0 := by rw [shell_zero]; positivity
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (s.c ^ 2)).div
    (shell_derivative s f hf 0) hn
  convert h using 1
  · rfl
  rw [shell_zero]
  simp only [mass, mul_one, mul_zero, zero_mul, sub_zero, inv_div]
  field_simp

/-- Inverse curvature determines the rest mass without putting m into the shell. -/
theorem inverse_curvature (f : ι → SeedPair) (hf : 0 < rest f) :
    (deriv (deriv (shell s f)) 0)⁻¹ = mass s f := by
  rw [show deriv (shell s f) = groupSpeed s f from funext (fun p =>
    (shell_derivative s f hf p).deriv), (curvature s f hf).deriv, inv_inv]

theorem rest_weights (f : ι → SeedPair) (h : momentumSq f = 0) :
    upWeight f = rest f / 2 ∧ downWeight f = rest f / 2 := by
  have hr := (rest_eq_intensity_iff f).mpr h
  rw [intensity_components] at hr
  unfold momentumSq at h
  have hu : upWeight f = downWeight f := by nlinarith [sq_nonneg ‖coherence f‖]
  constructor <;> linarith

theorem boosted_momentum (f : ι → SeedPair) (h : momentumSq f = 0) (t : ℝ) :
    pz s (squeeze t f) = s.ε * rest f / (2 * s.c) * (t ^ 2 - (t ^ 2)⁻¹) := by
  rw [pz, (squeeze_weights _ _).1, (squeeze_weights _ _).2, (rest_weights f h).1,
    (rest_weights f h).2]
  ring

theorem boosted_shell (f : ι → SeedPair) (h : momentumSq f = 0) (t : ℝ) (ht : 0 < t) :
    energy s (squeeze t f) = shell s f (pz s (squeeze t f)) := by
  have he := s.he
  have hc := s.hc.ne'
  have hr := rest_nn f
  rw [energy,intensity_components,(squeeze_weights _ _).1,(squeeze_weights _ _).2,
    (rest_weights f h).1,(rest_weights f h).2,shell,boosted_momentum s f h]
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  field_simp
  ring

theorem boost_derivative (f : ι → SeedPair) (h : momentumSq f = 0) :
    HasDerivAt (fun t => pz s (squeeze t f)) (2 * s.ε * rest f / s.c) 1 := by
  have hp := (hasDerivAt_id' (1 : ℝ)).pow 2
  simp_rw [boosted_momentum s f h]
  convert (hp.sub (hp.inv (by norm_num))).const_mul (s.ε * rest f / (2 * s.c)) using 1
  norm_num [Pi.pow_apply]
  ring

/-- This family changes momentum, so the quotient of slopes is nondegenerate. -/
theorem inertia_of_boost (f : ι → SeedPair) (h : momentumSq f = 0) (hf : 0 < rest f) :
    deriv (fun t => pz s (squeeze t f)) 1 /
      deriv (fun t => groupSpeed s f (pz s (squeeze t f))) 1 = mass s f := by
  have hc := s.hc
  have he := s.he
  have hp := boost_derivative s f h
  have hz : pz s (squeeze 1 f) = 0 := by simp [boosted_momentum s f h]
  have hv : HasDerivAt (groupSpeed s f) (mass s f)⁻¹ (pz s (squeeze 1 f)) := by
    rw [hz]; exact curvature s f hf
  have hd : HasDerivAt (fun t => groupSpeed s f (pz s (squeeze t f)))
      ((mass s f)⁻¹ * (2 * s.ε * rest f / s.c)) 1 := by
    exact HasDerivAt.comp 1 (h₂ := groupSpeed s f) (h := fun t => pz s (squeeze t f)) hv hp
  rw [hp.deriv, hd.deriv]
  unfold mass
  field_simp

end SeedCore.Bridges.Matter_Inertia_Bridge
