import SeedCore.V5.Optics.B5ShapiroWave
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Prędkość grupowa z dwóch dokładnych fal na torusie. Kolejne torusy mają
coraz dłuższy okres i ten sam krok przestrzenny. Sąsiednie liczby falowe
realizują granicę ilorazu różnicowego, a ich obwiednia wynika z ewolucji 3D.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_OpticalMaxwellLattice

/-- Prędkość obwiedni dudnień dla dwu liczb falowych. -/
def beatSpeed (F : ℝ → ℝ) (k l : ℝ) : ℝ := (F l - F k) / (l - k)

theorem beat_identity (F : ℝ → ℝ) {k l : ℝ} (h : l ≠ k) (t x : ℝ) :
    cos (t * F k - k * x) + cos (t * F l - l * x) =
      2 * cos ((t * (F k + F l) - (k + l) * x) / 2) *
        cos ((l - k) / 2 * (beatSpeed F k l * t - x)) := by
  let a := (t * (F k + F l) - (k + l) * x) / 2
  let b := (l - k) / 2 * (beatSpeed F k l * t - x)
  have he : b = (t * (F l - F k) - (l - k) * x) / 2 := by
    dsimp only [b, beatSpeed]
    have hn := sub_ne_zero.mpr h
    field_simp
  have hm : t * F k - k * x = a - b := by rw [he]; unfold a; ring
  have hp : t * F l - l * x = a + b := by rw [he]; unfold a; ring
  change _ = 2 * cos a * cos b
  rw [hm, hp, cos_sub, cos_add]
  ring

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Obserwacja w rzeczywistej składowej `A 1` po `j` krokach.
Drugi cosinus jest obwiednią. -/
theorem yee_beats {dt ν : ℝ} (ht : dt ≠ 0) (m r : ℤ)
    (hk : |dt * omega ν (waveK0 n m) / 2| < 1)
    (hl : |dt * omega ν (waveK0 n r) / 2| < 1)
    (h : waveK0 n r ≠ waveK0 n m) (j : ℕ) (y : Sites n) :
    let k := waveK0 n m
    let l := waveK0 n r
    let F := yeeOmega dt ν
    let t := (j : ℝ) * dt
    let x := ((y 0).val : ℝ)
    let s := plane (n := n) 0 1 dt ν k 0 + plane 0 1 dt ν l 0
    ((opticalYeeStep dt (fun _ _ => ν) (fun _ _ _ => ν))^[j] s).1 1 y =
      2 * cos ((t * (F k + F l) - (k + l) * x) / 2) *
        cos ((l - k) / 2 * (beatSpeed F k l * t - x)) := by
  dsimp only
  rw [yee_iter_add, seed_plane_iter m hk, seed_plane_iter r hl, ← beat_identity _ h]
  have ha (a : ℤ) : (j : ℝ) * dt * yeeOmega dt ν (waveK0 n a) =
      (j : ℝ) * angle dt (waveOmega0 n a / ν) := by
    rw [yeeOmega, mul_assoc, mul_div_cancel₀ _ ht]
    rfl
  simp [plane, liftState, liftField, ha]

def multipleMode (m : ℤ) (q : ℕ) : ℤ := m * ((q : ℤ) + 1)

def adjacent (N : ℕ) (m : ℤ) (q : ℕ) : ℝ :=
  waveNumber (N * (q + 1)) (multipleMode m q + 1)

theorem multiple_waveNumber (N : ℕ) (m : ℤ) (q : ℕ) :
    waveNumber (N * (q + 1)) (multipleMode m q) = waveNumber N m := by
  unfold waveNumber multipleMode
  push_cast
  have hn : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem adjacent_eq (N : ℕ) (m : ℤ) (q : ℕ) :
    adjacent N m q = waveNumber N m + (2 * π / N) / ((q : ℝ) + 1) := by
  rw [adjacent, ← multiple_waveNumber N m q, waveNumber, waveNumber]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem adjacent_tendsto (N : ℕ) [NeZero N] (m : ℤ) :
    Tendsto (adjacent N m) atTop (𝓝[≠] (waveNumber N m)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * π / (N : ℝ))).comp
      (tendsto_add_atTop_nat 1)
    have h' := h.const_add (waveNumber N m)
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_zero] at h'
    simpa only [show adjacent N m = fun q : ℕ => waveNumber N m + (2 * π / N) / ((q : ℝ) + 1)
      from funext (adjacent_eq N m)] using h'
  · refine Eventually.of_forall fun q => ?_
    change adjacent N m q ≠ waveNumber N m
    rw [adjacent_eq]
    have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
    exact (lt_add_of_pos_right _ (by positivity)).ne'

theorem beats_limit {F : ℝ → ℝ} {v : ℝ} (N : ℕ) [NeZero N] (m : ℤ)
    (hf : HasDerivAt F v (waveNumber N m)) :
    Tendsto (fun q => beatSpeed F (waveNumber N m) (adjacent N m q)) atTop (𝓝 v) := by
  simpa only [Function.comp_def, slope_def_field, beatSpeed] using
    hf.tendsto_slope.comp (adjacent_tendsto N m)

/-- Jedyne założenie o kroku to wnętrze pasma nośnej. Drugi mod
automatycznie mieści się w nim od pewnego okresu. Obie granice pochodzą
z tych samych liczb falowych i tych samych faz kroku. -/
theorem sampled_group_velocities (N : ℕ) [NeZero N] (m : ℤ) {dt ν : ℝ}
    (ht : dt ≠ 0) (h : |dt * omega ν (waveNumber N m) / 2| < 1) :
    let k := waveNumber N m
    (∀ᶠ q in atTop, |dt * omega ν (adjacent N m q) / 2| < 1 ∧ adjacent N m q ≠ k) ∧
    Tendsto (fun q => beatSpeed (yeeOmega dt ν) k (adjacent N m q)) atTop
      (𝓝 (cos (k / 2) / ν / clockCos dt (omega ν k))) ∧
    Tendsto (fun q => beatSpeed (calibrated dt ∘ yeeOmega dt ν) k (adjacent N m q))
      atTop (𝓝 (cos (k / 2) / ν)) := by
  let k := waveNumber N m
  have hc : ContinuousAt (fun z => |dt * omega ν z / 2|) k :=
    (((omega_derivative ν k).continuousAt.const_mul dt).div_const 2).abs
  obtain ⟨hl, hn⟩ := tendsto_nhdsWithin_iff.mp (adjacent_tendsto N m)
  have hb : ∀ᶠ q in atTop, |dt * omega ν (adjacent N m q) / 2| < 1 :=
    hl.eventually (hc.eventually_lt continuousAt_const h)
  refine ⟨hb.and hn, beats_limit N m (yeeOmega_derivative ht h), ?_⟩
  refine (beats_limit N m (omega_derivative ν k)).congr' ?_
  filter_upwards [hb] with q hq
  simp only [beatSpeed, Function.comp_apply, calibrated_yee ht h.le, calibrated_yee ht hq.le]

end SeedCore.V5.B5Shapiro
