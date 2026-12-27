import SeedCore.V5.Optics.B5ShapiroJet
import SeedCore.V5.Optics.B5ShapiroObserved

/-!
Pochodna fazy transmisji dla dowolnej wartości niezerowej transmitancji.
Odejmujemy stałą fazę odniesienia przez dzielenie zespolone. Nie trzeba
wybierać gałęzi globalnie ani zakładać, że faza nie dochodzi do π.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real ComplexConjugate Filter Topology

def centeredPhase (f : ℝ → ℂ) (w u : ℝ) : ℝ := Complex.arg (f u / f w)

variable {f g : ℝ → ℂ} {a b : ℂ} {w : ℝ}

theorem arg_slope (hf : HasDerivAt f a w) (h : f w ∈ Complex.slitPlane) :
    HasDerivAt (fun u => Complex.arg (f u)) (a / f w).im w := by
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt w (hf.clog_real h)
  simpa [Function.comp_def, Complex.log_im] using hi

theorem centered_slope (hf : HasDerivAt f a w) (h : f w ≠ 0) :
    HasDerivAt (centeredPhase f w) (a / f w).im w := by
  have hu : f w / f w ∈ Complex.slitPlane := by rw [div_self h]; exact Complex.one_mem_slitPlane
  have hv := arg_slope (hf.div_const (f w)) hu
  simp only [div_self h, div_one] at hv
  exact hv

/-- Tam, gdzie gałąź główna jest regularna, obie pochodne są identyczne. -/
theorem centered_eq (hf : DifferentiableAt ℝ f w) (h : f w ∈ Complex.slitPlane) :
    deriv (centeredPhase f w) w = deriv (fun u => Complex.arg (f u)) w := by
  rw [(centered_slope hf.hasDerivAt (Complex.slitPlane_ne_zero h)).deriv,
    (arg_slope hf.hasDerivAt h).deriv]

set_option maxHeartbeats 800000 in
theorem centered_quotient (hf : HasDerivAt f a w) (hg : HasDerivAt g b w)
    (hu : f w ≠ 0) (hv : g w ≠ 0) :
    HasDerivAt (centeredPhase (fun z => conj (f z) / conj (g z)) w)
      ((b / g w).im - (a / f w).im) w := by
  have hp : conj (f w) ≠ 0 := by simpa using hu
  have hq : conj (g w) ≠ 0 := by simpa using hv
  have he : (conj a * conj (g w) - conj (f w) * conj b) / conj (g w) ^ 2 /
      (conj (f w) / conj (g w)) = conj (a / f w - b / g w) := by
    rw [map_sub, map_div₀, map_div₀]
    field_simp
  refine (centered_slope ((conj_derivative hf).div (conj_derivative hg) hq)
    (div_ne_zero hp hq)).congr_deriv ?_
  simp only [Pi.div_apply, he, Complex.conj_im, Complex.sub_im]
  ring

/-- Iloraz transmisji stosu i równolicznego odcinka próżni, wyłącznie
z odczytów po rzeczywistym kroku 3D. -/
def measuredRatio (N : ℕ) [NeZero N] (dt : ℝ) (r j : ℕ) (W : List (ℝ × ℝ)) (w : ℝ) : ℂ :=
  observedT N dt r j W w / observedT N dt r j (List.replicate W.length (1, 1)) w

/-- Częstość fizyczna Ω, długość komórki h, czas kroku h dt. -/
def measuredSlope (N : ℕ) [NeZero N] (dt : ℝ) (r j : ℕ) (W : List (ℝ × ℝ)) (h Ω : ℝ) : ℝ :=
  deriv (centeredPhase (fun u => measuredRatio N dt r j W (calibrated dt (h * u))) Ω) Ω

variable {N : ℕ} [NeZero N] {dt : ℝ} {r j : ℕ} {W : List (ℝ × ℝ)} {X Y : Jet}

theorem Jet.Represents.measured (hx : X.Represents w W)
    (hw : OpenBand w) (ht : |dt * w / 2| < 1)
    (hW : ∀ z ∈ W, 0 < z.1 ∧ 0 < z.2)
    (hl : j ≤ W.length + r) (hr : W.length + r + 1 + j < N) :
    (measuredScatter N dt w W r j).1 = X.a ∧
    HasDerivAt (fun u => (measuredScatter N dt u W r j).1) X.da w := by
  have hc : ContinuousAt (fun z : ℝ => |dt * z / 2|) w := by fun_prop
  refine ⟨?_, hx.first.congr_of_eventuallyEq ?_⟩
  · rw [measuredScatter_eq hw ht hW r j hl hr, hx.value]
  · filter_upwards [hw.near, hc.eventually_lt continuousAt_const ht] with u hu hv
    exact congrArg Prod.fst (measuredScatter_eq hu hv hW r j hl hr)

theorem measuredRatio_slope (hx : X.Represents w W)
    (hy : Y.Represents w (List.replicate W.length (1, 1)))
    (hw : OpenBand w) (ht : |dt * w / 2| < 1)
    (hW : ∀ z ∈ W, 0 < z.1 ∧ 0 < z.2)
    (hl : j ≤ W.length + r) (hr : W.length + r + 1 + j < N) :
    HasDerivAt (centeredPhase (measuredRatio N dt r j W) w)
      ((X.da / X.a).im - (Y.da / Y.a).im) w := by
  have hz : ∀ z ∈ List.replicate W.length ((1, 1) : ℝ × ℝ), 0 < z.1 ∧ 0 < z.2 := by
    intro z h
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
    norm_num
  obtain ⟨ha, hp⟩ := hx.measured hw ht hW hl hr
  obtain ⟨hb, hq⟩ := hy.measured (N := N) (r := r) (j := j) hw ht hz
    (by simpa using hl) (by simpa using hr)
  have he : measuredRatio N dt r j W = fun z =>
      conj (measuredScatter N dt z (List.replicate W.length (1, 1)) r j).1 /
        conj (measuredScatter N dt z W r j).1 := by
    funext z
    rw [measuredRatio, observedT, observedT, inv_div_inv]
  rw [he, ← ha, ← hb]
  apply centered_quotient hq hp
  · rw [hb]
    exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hy.bounds hw).1)
  · rw [ha]
    exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hx.bounds hw).1)

set_option maxHeartbeats 800000 in
/-- Równość z pochodną fazy rzeczywistego odczytu po częstości fizycznej. -/
theorem measuredSlope_eq {h Ω : ℝ} (hd : dt ≠ 0)
    (hx : X.Represents (calibrated dt (h * Ω)) W)
    (hy : Y.Represents (calibrated dt (h * Ω)) (List.replicate W.length (1, 1)))
    (hw : OpenBand (calibrated dt (h * Ω))) (ht : |dt * calibrated dt (h * Ω) / 2| < 1)
    (hW : ∀ z ∈ W, 0 < z.1 ∧ 0 < z.2)
    (hl : j ≤ W.length + r) (hr : W.length + r + 1 + j < N) :
    measuredSlope N dt r j W h Ω =
      h * cos (dt * (h * Ω) / 2) * ((X.da / X.a).im - (Y.da / Y.a).im) := by
  have hu : HasDerivAt (fun u : ℝ => h * u) h Ω := by simpa using (hasDerivAt_id' Ω).const_mul h
  have hg := (calibrated_derivative dt (h * Ω) hd).comp (h := fun u => h * u) Ω hu
  have hr' := (measuredRatio_slope hx hy hw ht hW hl hr).comp Ω hg
  exact hr'.deriv.trans (by ring)

end SeedCore.V5.B5Shapiro
