import SeedCore.V5.Optics.B5ShapiroScatter
import SeedCore.V5.Optics.B5ShapiroSmooth

/-!
Pierwsza wariacja transmitancji względem siły zaburzenia w stosie warstw.
Dopuszczamy różne profile elektryczne i magnetyczne, w tym pełną metrykę SEED.
Współczynniki odbite są wyznaczone przez warunki brzegowe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open ComplexConjugate Filter Topology

set_option maxHeartbeats 800000

variable {w : ℝ}

theorem OpenBand.near (hw : OpenBand w) : ∀ᶠ u in 𝓝 w, OpenBand u := by
  have hc : ContinuousAt (fun u : ℝ => |1 * u / 2|) w := by fun_prop
  filter_upwards [eventually_ne_nhds hw.active,
    hc.eventually_lt continuousAt_const hw.propagating] with u hu hb
  exact ⟨hu, hb⟩

private theorem cast_smooth {z : ℝ × ℝ} {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 2 (fun p => (f p : ℂ)) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z hf

private theorem conj_smooth {z : ℝ × ℝ} {f : ℝ × ℝ → ℂ} (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 2 (fun p => conj (f p)) z :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z hf

private theorem div_smooth {z : ℝ × ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (hn : g z ≠ 0) :
    ContDiffAt ℝ 2 (fun p => f p / g p) z := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

theorem run_smooth (w : ℝ) (L : List Layer) (u : ℝ × ℝ → ℂ × ℂ)
    (hu : ContDiffAt ℝ 2 u (w, 0)) :
    ContDiffAt ℝ 2 (fun z => run z.1 (weights L z.2) (u z)) (w, 0) := by
  induction L generalizing u with
  | nil => exact hu
  | cons c L ih =>
    have he : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (c.electric z.2 : ℂ)) (w, 0) :=
      cast_smooth (c.smoothE.comp (w, 0) contDiffAt_snd)
    have hp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (c.magnetic z.2 : ℂ)) (w, 0) :=
      cast_smooth (c.smoothP.comp (w, 0) contDiffAt_snd)
    have hw : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (z.1 : ℂ)) (w, 0) := cast_smooth contDiffAt_fst
    have hv := hu.snd.sub ((he.mul (hw.pow 2)).mul hu.fst)
    exact ih _ ((hu.fst.add (hp.mul hv)).prodMk hv)

theorem unitFlux_smooth (hw : OpenBand w) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => unitFlux z.1) (w, 0) := by
  have hn : 1 - (1 * w / 2) ^ 2 ≠ 0 := by
    have hp := clockCos_pos hw.propagating
    rw [clockCos_eq] at hp
    exact (Real.sqrt_pos.mp hp).ne'
  have hc : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => clockCos 1 z.1) (w, 0) := by
    simp_rw [clockCos_eq]
    exact (ContDiffAt.sqrt (by fun_prop) hn)
  have ht : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (z.1 : ℂ)) (w, 0) := cast_smooth contDiffAt_fst
  exact ((ht.pow 2).div_const 2).add ((contDiffAt_const.mul ht).mul (cast_smooth hc))

theorem scatter_smooth (hw : OpenBand w) (L : List Layer) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => scatter z.1 (weights L z.2)) (w, 0) := by
  have ha := unitFlux_smooth hw
  have hb := conj_smooth ha
  have hv := run_smooth w L (fun z => (1, unitFlux z.1)) (contDiffAt_const.prodMk ha)
  have hα := div_smooth (hv.snd.sub (hb.mul hv.fst)) (ha.sub hb) hw.gap
  exact hα.prodMk (hv.fst.sub hα)

/-- Iloraz transmisji stosu i transmisji tego samego odcinka próżni. -/
def relative (L : List Layer) (w t : ℝ) : ℂ :=
  transmission w (weights L t) / transmission w (weights L 0)

def excessPhase (L : List Layer) (w t : ℝ) : ℝ := Complex.arg (relative L w t)

theorem relative_eq (L : List Layer) (w t : ℝ) :
    relative L w t = conj (scatter w (weights L 0)).1 / conj (scatter w (weights L t)).1 := by
  rw [relative, transmission, transmission, inv_div_inv]

theorem relative_zero (hw : OpenBand w) (L : List Layer) : relative L w 0 = 1 := by
  rw [relative_eq, div_self (by simpa using scatter_first_ne hw (weights L 0))]

theorem excessPhase_smooth (hw : OpenBand w) (L : List Layer) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => excessPhase L z.1 z.2) (w, 0) := by
  refine arg_smooth_at_one (z := (w, 0)) (f := fun z => relative L z.1 z.2)
    (relative_zero hw L) ?_
  simp_rw [relative_eq]
  have hs : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => conj (scatter z.1 (weights L z.2)).1) (w, 0) :=
    conj_smooth (scatter_smooth hw L).fst
  have hz : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (z.1, (0 : ℝ))) (w, 0) :=
    contDiffAt_fst.prodMk contDiffAt_const
  have hu : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => conj (scatter z.1 (weights L 0)).1) (w, 0) :=
    hs.comp (f := fun z : ℝ × ℝ => (z.1, (0 : ℝ)))
      (g := fun z : ℝ × ℝ => conj (scatter z.1 (weights L z.2)).1) (w, 0) hz
  have hn : conj (scatter w (weights L 0)).1 ≠ 0 := by
    simpa using scatter_first_ne hw (weights L 0)
  exact div_smooth hu hs hn

/-- Współczynnik fazy na jednostkę kontrastu. -/
def phaseRate (w : ℝ) : ℝ := w / clockCos 1 w

private theorem gap_rate (hw : OpenBand w) (a b : ℂ) :
    Complex.I * ((phaseRate w : ℂ) * ((a + b) / 2)) *
       (unitFlux w - conj (unitFlux w)) = -(a + b) * (w : ℂ) ^ 2 := by
  rw [unitFlux_gap, phaseRate, Complex.ofReal_div]
  have hc := Complex.ofReal_ne_zero.mpr (clockCos_pos hw.propagating).ne'
  calc
    _ = Complex.I ^ 2 * (a + b) * (w : ℂ) ^ 2 := by
      field_simp
    _ = _ := by rw [Complex.I_sq]; ring

private theorem one_cell_rate (hw : OpenBand w) (a b : ℂ) :
    (-(a * (w : ℂ) ^ 2) - conj (unitFlux w) *
      (b * (unitFlux w - (w : ℂ) ^ 2) + -(a * (w : ℂ) ^ 2))) /
        (unitFlux w - conj (unitFlux w)) =
      freeFactor w * (Complex.I * ((phaseRate w : ℂ) * ((a + b) / 2))) := by
  rw [div_eq_iff hw.gap, mul_assoc (freeFactor w), gap_rate hw, freeFactor]
  linear_combination -b * hw.prod

theorem alpha_cell_derivative (hw : OpenBand w) (c : Layer) :
    HasDerivAt (fun t => (scatter w (weights [c] t)).1)
      (freeFactor w * (Complex.I * ((phaseRate w * c.weight : ℝ) : ℂ))) 0 := by
  have he := (c.smoothE.differentiableAt two_ne_zero).hasDerivAt.ofReal_comp
  have hp := (c.smoothP.differentiableAt two_ne_zero).hasDerivAt.ofReal_comp
  have hv := ((he.mul_const ((w : ℂ) ^ 2)).mul_const 1).const_sub (unitFlux w)
  have hd := (hv.sub (((hp.mul hv).const_add 1).const_mul (conj (unitFlux w)))).div_const
    (unitFlux w - conj (unitFlux w))
  refine hd.congr_deriv ?_
  simp only [c.e0, c.p0, Complex.ofReal_one, one_mul, mul_one, Layer.weight,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add]
  exact one_cell_rate hw _ _

theorem alpha_derivative (hw : OpenBand w) (L : List Layer) :
    HasDerivAt (fun t => (scatter w (weights L t)).1)
      (freeFactor w ^ L.length * (Complex.I * ((phaseRate w * contrast L : ℝ) : ℂ))) 0 := by
  induction L with
  | nil =>
    have hc : (fun t => (scatter w (weights [] t)).1) = fun _ : ℝ => (1 : ℂ) := by
      funext t
      simp [weights, scatter_nil hw]
    rw [hc]
    simpa [contrast] using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  | cons c L ih =>
    have hb (R : List Layer) : DifferentiableAt ℝ (fun t => (scatter w (weights R t)).2) 0 :=
      ((scatter_smooth hw R).snd.comp 0
        (show ContDiffAt ℝ 2 (fun t : ℝ => (w, t)) 0 from contDiffAt_const.prodMk contDiffAt_id)
      ).differentiableAt two_ne_zero
    have hr := ((alpha_cell_derivative hw c).mul ih).add
      ((hb [c]).hasDerivAt.mul (conj_derivative (hb L).hasDerivAt))
    refine (hr.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [weights_zero, scatter_vacuum hw, List.length_cons, List.length_nil,
        pow_zero, pow_succ, one_mul, map_zero, mul_zero, zero_mul, zero_add, add_zero,
        contrast_cons, Complex.ofReal_mul, Complex.ofReal_add]
      ring
    · exact Eventually.of_forall fun t =>
        congrArg Prod.fst (scatter_append hw (weights [c] t) (weights L t))

theorem relative_derivative (hw : OpenBand w) (L : List Layer) :
    HasDerivAt (relative L w) (Complex.I * ((phaseRate w * contrast L : ℝ) : ℂ)) 0 := by
  have hq := conj_derivative (alpha_derivative hw L)
  have hn : conj (scatter w (weights L 0)).1 ≠ 0 := by
    simpa using scatter_first_ne hw (weights L 0)
  have h := (hasDerivAt_const (0 : ℝ) (conj (scatter w (weights L 0)).1)).div hq hn
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall (relative_eq L w))
  have h0 : freeFactor w ^ L.length = (scatter w (weights L 0)).1 := by
    rw [weights_zero, scatter_vacuum hw]
  rw [h0, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  field_simp
  ring

theorem excessPhase_derivative (hw : OpenBand w) (L : List Layer) :
    HasDerivAt (excessPhase L w) (phaseRate w * contrast L) 0 :=
  arg_derivative_at_one (relative_zero hw L) (relative_derivative hw L)

end SeedCore.V5.B5Shapiro
