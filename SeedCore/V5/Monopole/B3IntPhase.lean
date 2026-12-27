import SeedCore.V5.Monopole.B3IntAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Zmiana potencjału na obszarze wspólnym

Na małej łacie poza biegunami wybieramy stałe c, dla którego c(x+iy)
omija cięcie logarytmu. Po przejściu do kątów wybór c znika z różnicy
wartości na końcach. Faza jest połową całki modulo 2π.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Real

def phase : ℝ →+ Real.Angle where
  toFun r := ((r / 2 : ℝ) : Real.Angle)
  map_zero' := by simp
  map_add' x y := by rw [add_div, Real.Angle.coe_add]

theorem phase_eq_zero_iff (r : ℝ) :
    phase r = 0 ↔ ∃ z : ℤ, r = (4 * π) * z := by
  change ((r / 2 : ℝ) : Real.Angle) = 0 ↔ _
  rw [Real.Angle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [zsmul_eq_mul] at hz
    exact ⟨z, by linear_combination -2 * hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [zsmul_eq_mul]; ring⟩

/-- Rzut na płaszczyznę zespoloną. -/
def xy : Space →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))

theorem xy_re (n : Space) : (xy n).re = n 0 := rfl
theorem xy_im (n : Space) : (xy n).im = n 1 := rfl

def azimuth (n : Space) : Real.Angle := ((xy n).arg : Real.Angle)

theorem xy_normSq {n : Space} (hn : ‖n‖ = 1) :
    Complex.normSq (xy n) = -(n 2 + 1) * (n 2 + -1) := by
  rw [Complex.normSq_apply, xy_re, xy_im]
  linear_combination unit_coordinates hn

theorem denominators_ne {n : Space} (hn : ‖n‖ = 1) (hx : xy n ≠ 0) :
    n 2 + 1 ≠ 0 ∧ n 2 + -1 ≠ 0 := by
  have he := (Complex.normSq_pos.mpr hx).ne'
  rw [xy_normSq hn] at he
  exact ⟨neg_ne_zero.mp (left_ne_zero_of_mul he), right_ne_zero_of_mul he⟩

theorem potential_change {n : Space} (hn : ‖n‖ = 1) (hx : xy n ≠ 0) (v : Space) :
    potential 1 n v - potential (-1) n v = 2 * (xy v / xy n).im := by
  obtain ⟨hp, hm⟩ := denominators_ne hn hx
  rw [Complex.div_im, xy_re, xy_re, xy_im, xy_im, xy_normSq hn]
  unfold potential minorXY
  field_simp
  ring

/-- Wzór na pochodną podwojonej lokalnej długości geograficznej. -/
theorem transition_deriv {f : ℝ → Space} {t : ℝ} {v : Space} {c : ℂ}
    (hf : HasDerivAt f v t) (hn : ‖f t‖ = 1) (hc : c * xy (f t) ∈ Complex.slitPlane) :
    HasDerivAt (fun r => 2 * (c * xy (f r)).arg)
      (potential 1 (f t) v - potential (-1) (f t) v) t := by
  have hne := Complex.slitPlane_ne_zero hc
  have hl := ((xy.hasFDerivAt.comp_hasDerivAt t hf).const_mul c).clog_real hc
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hl
  rw [potential_change hn (right_ne_zero_of_mul hne)]
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul hne)] at hi
  simpa only [Function.comp_apply, Complex.imCLM_apply, Complex.log_im] using
    hi.const_mul (2 : ℝ)

/-- Dwie wartości w tej samej gałęzi dają różnicę azymutów, bez wkładu c. -/
theorem phase_transition {m n : Space} {c : ℂ}
    (hm : c * xy m ∈ Complex.slitPlane) (hn : c * xy n ∈ Complex.slitPlane) :
    phase (2 * (c * xy n).arg - 2 * (c * xy m).arg) = azimuth n - azimuth m := by
  have hm' := Complex.slitPlane_ne_zero hm
  have hn' := Complex.slitPlane_ne_zero hn
  change (((2 * (c * xy n).arg - 2 * (c * xy m).arg) / 2 : ℝ) : Real.Angle) = _
  rw [show (2 * (c * xy n).arg - 2 * (c * xy m).arg) / 2 =
        (c * xy n).arg - (c * xy m).arg by ring, Real.Angle.coe_sub,
    Complex.arg_mul_coe_angle (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
    Complex.arg_mul_coe_angle (left_ne_zero_of_mul hm') (right_ne_zero_of_mul hm')]
  unfold azimuth
  abel

end SeedCore.V5.B3Int
