import SeedCore.V5.Hydrogen.B6SpinSUExp
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Kąt i kierunek macierzy SU(2)

Każdy element rozkładamy na część skalarną i antyhermitowską. Dla zerowej
części antyhermitowskiej można wybrać dowolny unormowany kierunek.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix SeedCore.L5_SO4Spin

theorem suAdjoint (g : SU2) : g.valᴴ = adjugate g.val := by
  have hu : g.valᴴ * g.val = 1 := g.property.1.1
  have hd : g.val.det = 1 := g.property.2
  calc
    _ = g.valᴴ * (g.val * adjugate g.val) := by rw [mul_adjugate, hd, one_smul, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hu, one_mul]

/-- Połowa rzeczywistego śladu. -/
def scalarPart (g : SU2) : ℝ := (g.val 0 0).re

theorem suTrace (g : SU2) : trace g.val = ((2 * scalarPart g : ℝ) : ℂ) := by
  have ha := suAdjoint g
  rw [adjugate_fin_two] at ha
  have h : star (g.val 0 0) = g.val 1 1 := congrArg (fun M : Spin 1 => M 0 0) ha
  rw [trace_fin_two, ← h, Complex.star_def, Complex.add_conj]
  rfl

theorem suSymm (g : SU2) : g.val + g.valᴴ = (2 * scalarPart g) • (1 : Spin 1) := by
  rw [← Complex.coe_smul, ← suTrace, suAdjoint, adjugate_fin_two, trace_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, add_comm]

theorem scalarPart_bounds (g : SU2) : -1 ≤ scalarPart g ∧ scalarPart g ≤ 1 := by
  have hu : g.valᴴ * g.val = 1 := g.property.1.1
  have hz : (g.valᴴ * g.val) 0 0 = 1 := by rw [hu, Matrix.one_apply_eq]
  rw [spin_one_mul, conjTranspose_apply, conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_add, Complex.ofReal_eq_one] at hz
  have hle : scalarPart g * scalarPart g ≤ 1 :=
    (Complex.re_sq_le_normSq (g.val 0 0)).trans
      ((le_add_of_nonneg_right (Complex.normSq_nonneg (g.val 1 0))).trans_eq hz)
  rw [← sq] at hle
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hle)

/-- Część bezśladowa należy do tej samej algebry co generatory spinu. -/
def suPart (g : SU2) : su2 :=
  ⟨g.val - scalarPart g • (1 : Spin 1), by
    constructor
    · have h : g.valᴴ = (2 * scalarPart g) • (1 : Spin 1) - g.val :=
        eq_sub_of_add_eq ((add_comm _ _).trans (suSymm g))
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, star_trivial, h]
      module
    · rw [trace_sub, trace_smul, trace_one, suTrace, Fintype.card_fin]
      simp [Complex.real_smul, mul_comm]⟩

theorem suDecompose (g : SU2) : g.val = scalarPart g • (1 : Spin 1) + (suPart g).val :=
  by
    change g.val = scalarPart g • (1 : Spin 1) + (g.val - scalarPart g • (1 : Spin 1))
    abel

theorem suPart_sq (g : SU2) :
    (suPart g).val ^ 2 = (scalarPart g ^ 2 - 1) • (1 : Spin 1) := by
  have hu : g.valᴴ * g.val = 1 := g.property.1.1
  have hs : (suPart g).valᴴ = -(suPart g).val := (suPart g).property.1
  rw [suDecompose g, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    star_trivial, hs, ← sub_eq_add_neg] at hu
  have hm : scalarPart g ^ 2 • (1 : Spin 1) - (suPart g).val ^ 2 = 1 := by
    refine Eq.trans ?_ hu
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
      smul_smul, sq]
    abel
  rw [sub_smul, one_smul]
  exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hm).symm

/-- Przykładowy kierunek o kwadracie −I. -/
def areaAxis : su2 :=
  ⟨area, by
    constructor
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [area]
    · simp [area, trace_fin_two]⟩

theorem areaAxis_sq : areaAxis.val ^ 2 = -(1 : Spin 1) := by
  change area ^ 2 = _
  rw [sq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [spin_one_mul, area]

/-- Normalizacja bez dzielenia przez zero w punktach centralnych. -/
theorem normalize_suPart (Y : su2) (s : ℝ) (h : Y.val ^ 2 = -(s ^ 2) • (1 : Spin 1)) :
    ∃ X : su2, X.val ^ 2 = -(1 : Spin 1) ∧ s • X = Y := by
  by_cases hs : s = 0
  · subst s
    have hz : Y.val ^ 2 = 0 := by simpa using h
    have hy : Y.val = 0 := by
      open scoped ComplexOrder in
        apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [show Y.valᴴ = -Y.val from Y.property.1, neg_mul, ← sq, hz, neg_zero]
    exact ⟨areaAxis, areaAxis_sq, by rw [zero_smul]; exact Subtype.ext hy.symm⟩
  refine ⟨s⁻¹ • Y, ?_, smul_inv_smul₀ hs Y⟩
  change (s⁻¹ • Y.val) ^ 2 = _
  rw [smul_pow, h, smul_smul, inv_pow, mul_neg,
    inv_mul_cancel₀ (pow_ne_zero 2 hs), neg_one_smul]

/-- Parametryzacja całej grupy, z kątem należącym do przedziału [0,π]. -/
theorem suAngle (g : SU2) :
    ∃ (t : ℝ) (X : su2), 0 ≤ t ∧ t ≤ Real.pi ∧ X.val ^ 2 = -(1 : Spin 1) ∧
      g.val = Real.cos t • (1 : Spin 1) + Real.sin t • X.val := by
  let t := Real.arccos (scalarPart g)
  have hc : Real.cos t = scalarPart g :=
    Real.cos_arccos (scalarPart_bounds g).1 (scalarPart_bounds g).2
  have hs : (suPart g).val ^ 2 = -(Real.sin t ^ 2) • (1 : Spin 1) := by
    have h := Real.sin_sq_add_cos_sq t
    rw [hc] at h
    rw [suPart_sq, show scalarPart g ^ 2 - 1 = -(Real.sin t ^ 2) by linarith]
  obtain ⟨X,hX,hY⟩ := normalize_suPart (suPart g) _ hs
  refine ⟨t, X, Real.arccos_nonneg _, Real.arccos_le_pi _, hX, ?_⟩
  have hy : Real.sin t • X.val = (suPart g).val := congrArg Subtype.val hY
  rw [hc, hy, ← suDecompose]

end SeedCore.V5.B6Spin
end
