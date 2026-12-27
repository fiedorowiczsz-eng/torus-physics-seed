import SeedCore.V5.EYMH.B4EYBridge

/-!
# Kontrola na gałęzi abelowej sektora EYMH

Stałe profile `W = 0, H = 1` dają masę `M - αG/(2r)`.
To bezpośrednia weryfikacja rozwiązania statycznego, bez twierdzenia o jego jednoznaczności.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord SeedCore.L5_UnifiedEYMHPlebanski

def abelian (αG M : ℝ) : Fields :=
  profiles (fun r => M - αG / (2 * r)) (fun _ => 0) (fun _ => 0) (fun _ => 1)

theorem abelian_mass (αG M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (abelian αG M mass) (αG / (2 * r ^ 2)) r := by
  have hd := (hasDerivAt_const r αG).fun_div ((hasDerivAt_id' r).const_mul 2)
    (mul_ne_zero two_ne_zero hr)
  refine (hd.const_sub M).congr_deriv ?_
  field_simp [hr]
  ring

theorem abelian_metric (αG M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    radialN (abelian αG M) r = 1 - 2 * M / r + αG / r ^ 2 := by
  unfold radialN metricN
  simp only [abelian, profiles]
  field_simp [hr]
  ring

theorem abelian_classical (αG M : ℝ) {a b : ℝ} (ha : 0 < a) :
    ClassicalData a b (abelian αG M) := by
  constructor
  · intro i
    cases i with
    | mass =>
      have hc : ContinuousOn (fun r => αG / (2 * r ^ 2)) (Icc a b) :=
        continuousOn_const.div ((continuousOn_pow 2).const_mul 2)
          (fun _ hr => mul_ne_zero two_ne_zero (pow_ne_zero 2 (radial_ne ha hr)))
      exact C1.of_derivative hc (fun _ hr => abelian_mass αG M (radial_ne ha hr))
    | logA => exact C1.const a b 0
    | yangMills => exact C1.const a b 0
    | higgs => exact C1.const a b 1
  · simp only [abelian, profiles, deriv_const']
    exact C1.const a b 0
  · simp only [abelian, profiles, deriv_const']
    exact C1.const a b 0

theorem abelian_bfm (αG lam M : ℝ) {r : ℝ} (hr : r ≠ 0) : BFMAt αG lam (abelian αG M) r := by
  have ew : fluxW (abelian αG M) = (fun _ => 0) := by funext x; simp [fluxW, abelian, profiles]
  have eh : fluxH (abelian αG M) = (fun _ => 0) := by funext x; simp [fluxH, abelian, profiles]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine (abelian_mass αG M hr).congr_deriv ?_
    simp [bfmMassDeriv, abelian, profiles, div_eq_mul_inv]
  · simpa [abelian, profiles, bfmLogADeriv] using hasDerivAt_const r (0 : ℝ)
  · rw [ew]
    simpa [abelian, profiles] using hasDerivAt_const r (0 : ℝ)
  · rw [eh]
    simpa [abelian, profiles] using hasDerivAt_const r (0 : ℝ)

/-- Rozwiązanie stacjonarne na dowolnym pierścieniu. -/
theorem abelian_stationary {αG : ℝ} (hα : αG ≠ 0) (lam M : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : Stationary αG lam a b (abelian αG M) :=
  (stationary_iff_bfm hα lam ha hab (abelian_classical αG M ha).reg).mpr
    (fun _ hr => abelian_bfm αG lam M (ha.trans hr.1).ne')

end SeedCore.V5.B4EY
