import SeedCore.V5.EYMH.B4EYProbe
import SeedCore.V5.EYMH.B4EYSolved

/-! # Kontrprzykłady do trzech zbyt mocnych równoważności -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord SeedCore.L5_UnifiedEYMHPlebanski

/-- μ = αG r, A = 1, W = H = 1. -/
def linearMass (αG : ℝ) : Fields :=
  profiles (fun r => αG * r) (fun _ => 0) (fun _ => 1) (fun _ => 1)

theorem linearMass_classical (αG a b : ℝ) : ClassicalData a b (linearMass αG) := by
  constructor
  · intro i
    cases i with
    | mass => exact (C1.const a b αG).mul (C1.id a b)
    | logA => exact C1.const a b 0
    | yangMills => exact C1.const a b 1
    | higgs => exact C1.const a b 1
  · simp only [linearMass, profiles, deriv_const']
    exact C1.const a b 0
  · simp only [linearMass, profiles, deriv_const']
    exact C1.const a b 0

theorem linearMass_geometry (αG lam r : ℝ) : GravityAt αG lam (linearMass αG) r := by
  constructor
  · simpa [linearMass, profiles, bfmMassDeriv] using
      (hasDerivAt_const_mul (x := r) αG)
  · simpa [linearMass, profiles, bfmLogADeriv] using hasDerivAt_const r (0 : ℝ)

theorem linearMass_not_matter (αG lam r : ℝ) : ¬ MatterAt lam (linearMass αG) r := by
  intro h
  have he : fluxW (linearMass αG) = (fun _ => 0) := by
    funext x
    simp [fluxW, linearMass, profiles]
  have hw := h.1
  rw [he] at hw
  have hen := hw.unique (hasDerivAt_const r (0 : ℝ))
  simp [radialA, linearMass, profiles] at hen

/-- Nawet przy N = 1/2, αG = 1/4 oraz dowolnym λ oba równania z v4
nie wymuszają pełnej stacjonarności. -/
theorem geometry_alone_counterexample (lam : ℝ) :
    ClassicalData 1 2 (linearMass (1 / 4)) ∧
    (∀ r ∈ Icc (1 : ℝ) 2, radialN (linearMass (1 / 4)) r = 1 / 2 ∧
      GravityAt (1 / 4) lam (linearMass (1 / 4)) r) ∧
    StationaryIn geometry (1 / 4) lam 1 2 (linearMass (1 / 4)) ∧
    ¬ Stationary (1 / 4) lam 1 2 (linearMass (1 / 4)) := by
  have hf := linearMass_classical (1 / 4) 1 2
  have hab : (1 : ℝ) < 2 := by norm_num
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro r hr
    refine ⟨?_, linearMass_geometry _ _ _⟩
    have hn := radial_ne zero_lt_one hr
    change 1 - 2 * ((1 / 4 : ℝ) * r) / r = 1 / 2
    field_simp [hn]
    ring
  · exact (geometry_stationary_iff_v4 _ _ zero_lt_one hab hf.reg).mpr
      (fun r _ => linearMass_geometry _ _ r)
  · intro hs
    have hα : (1 / 4 : ℝ) ≠ 0 := by norm_num
    have he := (stationary_iff_bfm hα lam zero_lt_one hab hf.reg).mp hs
    exact linearMass_not_matter _ _ _ (he (3 / 2) (by constructor <;> norm_num)).2

/-- Przy zerowym sprzężeniu całka jest stacjonarna, choć nie są spełnione
równania materii, nawet na płaskiej metryce. -/
theorem zero_coupling_counterexample (lam : ℝ) :
    Stationary 0 lam 1 2 (linearMass 0) ∧
    (∀ r ∈ Ioo (1 : ℝ) 2, ¬ BFMAt 0 lam (linearMass 0) r) ∧
    ¬ ProbeStationary lam 1 2 (linearMass 0) := by
  have hf := (linearMass_classical 0 1 2).reg
  have hab : (1 : ℝ) < 2 := by norm_num
  refine ⟨(stationary_zero_iff_v4 lam zero_lt_one hab hf).mpr
    (fun r _ => linearMass_geometry _ _ r), fun r _ h => linearMass_not_matter _ _ r h.2, ?_⟩
  intro hs
  have he := (probe_iff_matter lam zero_lt_one hab hf).mp hs
  exact linearMass_not_matter _ _ _ (he (3 / 2) (by constructor <;> norm_num))

/-- Profil z N(1) = 0, W(1) = 1, W'(1) = 0, W''(1) = 2.
Teza dotyczy jednego punktu, nie rozwiązania na całym jego otoczeniu. -/
def horizonJet : Fields := profiles (fun _ => 1 / 2) (fun _ => 0)
  (fun r => 1 + (r - 1) ^ 2) (fun _ => 0)

theorem horizonJet_derivative : deriv (horizonJet yangMills) = fun r => 2 * (r - 1) := by
  funext r
  simp [horizonJet, profiles]

theorem horizon_counterexample :
    radialN horizonJet 1 = 0 ∧ BFMAt 1 0 horizonJet 1 ∧ ¬ NormalAt 1 0 horizonJet 1 := by
  have hn : radialN horizonJet 1 = 0 := by norm_num [radialN, metricN, horizonJet, profiles]
  have hw : HasDerivAt (deriv (horizonJet yangMills)) 2 1 := by
    rw [horizonJet_derivative]
    simpa only [mul_one] using ((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul 2
  have hh : HasDerivAt (deriv (horizonJet higgs)) 0 1 := by
    simp only [horizonJet, profiles, deriv_const']
    exact hasDerivAt_const _ _
  have hg : GravityAt 1 0 horizonJet 1 := by
    unfold GravityAt
    rw [horizonJet_derivative, hn]
    constructor
    · simpa [horizonJet, profiles, bfmMassDeriv] using hasDerivAt_const (1 : ℝ) (1 / 2 : ℝ)
    · simpa [horizonJet, profiles, bfmLogADeriv] using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  refine ⟨hn, ⟨hg, ?_⟩, ?_⟩
  · rw [matter_at_horizon hg one_ne_zero hn hw.differentiableAt hh.differentiableAt,
      horizonJet_derivative]
    norm_num [sourceW, sourceH, horizonJet, profiles]
  · intro h
    have he := hw.unique h.2.1
    rw [accelW, hn, div_zero] at he
    exact two_ne_zero he

end SeedCore.V5.B4EY
