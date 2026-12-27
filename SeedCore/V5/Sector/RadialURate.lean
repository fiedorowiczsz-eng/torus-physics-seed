import SeedCore.V5.Sector.RadialUCriterion

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! The value of the source at the initial instant is generally not a
propagation test. Its derivative gives a separate, local obstruction.
This section uses no conservation law or assumed regularity of P,D. -/

variable {n : Fin 3 → ℕ}

def momentRate (b : Mode) (p v : DiracSpinor) : ℝ :=
  (diracInner v (massOp b p) + diracInner p (massOp b v)).re

theorem mass_deriv {p : ℝ → DiracSpinor} {v : DiracSpinor} {t : ℝ}
    (hd : HasDerivAt p v t) (b : Mode) :
    HasDerivAt (fun s => massOp b (p s)) (massOp b v) t := by
  obtain ⟨hl,hr⟩ := (derivative_prod_iff _ _ _).mp hd
  cases b
  · exact (hr.const_smul (-Complex.I)).prodMk (hl.const_smul Complex.I)
  · exact hr.prodMk hl

theorem moment_deriv {p : ℝ → DiracSpinor} {v : DiracSpinor} {t : ℝ}
    (hd : HasDerivAt p v t) (b : Mode) :
    HasDerivAt (fun s => moment b (p s)) (momentRate b (p t) v) t := by
  have hh := (SpinDeriv.iff_vector.mpr hd).inner (SpinDeriv.iff_vector.mpr (mass_deriv hd b))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh

variable [∀ a, NeZero (n a)]

def sourceRate (c : Couplings) (b : Mode) (q : ℝ) (P D : DiracField n)
    (A : LinkArray n) (φ : Sites n → ℝ) (x : Sites n) : ℝ :=
  c.gY * (momentRate b (P x) ((-Complex.I) • radialDW b c.m c.r c.gY (-q) A φ P x) -
    momentRate b (D x) ((-Complex.I) • radialDW b c.m c.r (-c.gY) q A φ D x))

variable {c : Couplings} {b : Mode} {q : ℝ} {P D : ℝ → DiracField n}
  {A E : ℝ → LinkArray n} {φ πh : ℝ → Sites n → ℝ}

theorem DWMaxwell.source_deriv (hd : DWMaxwell c b q P D A E φ)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => source c b (P s x) (D s x))
      (sourceRate c b q (P t) (D t) (A t) (φ t) x) t :=
  ((moment_deriv (hd.1 t x) b).sub (moment_deriv (hd.2.1 t x) b)).const_mul c.gY

/-- If the source changes to first order then the whole profile cannot
stay fixed on any positive time interval, even if the initial acceleration
vanishes identically. -/
theorem RadialSystem.departure_of_rate (hs : RadialSystem c b q P D A E φ πh)
    {x : Sites n} (hn : sourceRate c b q (P 0) (D 0) (A 0) (φ 0) x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ φ t ≠ φ 0 := by
  by_contra! h
  have he : 0 < ε / 2 := by positivity
  have hf (s : ℝ) (h' : s ∈ Set.Icc 0 (ε / 2)) : φ s = φ 0 := by
    rcases h'.1.eq_or_lt with h₀ | hp
    · rw [← h₀]
    · exact h s hp (by linarith [h'.2])
  have hp (s : ℝ) (h' : s ∈ Set.Icc 0 (ε / 2)) : πh s x = 0 :=
    derivative_of_constant_interval he h' (hs.2.1 s x) (fun u hu => congrFun (hf u hu) x)
  have hy (s : ℝ) (h' : s ∈ Set.Icc 0 (ε / 2)) :
      source c b (P s x) (D s x) = lap (φ 0) x - slope c (φ 0 x) := by
    have hk := derivative_of_constant_interval he h' (hs.2.2 s x) hp
    rw [kg, hf s h'] at hk
    exact (sub_eq_zero.mp hk).symm
  exact hn (derivative_of_constant_interval he ⟨le_rfl, he.le⟩ (hs.1.source_deriv 0 x) hy)

end SeedCore.V5.RadialU
