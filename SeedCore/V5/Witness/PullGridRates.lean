import SeedCore.V5.Witness.PullGridProbe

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
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.PullGrid

open SeedCore.V5.Slab SeedCore.V5.LightU

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

open Filter Topology

/-!
Two probes distinguish individual alignment from a vanishing net source.
Their initial derivatives test independent linear forms in (m,r).
The electric kick does not enter the initial spinor derivative.
-/

def skewDot (v w V W : SeedPair) : ℝ :=
  2 * (star V.1 * w.2 + star v.1 * W.2 - (star V.2 * w.1 + star v.2 * W.1)).im

theorem skew_deriv {f g : ℝ → SeedPair} {u v : SeedPair} {t : ℝ}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => skew (f s) (g s)) (skewDot (f t) (g t) u v) t := by
  obtain ⟨hl, hr⟩ := (derivative_prod_iff _ _ _).mp hf
  obtain ⟨hl', hr'⟩ := (derivative_prod_iff _ _ _).mp hg
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    ((hl.star.mul hr').sub (hr.star.mul hl'))).const_mul 2

theorem spin_jet (m r q v : ℝ) (x : Site) :
    HasDerivAt (fun t => (evolve m r q (kick v) t).1 x) ((dv m r q (kick v)).1 x) 0 := by
  have hh := ((derivative_prod_iff _ _ _).mp (evolve_dynamics m r q (kick v) 0)).1
  rw [evolve_zero] at hh
  exact hasDerivAt_pi.mp hh x

theorem spin_origin (m r q v : ℝ) :
    (dv m r q (kick v)).1 0 = (0, -Complex.I * ((m : ℂ) + r)) := by
  apply Prod.ext <;> simp [dv, kick, twoH, mw, vz, sheet_zero, gridLink_zero,
    seedMatter, occupied, shifted_ne]
  ring

theorem spin_adjacent (m r q v : ℝ) :
    (dv m r q (kick v)).1 (after 0 0) = (0, Complex.I * r) := by
  apply Prod.ext <;> simp [dv, kick, twoH, mw, vz, sheet_zero, gridLink_zero,
    seedMatter, occupied, shifted_ne, twoSites_twice]
  ring

theorem probe_deriv (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    {a : Fin 3} (ha : a ≠ 2) :
    HasDerivAt (fun t => component c b q 0 (path h c q v t) a 0 (probe a))
      (if a = 0 then 2*c.r else -4*(c.m + c.r)) 0 := by
  simp only [path, Function.comp_apply, probe_slab _ _ _ _ _ ha]
  refine (skew_deriv (spin_jet c.m c.r q v 0) (spin_jet c.m c.r q v (after a 0))).congr_deriv ?_
  rw [evolve_zero, spin_origin]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rw [spin_adjacent]
    simp [skewDot, kick, seedMatter, occupied, shifted_ne]
  · rw [after_one, spin_origin]
    simp [skewDot, kick, seedMatter, occupied]
    ring

theorem probe_nonzero (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    {a : Fin 3} (ha : a ≠ 2) (hr : (if a = 0 then 2*c.r else -4*(c.m + c.r)) ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), component c b q 0 (path h c q v t) a 0 (probe a) ≠ 0 := by
  have h₀ : component c b q 0 (path h c q v 0) a 0 (probe a) = 0 := by
    rw [path, Function.comp_apply, evolve_zero]
    exact initial_colour h c b q v 0 a 0 (probe a)
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp (probe_deriv h c b q v ha)
  filter_upwards [ht.eventually_ne hr] with t hs
  intro he
  simp only [zero_add, h₀, he, sub_zero, smul_zero] at hs
  exact hs rfl

theorem probe_choice (c : Couplings) (hm : c.m ≠ 0 ∨ c.r ≠ 0) :
    ∃ a : Fin 3, a ≠ 2 ∧ (if a = 0 then 2*c.r else -4*(c.m + c.r)) ≠ 0 := by
  by_cases hr : c.r = 0
  · refine ⟨1, by decide, ?_⟩
    simp [hr, hm.resolve_right (not_not.mpr hr)]
  · exact ⟨0, by decide, by simp [hr]⟩

/-- This is a statement about the two physical fundamental fields on the
lifted trajectory. Both individual currents lose alignment immediately,
even though their sum vanishes at every site and every time. -/
theorem individual_departure (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    (hm : c.m ≠ 0 ∨ c.r ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i, ¬ Aligned c b q i (path h c q v t) := by
  obtain ⟨a, ha, hr⟩ := probe_choice c hm
  filter_upwards [probe_nonzero h c b q v ha hr] with t ht
  intro i hi
  have he := hi.probe_zero a
  fin_cases i
  · exact ht he
  · have hc : singletCurrent c b q (path h c q v t) :=
      (parity h).cancel_slab c b q _
    have hh := component_cancel hc a 0 (probe a)
    change component c b q 1 (path h c q v t) a 0 (probe a) = 0 at he
    rw [he, add_zero] at hh
    exact ht hh


/-- The diagonal kinetic coefficient is real. -/
theorem vz_real (q : ℝ) (a : Plane) (x : Site) : star (vz q a x) = vz q a x := by
  simp [vz]
  ring

/-- No Wilson hopping and no mass leave the initially empty right
component empty. The proof uses its pointwise squared norm. -/
theorem pure_left (q v t : ℝ) (x : Site) :
    ((evolve 0 0 q (kick v) t).1 x).2 = 0 := by
  let w := evolve 0 0 q (kick v)
  let f : ℝ → ℂ := fun u => ((w u).1 x).2
  have hd (u : ℝ) : HasDerivAt f (Complex.I * vz (-q) (w u).2.1 x * f u) u := by
    have hs := ((derivative_prod_iff _ _ _).mp (evolve_dynamics 0 0 q (kick v) u)).1
    have hx := ((derivative_prod_iff _ _ _).mp (hasDerivAt_pi.mp hs x)).2
    refine hx.congr_deriv ?_
    simp [dv, twoH, mw, f, w]
    ring
  have hn (u : ℝ) : HasDerivAt (fun s => star (f s) * f s) 0 u := by
    refine ((hd u).star.mul (hd u)).congr_deriv ?_
    simp only [star_mul, vz_real, show star Complex.I = -Complex.I by simp]
    ring
  have hh := is_const_of_deriv_eq_zero (fun u => (hn u).differentiableAt)
    (fun u => (hn u).deriv) t 0
  have hf : f 0 = 0 := by
    simp only [f, w, evolve_zero]
    rfl
  change star (f t) * f t = star (f 0) * f 0 at hh
  rw [hf, mul_zero] at hh
  rcases mul_eq_zero.mp hh with h|h
  · exact star_eq_zero.mp h
  · exact h

theorem light_zero (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    (hm : c.m = 0) (hr : c.r = 0) (t : ℝ) (i : Fin 2) (a : Fin 3)
    (x : Sites n) (K : Color) : component c b q i (path h c q v t) a x K = 0 := by
  rw [path, Function.comp_apply, hm, hr]
  exact polar_colour (parity h) c b q _ (pure_left q v t) i a x K

/-- For either flavour the condition for permanent *individual* alignment
in this launch family is exactly m = r = 0. No condition on q or v is
needed for this distinction. The summed colour source is always zero. -/
theorem alignment_iff (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ) (i : Fin 2) :
    (∀ t, Aligned c b q i (path h c q v t)) ↔ c.m = 0 ∧ c.r = 0 := by
  constructor
  · intro ha
    by_contra hn
    have hm : c.m ≠ 0 ∨ c.r ≠ 0 := by
      by_cases he : c.m = 0
      · exact Or.inr fun hr => hn ⟨he,hr⟩
      · exact Or.inl he
    obtain ⟨t, ht⟩ := (individual_departure h c b q v hm).exists
    exact ht i (ha t)
  · rintro ⟨hm, hr⟩ t
    exact Aligned.of_zero (light_zero h c b q v hm hr t i)

/-- The same criterion expressed solely by the unrestricted Cauchy
problem on n. No symmetry or alignment is required of z in the hypotheses. -/
theorem motion_alignment_iff (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) {z : ℝ → Duo n}
    (hi : z 0 = start h v) (hz : Motion (duo c b q) z) (i : Fin 2) :
    (∀ t, Aligned c b q i (z t)) ↔ c.m = 0 ∧ c.r = 0 := by
  rw [(launch h c b q v hy hv).pair.certified.unique z hi hz]
  exact alignment_iff h c b q v i

end SeedCore.V5.PullGrid
