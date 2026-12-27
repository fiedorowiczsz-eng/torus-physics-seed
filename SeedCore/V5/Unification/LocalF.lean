import SeedCore.V5.Unification.LocalFMatter
import SeedCore.V5.Unification.UniLocal

/-!
The derivative of the unified potential along a probe splits into the bosonic
slope of B1YM and the weighted sum of the individual matter slopes. The left
turn has velocity minus the electric test direction. The scalar shift has
velocity plus the scalar test direction.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell (derivative_prod_iff)
open SeedCore.V5.B1YM SeedCore.V5.Product
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LocalF

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ}

/-- Lift a B1YM path, keeping the real connection and all doublets fixed. -/
theorem vary_rate (w : Config n ι) (p : Mom n) {f : ℝ → Fields n}
    (hf : HasDerivAt f (tangent (bare w) p) 0) :
    HasDerivAt (fun t => vary w (f t)) (push w p) 0 := by
  obtain ⟨hu, hr⟩ := (derivative_prod_iff _ _ _).mp hf
  have hφ := ((derivative_prod_iff _ _ _).mp hr).1
  exact (hu.prodMk hφ).prodMk (hasDerivAt_const _ w.2)

variable [∀ a, NeZero (n a)]

/-- Only pointwise differentiability of the total potential is needed. -/
theorem potential_slope (d : Model ι) (w : Config n ι)
    (hV : DifferentiableAt ℝ (vEnergy d) w) (p : Mom n) {f : ℝ → Fields n}
    (h₀ : f 0 = bare w) (hf : HasDerivAt f (tangent (bare w) p) 0)
    (J : ι → ℝ) (hJ : ∀ i, HasDerivAt (fun t => matterTerm d (vary w (f t)) i) (J i) 0) :
    fderiv ℝ (vEnergy d) w (push w p) =
      fderiv ℝ (bosonic d.c) (bare w) (tangent (bare w) p) + d.weight * ∑ i, J i := by
  have hm : HasDerivAt (fun t => ∑ i, matterTerm d (vary w (f t)) i) (∑ i, J i) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hJ i
  have hb := ((bosonic_smooth d.c (n := n) (k := 1)).differentiable one_ne_zero
    (f 0)).hasFDerivAt.comp_hasDerivAt 0 hf
  have hv : DifferentiableAt ℝ (vEnergy d) (vary w (f 0)) := by
    rw [h₀, vary_bare]
    exact hV
  have ht := hv.hasFDerivAt.comp_hasDerivAt 0 (vary_rate w p hf)
  have he := ht.unique (hb.add (hm.const_mul d.weight))
  rw [h₀, vary_bare] at he
  exact he

/-- All three colour components, with no constraint on the SU(2) matrix argument. -/
theorem forceU_colour (d : Model ι) (w : Config n ι)
    (hV : DifferentiableAt ℝ (vEnergy d) w) (a : Fin 3) (x : Sites n) (K : Color) :
    trPair ((forceU d w).1 a x).val K.val = colourRHS d w a x K := by
  have h := potential_slope d w hV (-(electricTest a x K))
    (linkCurve_zero (bare w) a x K)
    (by rw [map_neg]; exact linkCurve_rate (bare w) a x K)
    _ (fun i => matterTerm_link_rate d w i a x K)
  simp only [map_neg] at h
  rw [← electricTest_pair, forceU_pair, h]
  exact congrArg (fun r : ℝ => r + d.weight *
    ∑ i, jrCurrent K.val d.c.r (linksAt d w i) (w.2.2 i) a x)
    (electric_bosonic_slope d.c (bare w) a x K)

/-- The same weight occurs in the Higgs force, now with the negative gradient sign. -/
theorem forceU_phi (d : Model ι) (w : Config n ι)
    (hV : DifferentiableAt ℝ (vEnergy d) w) (x : Sites n) (K : Color) :
    trPair ((forceU d w).2 x).val K.val = phiRHS d w x K := by
  have h := potential_slope d w hV (scalarTest x K) (scalarCurve_zero (bare w) x K)
    (scalarCurve_rate (bare w) x K) _ (fun i => matterTerm_scalar_rate d w i x K)
  rw [← scalarTest_pair, forceU_pair, h]
  refine (congrArg (fun r : ℝ => -(r + d.weight *
    ∑ i, sourceY d.mode (d.y i) (w.2.2 i x) K))
    (scalar_bosonic_slope d.c (bare w) x K)).trans ?_
  simp only [phiRHS, bare, neg_add, neg_neg, sub_eq_add_neg]

/-- Calibration is uniform in the finite family, the torus and the Yukawa mode. -/
theorem calibrated (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d)) :
    Calibrated d n :=
  ⟨fun w => forceU_colour d w (hV.differentiable one_ne_zero w),
   fun w => forceU_phi d w (hV.differentiable one_ne_zero w)⟩

/-- The seven local equations characterize the unified vector field. -/
theorem local_iff_motion (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d))
    (z : ℝ → World n ι) : LocalSystem d z ↔ Motion d z :=
  local_iff (calibrated d hV) z

end SeedCore.V5.LocalF
