import SeedCore.V5.Unification.UniData
import SeedCore.V5.Unification.UniLocal
import SeedCore.V5.Unification.WardUSpin
import SeedCore.V5.Unification.WardUContinuity
import SeedCore.V5.Unification.WardUBoson

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.WardU

/-!
Gauss propagation is proved from the local equations. We first recover the
time derivative of each colour momentum from its scalar tests. Incoming
transport and the Higgs bracket then differentiate in the ambient matrix
space. No identification of the local right hand sides with forceU is used.
-/

/-- In finite dimension all the fixed colour tests suffice to recover a
single velocity. Linearity in K of the supplied rates follows by uniqueness. -/
theorem lift_rate (p : ℝ → Color) (t : ℝ) (r : Color → ℝ)
    (h : ∀ K : Color, HasDerivAt (fun s => trPair (p s).val K.val) (r K) t) :
    ∃ v : Color, HasDerivAt p v t ∧ ∀ K : Color, trPair v.val K.val = r K := by
  let e := (Module.finBasis ℝ Color).equivFun.toContinuousLinearEquiv
  let v := fun i => deriv (fun s => e (p s) i) t
  have he : HasDerivAt (fun s => e (p s)) v t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    let f : Color →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    let K := colorDual.symm f
    have hk (A : Color) : trPair A.val K.val = e A i := by
      rw [trPair_comm, ← colorDual_apply]
      change colorDual (colorDual.symm f) A = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hi := h K
    simp only [hk] at hi
    exact hi.differentiableAt.hasDerivAt
  have hp := e.symm.hasFDerivAt.comp_hasDerivAt t he
  change HasDerivAt (fun s => e.symm (e (p s))) (e.symm v) t at hp
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hp
  exact ⟨_, hp, fun K => (trPair_deriv_iff.mp hp K).unique (h K)⟩

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem flux_mem (w : Config n ι) (p : Mom n) (hu : ∀ a y, IsUnitaryMat (w.1.1 a y))
    (x : Sites n) : SeedCore.V5.B1YM.flux (bare w) p x ∈ colorSpace := by
  change covDivE w.1.1 p.1 x - (bracket (w.1.2 x) (p.2 x)).val ∈ colorSpace
  refine colorSpace.sub_mem ?_ (bracket _ _).property
  refine colorSpace.sum_mem fun a _ => colorSpace.sub_mem (p.1 a x).property ?_
  have h := (adj (isUnitaryMat_conjTranspose (hu a (before a x)))
    (p.1 a (before a x))).property
  simpa only [adj, conjTranspose_conjTranspose] using h

variable [Fintype ι] {d : Model ι} {z : ℝ → World n ι}

/-- Vanishing of the full matrix derivative at any time with unitary links.
Terms arising from changing the transporting link cancel by incoming_rate.
Those from the velocity of the Higgs cancel by bracket_rate. -/
theorem gaussSU_rate (h : LocalSystem d z) (t : ℝ)
    (hu : ∀ a y, IsUnitaryMat ((z t).1.1.1 a y)) (x : Sites n) :
    HasDerivAt (fun s => gaussSU d (z s) x) 0 t := by
  obtain ⟨hU, hΦ, _, _, hE, hP, _⟩ := h t
  choose v hv ev using fun a y =>
    lift_rate (fun s => (z s).2.1.1 a y) t (colourRHS d (z t).1 a y) (hE a y)
  choose q hq eq using fun y =>
    lift_rate (fun s => (z s).2.1.2 y) t (phiRHS d (z t).1 y) (hP y)
  let p : Mom n := (v, q)
  let V : Color := ⟨SeedCore.V5.B1YM.flux (bare (z t).1) p x, flux_mem (z t).1 p hu x⟩
  have hf : HasDerivAt (fun s => SeedCore.V5.B1YM.flux (bare (z s).1) (z s).2.1 x)
      V.val t := by
    refine HasDerivAt.sub ?_ (bracket_rate (hΦ x) (hq x))
    exact HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      (color_deriv_iff.mp (hv a x)).sub
        (incoming_rate (hU a (before a x)) (hv a (before a x)))
  let ρ : ℝ → Color := fun s => ⟨d.weight • ∑ i, (charge ((z s).1.2.2 i x)).val,
    colorSpace.smul_mem d.weight (colorSpace.sum_mem fun i _ =>
      (charge ((z s).1.2.2 i x)).property)⟩
  have hm : HasDerivAt ρ V t := by
    refine trPair_deriv_iff.mpr fun K => (colour_continuity h t hu x K).congr_deriv ?_
    change _ = trPair (SeedCore.V5.B1YM.flux (bare (z t).1) p x) K.val
    rw [flux_test (z t).1 p hu]
    simp only [p, ev, eq]
    exact (local_force_balance d (z t).1 hu x K).symm
  exact (hf.sub (color_deriv_iff.mp hm)).congr_deriv (sub_self _)

/-- The real component needs no link validity. It uses only matter
continuity, the electric equation and div(magnetic A) = 0. -/
theorem gaussR_rate (h : LocalSystem d z) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => gaussR d (z s) x) 0 t := by
  have he := (h t).2.2.2.2.2.2
  let A := (z t).1.2.1
  let J := currentR d (z t).1
  have hd : HasDerivAt (fun s => divergence (z s).2.2 x)
      (divergence (magnetic A - J) x) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      (he a x).sub (he a (before a x))
  have hs : divergence (magnetic A - J) x = divergence (magnetic A) x - divergence J x := by
    unfold divergence diff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [hs, divergence_magnetic, zero_sub] at hd
  exact (hd.sub (real_continuity h t x)).congr_deriv (sub_self _)

/-- Pointwise conservation of the entire colour constraint, even off its
zero level. No relation between the two times is needed. -/
theorem gaussSU_conserved (h : LocalSystem d z) (hv : ∀ t, valid (z t))
    (t u : ℝ) (x : Sites n) : gaussSU d (z t) x = gaussSU d (z u) x :=
  fixed_on_line (f := fun s => gaussSU d (z s) x)
    (fun s => gaussSU_rate h s (fun a y => adjoint_unitary (hv s a y)) x) t u

theorem gaussR_conserved (h : LocalSystem d z)
    (t u : ℝ) (x : Sites n) : gaussR d (z t) x = gaussR d (z u) x :=
  fixed_on_line (f := fun s => gaussR d (z s) x) (fun s => gaussR_rate h s x) t u

/-- Both Gauss constraints propagate together, in either time direction. -/
theorem law_iff (h : LocalSystem d z) (hv : ∀ t, valid (z t)) (t u : ℝ) :
    Law d (z t) ↔ Law d (z u) := by
  simp only [Law, gaussSU_conserved h hv t u, gaussR_conserved h t u]

theorem law_of_initial (h : LocalSystem d z) (hv : ∀ t, valid (z t))
    (h₀ : Law d (z 0)) (t : ℝ) : Law d (z t) :=
  (law_iff h hv t 0).mpr h₀

end SeedCore.V5.WardU
