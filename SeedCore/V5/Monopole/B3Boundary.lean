import SeedCore.V5.Monopole.B3C1

/-!
Topology of exterior data, in the same regularity class used by SEED.
Two charged fields need only be deformed on *one* enclosing sphere each.
An arbitrary continuous perturbation in the closed ball is allowed in
the zero-persistence theorem.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Quantized

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped ContDiff
open B3Flux


open B3Continuous

structure Boundary (p : SpatialFields) (R : ℝ) : Prop where
  regular : Continuous p.higgs
  radius : 0 < R
  avoids : ∀ x : Space, ‖x‖ = R → p.higgs x ≠ 0

variable {p p' : SpatialFields} {R R' q q' : ℝ}

theorem Boundary.nonzero (b : Boundary p R) (y : B3Int.Sphere) :
    p.higgs (R • (y:Space)) ≠ 0 :=
  b.avoids _ (by rw [norm_smul,unit,mul_one,Real.norm_of_nonneg b.radius.le])

def Boundary.map (b : Boundary p R) : Maps := by
  let v := fun y : B3Int.Sphere => p.higgs (R • (y:Space))
  have hc : Continuous v := b.regular.comp
    (show Continuous (fun y : B3Int.Sphere => R • (y:Space)) by fun_prop)
  have hd : Continuous (fun y => B3Int.direction (v y)) :=
    (hc.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (b.nonzero y))).smul hc
  have hx (y : B3Int.Sphere) : B3Int.direction (v y) ∈ Metric.sphere (0:Space) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,B3Int.direction_unit (b.nonzero y)]
  exact ⟨fun y => ⟨B3Int.direction (v y),hx y⟩,hd.subtype_mk hx⟩

theorem Boundary.value (b : Boundary p R) (y : B3Int.Sphere) :
    (b.map y : Space) = unitHiggs p (R • (y:Space)) := rfl

theorem Boundary.integral (b : Boundary p R) (hp : ContDiff ℝ 1 p.higgs) :
    topDegree b.map = sphereDegree p R :=
  top_trace p hp b.radius.le b.avoids _ fun _ => rfl

theorem sector_boundary (hs : FluxSector q p) (hv : Vacuum p) (hR : 0 < R)
    (hu : ∀ x : Space, R ≤ ‖x‖ → p.higgs x ≠ 0) :
    ∃ b : Boundary p R, topDegree b.map = q := by
  let b : Boundary p R :=
    ⟨hs.regular.2.continuous,hR,fun x hx => hu x hx.ge⟩
  exact ⟨b,(b.integral hs.regular.2).trans (exterior hs hv hR.le hu).2.1⟩

theorem homotopy_C1 (b : Boundary p R) (b' : Boundary p' R')
    (hp : ContDiff ℝ 1 p.higgs) (hp' : ContDiff ℝ 1 p'.higgs)
    (h : ContinuousMap.Homotopy b.map b'.map) :
    kroneckerCharge (unitHiggs p) R = kroneckerCharge (unitHiggs p') R' := by
  rw [kronecker_eq_sphereDegree hp b.radius.le b.avoids,
    kronecker_eq_sphereDegree hp' b'.radius.le b'.avoids,← b.integral hp,← b'.integral hp']
  exact invariant h

theorem flux_homotopy (hs : FluxSector q p) (ht : FluxSector q' p')
    (hv : Vacuum p) (hv' : Vacuum p')
    (hu : ∀ x : Space, R ≤ ‖x‖ → p.higgs x ≠ 0)
    (hu' : ∀ x : Space, R' ≤ ‖x‖ → p'.higgs x ≠ 0)
    (b : Boundary p R) (b' : Boundary p' R') (h : ContinuousMap.Homotopy b.map b'.map) :
    q = q' :=
  (exterior hs hv b.radius.le hu).1.symm.trans
    ((homotopy_C1 b b' hs.regular.2 ht.regular.2 h).trans (exterior ht hv' b'.radius.le hu').1)

theorem one_ball (hs : FluxSector q p) (hq : q ≠ 0) (hv : Vacuum p) (hR : 0 < R)
    (hu : ∀ x : Space, R ≤ ‖x‖ → p.higgs x ≠ 0)
    (Φ : Space → Space) (hc : ContinuousOn Φ (Metric.closedBall 0 R))
    (hsmall : ∀ x : Space, ‖x‖ = R → ‖Φ x - p.higgs x‖ < ‖p.higgs x‖) :
    ∃ x : Space, ‖x‖ < R ∧ Φ x = 0 := by
  obtain ⟨b,hb⟩ := sector_boundary hs hv hR hu
  have hn (x : Space) (hx : ‖x‖ = R) : Φ x ≠ 0 := by
    intro he
    have hh := hsmall x hx
    rw [he,zero_sub,norm_neg] at hh
    exact (lt_irrefl _ hh)
  refine protects b.map (by rw [hb]; exact hq) Φ hR hc hn ?_
  intro y hy
  let x := R • (y:Space)
  have hx : ‖x‖ = R := by rw [norm_smul,unit,mul_one,Real.norm_of_nonneg hR.le]
  have hw : ‖Φ x‖ • B3Int.direction (Φ x) = Φ x :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr (hn x hx)) _
  have hw' : ‖p.higgs x‖ • (b.map y : Space) = p.higgs x :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr (hu x hx.ge)) _
  have he : Φ x - p.higgs x = -(‖Φ x‖ + ‖p.higgs x‖) • (b.map y : Space) := by
    have hh : B3Int.direction (Φ x) = -(b.map y : Space) := hy
    rw [hh,smul_neg] at hw
    rw [neg_smul,add_smul,hw',neg_add,hw,sub_eq_add_neg]
  have hh := hsmall x hx
  rw [he,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
  linarith [norm_nonneg (Φ x)]

theorem uncharged_of_small_energy (hs : FluxSector q p) (hv : Vacuum p)
    (he : spatialEnergy p < 1) : q = 0 := by
  obtain ⟨k,hk,_⟩ := sector_integer hs.regular hs.finite hv
  have hh := lt_of_le_of_lt (spatial_energy_lower hk) he
  have hz : |k| < 1 := by exact_mod_cast hh
  have hk0 : k = 0 := by have := abs_lt.mp hz; omega
  rw [hk0,Int.cast_zero] at hk
  exact tendsto_nhds_unique hs.flux hk.flux

end SeedCore.V5.B3Quantized
