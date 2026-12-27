import SeedCore.V5.Green.B8Bias
import SeedCore.V5.Green.B8CourantCriterion
import SeedCore.V5.Green.B8CourantRatio
import SeedCore.V5.Green.B8DeltaBias
import SeedCore.V5.Green.B8DeltaCenteredDistance
import SeedCore.V5.Green.B8DeltaDipoleCorrection
import SeedCore.V5.Green.B8DeltaElectricAtoms
import SeedCore.V5.Green.B8DeltaElectricBias
import SeedCore.V5.Green.B8DeltaElectricRate
import SeedCore.V5.Green.B8DeltaJointEstimate
import SeedCore.V5.Green.B8DeltaMomentSharp
import SeedCore.V5.Green.B8DeltaMomentWeight
import SeedCore.V5.Green.B8DeltaNormalizedOperator
import SeedCore.V5.Green.B8DeltaRate
import SeedCore.V5.Green.B8DeltaRenormalizedLimit
import SeedCore.V5.Green.B8DeltaSampling
import SeedCore.V5.Green.B8DeltaTorusComplex
import SeedCore.V5.Green.B8DeltaTwoCube
import SeedCore.V5.Green.B8GreenAlias
import SeedCore.V5.Green.B8GridTrace
import SeedCore.V5.Green.B8InversionCriterion
import SeedCore.V5.Green.B8Sharp
import SeedCore.V5.Green.B8Slow

/-!
# B8. Periodic inversion, free-space normalization and the joint limit

On the fixed torus the operator acts on the Fourier projection of the input.
For free space one must also let the physical period grow. The final section
concerns physical Strang steps at q = 0 and the band-limited readout in L².
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Filter MeasureTheory InnerProductSpace Laplacian
open scoped Topology Real

namespace SeedCore.V5.GreenAsymptoticsAndJointLimit

section Periodic
open B8Green B8Multiplier

/-- Both quadratures of one complex L² input use exactly the SEED Green solve.
The limit coefficient is strictly positive on the mean-zero subspace. -/
theorem periodic_inverse (u : KernelSpace) (hu : F u 0 = 0) (hn : u ≠ 0) :
    (∀ N z x, B8Multiplier.read N z (projected N u) x =
      spacing N ^ 2 * lapGreen (centre (B8Multiplier.read N z u)) x) ∧
    (∀ N, ‖projected N - continuum‖ ≤ nyquistConstant * spacing N ^ 2) ∧
    (∀ j, ‖projected (2*j+1) - continuum‖ = nyquistConstant * spacing (2*j+1)^2) ∧
    ∃ c : ℝ, 0 < c ∧ 1/36 * ‖u‖ ≤ c ∧ c ≤ 1/12 * ‖u‖ ∧
      Tendsto (fun N => ‖projected N u - continuum u‖ / spacing N ^ 2) atTop (𝓝 c) :=
  ⟨fun N z => projected_read N z u,norm_bound,norm_attained,exact_second_order u hu hn⟩
end Periodic

section Expanding
open B8PhysicalGreen

theorem fundamental_and_scaling {N : ℕ → ℕ} {h : ℕ → ℝ} (hp : ∀ᶠ j in atTop, 0 < h j) :
    (∀ f : X → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ x, (1/(4*π*‖x‖)) * (-Δ f x)) = f 0) ∧
    (Inverts N h ↔ Tendsto h atTop (𝓝[>] 0) ∧
      Tendsto (fun j => (((N j+1:ℕ):ℝ)*h j)) atTop atTop) := by
  refine ⟨fundamental_from_lattice,?_⟩
  rw [inversion_iff hp]
  exact ⟨fun H => ⟨H.mesh,H.sides⟩,fun H => ⟨H.1,H.2⟩⟩

theorem physical_width {N : ℕ → ℕ} {h : ℕ → ℝ} (H : Refinement N h) :
    Tendsto (fun j => (N j:ℝ) * h j) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  filter_upwards [H.sides.eventually (eventually_ge_atTop (R+1)),
    (H.mesh.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)] with j hj hh
  rw [Nat.cast_add,Nat.cast_one] at hj
  linarith

/-- Vertex samples and cell averages use different projections of the same
source. Both converge at every moving observation site, uniformly even
when it approaches an edge of the fundamental cube. -/
theorem source_equivalence {N : ℕ → ℕ} {h : ℕ → ℝ} (H : Refinement N h)
    {f : X → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i : B8Delta.Cube (N j),
      let z : B8Riemann.Site := fun a => ((i a).val:ℤ) - ↑(N j/2:ℕ)
      |B8Delta.meshNewton (N j) (h j) f i - solve (N j) (h j) f z| < ε := by
  have hL := physical_width H
  have he (x : X) : B8Delta.newton f x = potential coulomb f x := by
    rw [B8Delta.newton_eq,potential,← integral_sub_left_eq_self
      (fun y => coulomb y * f (x-y)) volume x]
    simp only [sub_sub_cancel,smul_eq_mul,coulomb,B8Delta.green,norm_sub_rev x]
  filter_upwards [B8Delta.meshNewton_global_uniform H.mesh hL hf hs (half_pos hε),
    whole_grid H hf hs (half_pos hε)] with j hj hu
  intro i z
  have hz : z ∈ B8Riemann.box (N j+1) := by
    intro a
    have hi := (i a).isLt
    have h₁ : 2*(z a).natAbs ≤ N j+1 := by
      change 2*(↑(i a).val - (↑(N j/2:ℕ):ℤ)).natAbs ≤ N j+1
      omega
    have h₂ := (Nat.cast_le (α := ℝ)).mpr h₁
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs] at h₂
    linarith
  have hpos : position (h j) z = B8Delta.grid (h j) i := by
    ext a
    change h j * ((↑(i a).val - (↑(N j/2:ℕ):ℤ):ℤ):ℝ) = _
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,B8Delta.grid_apply]
  have h₁ := hj i
  have h₂ := hu z hz
  rw [hpos] at h₂
  rw [he] at h₁
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith

theorem same_point_mass {N : ℕ → ℕ} {h : ℕ → ℝ} (H : Refinement N h)
    {f : X → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    Tendsto (fun j => B8Delta.gridPair (N j) (h j) f -
      ∫ x, cell (N j) (h j) x * diffOp (h j) f x) atTop (𝓝 0) := by
  have hL := physical_width H
  have he := (B8Delta.gridPair_coulomb_limit H.mesh hL hf hs).sub (weak_stencil H hf hs)
  simpa only [B8Delta.green,coulomb,sub_self] using he

end Expanding

section CoupledLimit
open B8Energy B8Energy.EdgeCFL B8Time
open SeedCore.L6_UnifiedGates

/-- With no prescribed ratio, the existence of a single strict Courant
margin is forced by convergence on the entire admissible class. The same
margin gives the quantitative order for smoother data, uniformly in time. -/
theorem joint_criterion {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ᶠ N in atTop, 0 < t N) (m r : ℝ) {T : ℝ} (hT : 0 < T) :
    Universal t m r T ↔ ∃ c : ℝ, 0 < c ∧ 3*c^2 < 1 ∧
      ∀ᶠ N in atTop, t N ≤ c * meshH N ∧
        ∀ w : Data3, ∀ hw : ThreeDerivatives w, RealData w → ∀ s : ℝ, |s| ≤ T →
          ∀ q : Channel, ‖viewed m r N w (t N) s q - solution hw.finite m s q‖ ≤
            interpolatedCost m r c T * (meshH N^2 + |r| * meshH N + t N^2) * norm3 w := by
  rw [sharp_CFL ht hp m r hT]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨i,hi⟩ := hc.exists
    refine ⟨c,hi.1,hi.2.1,?_⟩
    filter_upwards [hc,hp] with N hN hn
    exact ⟨(le_abs_self _).trans hN.2.2,fun _ hw hr _ hs q =>
      physical_time_order hw hr hN hn hs m r q⟩
  · rintro ⟨c,hc,hu,he⟩
    refine ⟨c,?_⟩
    filter_upwards [he,hp] with N hN hn
    exact ⟨hc,hu,(abs_of_pos hn).le.trans hN.1⟩

end CoupledLimit

end SeedCore.V5.GreenAsymptoticsAndJointLimit
