import SeedCore.V5.EYMH.B4MetricFlow

/-!
The Euclidean divergence and curl in physical spherical components.  The
radial coordinate is q, the polar angle θ, and sine x = sin θ.  Spatial
derivatives act on the metric factors of the flat chart as well as the fields.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

/-- Divergence as net flux per Euclidean coordinate volume. -/
def flatDiv (V : Field) (x : Point) : ℝ :=
  fluxDiv (fluxField V) x / (x 1 ^ 2 * sine x)

/-- Curl as oriented circulation per Euclidean face area. -/
def flatCurl (V : Field) (x : Point) : Vec :=
  let c := loopCurl (lineField V) x
  ⟨c.r / (x 1 ^ 2 * sine x), c.th / (x 1 * sine x), c.ph / x 1⟩

def PhysicalAt (κ : ℝ) (U V : Field) (S : Ix → ℝ) (x : Point) : Prop :=
  flatDiv U x = S 0 ∧
  κ * pd 0 (fun y => (U y).r) x + (flatCurl V x).r = S 1 ∧
  κ * pd 0 (fun y => (U y).th) x + (flatCurl V x).th = S 2 ∧
  κ * pd 0 (fun y => (U y).ph) x + (flatCurl V x).ph = S 3

/-- div B = 0, ∂ₜB + curl E = 0, div D = ρ, curl H - ∂ₜD = j. -/
def FlatAt (E M D H : Field) (S : Ix → ℝ) (x : Point) : Prop :=
  (VecDiff E x ∧ VecDiff M x) ∧ (VecDiff D x ∧ VecDiff H x) ∧
  PhysicalAt 1 M E 0 x ∧ PhysicalAt (-1) D H S x

/-- Convert the four current densities to charge and physical current components. -/
def undensify (x : Point) (S : Ix → ℝ) : Ix → ℝ :=
  ![S 0 / (x 1 ^ 2 * sine x), S 1 / (x 1 ^ 2 * sine x),
    S 2 / (x 1 * sine x), S 3 / x 1]

@[simp] theorem undensify_zero (x : Point) : undensify x 0 = 0 := by
  rw [four_eq_iff]
  simp [undensify]

theorem dt_flux (V : Field) (x : Point) :
    pd 0 (fun y => (fluxField V y).r) x =
      x 1 ^ 2 * sine x * pd 0 (fun y => (V y).r) x ∧
    pd 0 (fun y => (fluxField V y).th) x =
      x 1 * sine x * pd 0 (fun y => (V y).th) x ∧
    pd 0 (fun y => (fluxField V y).ph) x =
      x 1 * pd 0 (fun y => (V y).ph) x := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [pd, trace_fn, fluxField, flux, sine,
    Function.update_of_ne (by decide : (1 : Ix) ≠ 0),
    Function.update_of_ne (by decide : (2 : Ix) ≠ 0), deriv_const_mul_field]

private theorem scale_balance {w : ℝ} (hw : 0 < w) (κ v c s : ℝ) :
    κ * (w * v) + c = s ↔ κ * v + c / w = s / w := by
  rw [eq_div_iff hw.ne', add_mul, div_mul_cancel₀ _ hw.ne']
  ring_nf

theorem balance_iff_physical {x : Point} (hx : Polar x) (κ : ℝ) (U V : Field) (S : Ix → ℝ) :
    BalanceAt κ (fluxField U) (lineField V) S x ↔ PhysicalAt κ U V (undensify x S) x := by
  obtain ⟨hr, ht, hp⟩ := dt_flux U x
  have hw := mul_pos (pow_pos hx.1 2) hx.2
  unfold BalanceAt
  rw [hr, ht, hp]
  exact and_congr (div_left_inj₀ hw.ne').symm
    (and_congr (scale_balance hw _ _ _ _)
      (and_congr (scale_balance (mul_pos hx.1 hx.2) _ _ _ _) (scale_balance hx.1 _ _ _ _)))

theorem homogeneous_iff {x : Point} (hx : Polar x) (E M : Field) :
    ClosedAt (fieldTensor E M) x ↔ PhysicalAt 1 M E 0 x := by
  have h := (closed_faraday (lineField E) (fluxField M) x).trans
    (balance_iff_physical hx 1 M E 0)
  rw [undensify_zero] at h
  exact h

theorem sourced_iff {x : Point} (hx : Polar x) (D H : Field) (S : Ix → ℝ) :
    divFour (dualTensor D H) x = S ↔ PhysicalAt (-1) D H (undensify x S) x :=
  (div_excitation (fluxField D) (lineField H) S x).trans (balance_iff_physical hx (-1) D H S)

/-- The density only has to agree on a neighborhood.  Both differentiability
and the actual sourced PDE pass through this equality. -/
theorem flat_of_local_density {g : Tensor} {x : Point} (hx : Polar x)
    {E M D H : Field} (he : raised g (fieldTensor E M) =ᶠ[𝓝 x] dualTensor D H)
    (J : Current) :
    MaxwellAt g (fieldTensor E M) J x ↔
      FlatAt E M D H (undensify x (sourceDensity g J x)) x := by
  have hsk : ∀ᶠ y in 𝓝 x, Skew (fieldTensor E M y) :=
    Eventually.of_forall fun _ => faraday_skew _ _
  unfold MaxwellAt FlatAt
  rw [and_iff_right hsk, tensor_diff_iff hx, tensorDiff_congr he, dual_diff_iff hx,
    homogeneous_iff hx, divFour_congr he, sourced_iff hx]

end SeedCore.V5.B4Metric
