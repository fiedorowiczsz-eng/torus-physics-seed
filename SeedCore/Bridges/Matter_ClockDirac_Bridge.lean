import SeedCore.Bridges.Matter_ClockInertia_Bridge
import SeedCore.Bridges.Matter_ThreeAxisBand_Bridge
import SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge

/-!
Contrasting the separable and Clifford walks. First, a sum of independent
one-axis eigenphases cannot give even one nontrivial two-axis rectangle of a
relativistic dispersion, including after pointwise limits with a fixed branch.
Second, in the chosen Clifford extension there is a concrete implementation
of chirality coupling by two opposite Q readouts. It uses no input mass.
The axis coins, their common speed scale and the readout rule are assumptions.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace SeedCore.Bridges.Matter_ClockDirac_Bridge

open SeedCore L0_Seed L2_Memory240
open SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge
open SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
open SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge
open SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge
open SeedCore.Bridges.Matter_GeometricGap_Bridge SeedCore.Bridges.Matter_ClockInertia_Bridge
open Filter Topology

/-- If the rectangle is additive both before and after squaring, one
of its edges has zero change in squared energy. No sign convention is needed. -/
theorem incompatible_rectangle {u x y z : ℝ} (h : z+u = x+y)
    (hx : u^2 < x^2) (hy : u^2 < y^2) : z^2 + u^2 ≠ x^2 + y^2 := by
  intro e
  have hp : (x-u)*(y-u) = 0 := by
    rw [show z = x+y-u by linarith] at e
    linear_combination e / 2
  rcases mul_eq_zero.mp hp with r|r
  · rw [sub_eq_zero.mp r] at hx
    exact (lt_irrefl _ hx)
  · rw [sub_eq_zero.mp r] at hy
    exact (lt_irrefl _ hy)

theorem rectangle_limit {E : ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ → ℝ}
    (additive : ∀ h x y, D h x y + D h 0 0 = D h x 0 + D h 0 y)
    (limit : ∀ x y, Tendsto (fun h => D h x y) (𝓝[>] (0:ℝ)) (𝓝 (E x y))) (x y : ℝ) :
    E x y + E 0 0 = E x 0 + E 0 y := by
  have r := (limit x y).add (limit 0 0)
  have s := (limit x 0).add (limit 0 y)
  exact tendsto_nhds_unique (r.congr (fun h => additive h x y)) s

theorem no_separable_relativistic_limit {E : ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ → ℝ}
    (additive : ∀ h x y, D h x y + D h 0 0 = D h x 0 + D h 0 y)
    (limit : ∀ x y, Tendsto (fun h => D h x y) (𝓝[>] (0:ℝ)) (𝓝 (E x y)))
    {c : ℝ} (hc : 0 < c) (gap : ℝ) :
    ¬ ∀ x y, E x y ^ 2 = gap^2 + c^2*(x^2+y^2) := by
  intro law
  have hx : E 0 0 ^ 2 < E 1 0 ^ 2 := by rw [law,law]; nlinarith
  have hy : E 0 0 ^ 2 < E 0 1 ^ 2 := by rw [law,law]; nlinarith
  apply incompatible_rectangle (rectangle_limit additive limit 1 1) hx hy
  rw [law,law,law,law]
  ring

/-- Use Q on the left and right amplitudes of each spin component separately. -/
def readout (s : ℝ) (f : SpinField) (x : Box240) : SeedBispinor :=
  let p := Q s ((f x).1.1,(f x).2.1)
  let q := Q s ((f x).1.2,(f x).2.2)
  ((p.1,q.1),(p.2,q.2))

theorem combine (s t : ℝ) (f : SpinField) : readout s (readout t f) = readout (s+t) f := by
  funext x
  simp only [readout,Prod.mk.eta,Q_add]

theorem readout_layer (s : ℝ) (f : SpinField) :
    readout s f = spinLayer betaM id (fun _ => 0) s f := by
  funext x
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [readout,Q,spinLayer,mix4,gaugePairMix,betaM,diracMap,seedWeylDiracOp,rot] <;> ring

/-- The order and Clifford axes are those of P3. At the end we use
the actual two clocks with opposite signs in the same internal plane. -/
def cycle (d px py pz α κ : ℝ) (u : SeedPair) (t : ℝ) (f : SpinField) : SpinField :=
  let X := axisPair alphaX partnerX partnerOddX oddX d px t f
  let Y := axisPair alphaY partnerY partnerOddY oddY d py t X
  let Z := axisPair alphaZ partnerZ partnerOddZ oddZ d pz t Y
  readout (-tick α (portA κ u) t) (readout (tick α (portB κ u) t) Z)

theorem clock_generates_coupling (d px py pz α κ : ℝ) (u : SeedPair) (t : ℝ) (f : SpinField) :
    cycle d px py pz α κ u t f = diracWalk d px py pz (contrast κ u) t f := by
  have e : -tick α (portA κ u) t + tick α (portB κ u) t = t * (-contrast κ u) := by
    linarith [tick_difference κ α t u]
  unfold cycle
  rw [combine,e,readout_layer]
  rfl

theorem clocked_walk_unitary (d px py pz α κ : ℝ) (u : SeedPair) (t : ℝ) (f : SpinField) :
    (∑ x, bispinorNormSq (cycle d px py pz α κ u t f x)) = ∑ x, bispinorNormSq (f x) := by
  rw [clock_generates_coupling,diracWalk_unitary]

theorem clocked_walk_limit (px py pz α κ : ℝ) (u : SeedPair) (w : SeedBispinor) (x : Box240) :
    Tendsto (fun d => deriv (fun t => cycle d px py pz α κ u t (fun _ => w) x) 0)
      (𝓝[≠] (0:ℝ)) (𝓝 ((-Complex.I) • seedWeylDiracOp px py pz (contrast κ u) w)) := by
  simp only [clock_generates_coupling]
  exact walk_generator_limit px py pz _ w x

def energy (A c κ : ℝ) (u : SeedPair) (x y z : ℝ) :=
  Real.sqrt ((A*contrast κ u)^2 + c^2*(x^2+y^2+z^2))

/-- Momentum is calibrated by px = c*x/A in the first axis, and likewise
in the other two. The square of the *derived* generator fixes the energy. -/
theorem energy_square {A : ℝ} (hA : 0 < A) (c κ : ℝ) (u : SeedPair) (x y z : ℝ) :
    (energy A c κ u x y z / A)^2 = (c*x/A)^2 + (c*y/A)^2 + (c*z/A)^2 + contrast κ u^2 := by
  rw [energy,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem isotropic_square {A : ℝ} (hA : 0 < A) (c κ : ℝ) (u : SeedPair)
    (x y z : ℝ) (w : SeedBispinor) :
    let G := diracMap (c*x/A) (c*y/A) (c*z/A) (contrast κ u)
    G (G w) = (((energy A c κ u x y z/A)^2 : ℝ) : ℂ) • w := by
  dsimp only
  rw [square_map,energy_square hA]

theorem on_unit_ray (A v α κ : ℝ) (u : SeedPair) {x y z : ℝ}
    (h : x^2+y^2+z^2=1) :
    (fun p => energy A (v*Real.sin α) κ u (p*x) (p*y) (p*z)) =
      bandEnergy A v α (contrast κ u) := by
  funext p
  have hr : (p*x)^2+(p*y)^2+(p*z)^2=p^2 := by linear_combination p^2 * h
  rw [energy,hr,bandEnergy]

theorem isotropic_inertia {A v α κ : ℝ} {u : SeedPair}
    (hA : 0 < A) (hv : 0 < v) (hs : 0 < Real.sin α) (hc : contrast κ u ≠ 0)
    {x y z : ℝ} (h : x^2+y^2+z^2=1) :
    (deriv (deriv (fun p => energy A (v*Real.sin α) κ u (p*x) (p*y) (p*z))) 0)⁻¹ =
    clockMass A v α κ u := by
  rw [on_unit_ray A v α κ u h]
  exact inverse_curvature hA hv hs hc


/-- Both nonzero signs are attained. Squaring alone would not ensure this. -/
theorem signed_mode (p q r m t : ℝ) (ht : t^2 = p^2+q^2+r^2+m^2) (hn : t ≠ 0) :
    ∃ w : SeedBispinor, w ≠ 0 ∧ diracMap p q r m w = (t:ℂ) • w := by
  let G := diracMap p q r m
  have eigen (w : SeedBispinor) :
      G (G w + (t:ℂ) • w) = (t:ℂ) • (G w + (t:ℂ) • w) := by
    rw [map_add,map_smul,smul_add,smul_smul,add_comm]
    unfold G
    rw [square_map,← ht,Complex.ofReal_pow,sq]
  by_contra h
  have null (w : SeedBispinor) : G w + (t:ℂ) • w = 0 := by
    by_contra hv
    exact h ⟨_,hv,eigen w⟩
  have hl := congrArg (fun w : SeedBispinor => w.1.1) (null ((1,0),(0,0)))
  have hr := congrArg (fun w : SeedBispinor => w.1.2) (null ((0,1),(0,0)))
  simp [G,diracMap,seedWeylDiracOp] at hl hr
  apply hn
  apply Complex.ofReal_eq_zero.mp
  linear_combination hl / 2 + hr / 2

theorem clocked_eigenvalue {A : ℝ} (hA : 0 < A) (c κ : ℝ) (u : SeedPair)
    (x y z σ : ℝ) (sign : σ^2=1) (hc : contrast κ u ≠ 0) :
    ∃ w : SeedBispinor, w ≠ 0 ∧
      diracMap (c*x/A) (c*y/A) (c*z/A) (contrast κ u) w =
      ((σ * (energy A c κ u x y z / A):ℝ):ℂ) • w := by
  apply signed_mode
  · rw [mul_pow,sign,one_mul,energy_square hA]
  · have hs : σ ≠ 0 := by intro h; rw [h] at sign; norm_num at sign
    unfold energy
    positivity

/-- Apply the obstruction to every unwrapped rescaling of this P6 branch
with independent X,Y twists at a fixed (possibly mesh-dependent) Z twist. -/
theorem obstructs_scalar_band {E : ℝ → ℝ → ℝ} (a b k z : ℝ → ℝ)
    (X Y : ℝ → ℝ → ℝ)
    (limit : ∀ x y, Tendsto (fun h => k h * Matter_ThreeAxisBand_Bridge.branch
      (a h) (b h) (X h x) (Y h y) (z h)) (𝓝[>] (0:ℝ)) (𝓝 (E x y)))
    {c : ℝ} (hc : 0 < c) (gap : ℝ) :
    ¬ ∀ x y, E x y ^ 2 = gap^2 + c^2*(x^2+y^2) := by
  apply no_separable_relativistic_limit _ limit hc gap
  intro h x y
  unfold Matter_ThreeAxisBand_Bridge.branch
  ring

end SeedCore.Bridges.Matter_ClockDirac_Bridge
