import SeedCore.V5.Green.B8PhysicalPotential
import SeedCore.V5.Green.B8GreenKernel

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open B8Green (centre point point_mass lapGreen_centre_convolution kernel_real)

def position (h : ℝ) (z : Site) : X := WithLp.toLp 2 fun i => h * (z i : ℝ)

/-- Assign a source point to the lattice site at the upper end of its cell,
with periodic wrapping. The reflected choice matches the evaluation convention. -/
def bin (N : ℕ) (h : ℝ) (x : X) : Grid (N+1) :=
  -wrap (N+1) (siteAt h fun i => -(x i))

def part (N : ℕ) (h : ℝ) (z : Grid (N+1)) (f : X → ℝ) (x : X) :=
  if z = bin N h x then f x else 0

def density (N : ℕ) (h : ℝ) (f : X → ℝ) (z : Grid (N+1)) :=
  (∫ x, part N h z f x) / h^3

theorem level_measurable (N : ℕ) (h : ℝ) (z : Grid (N+1)) :
    MeasurableSet {x : X | z = bin N h x} := by
  let g : X → Site := fun x => siteAt h (fun i => -(x i))
  have hg : Measurable g := Measurable.of_eval fun i =>
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable.neg).div_const h).floor
  exact hg (Set.to_countable {y : Site | z = -(wrap (N+1) y)}).measurableSet

theorem part_integrable {f : X → ℝ} (hf : Integrable f) (N : ℕ) (h : ℝ) (z : Grid (N+1)) :
    Integrable (part N h z f) := by
  have he : part N h z f = Set.indicator {x : X | z = bin N h x} f := by
    funext x
    by_cases hz : z = bin N h x <;> simp [Set.indicator,part,hz]
  rw [he]
  exact hf.indicator (level_measurable N h z)

theorem mass {f : X → ℝ} (hf : Integrable f) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    h^3 * ∑ z, density N h f z = ∫ x, f x := by
  unfold density
  rw [← Finset.sum_div,mul_div_cancel₀ _ (pow_ne_zero 3 hh.ne'),
    ← integral_finsetSum _ (fun z _ => part_integrable hf _ _ z)]
  simp [part]

theorem same_charge (N : ℕ) [NeZero N] :
    charge N = centre (point (0 : Sites (cube N))) := by
  funext y
  have he : Fintype.card (Sites (cube N)) = N^3 := by simp [Sites,cube,Fintype.card_pi]
  rw [centre,point_mass,he,Nat.cast_pow]
  rfl

theorem translate (N : ℕ) {h : ℝ} (hh : 0 < h) (z : Site) (x : X) :
    cell N h (position h z - x) =
      lapGreen (n := cube (N+1)) (charge (N+1)) (wrap (N+1) z - bin N h x) / h := by
  have he : siteAt h (fun i => (position h z - x) i) = z + siteAt h (fun i => -(x i)) := by
    funext i
    change ⌊(h * (z i:ℝ) - x i) / h⌋ = z i + ⌊-x i / h⌋
    rw [show (h * (z i:ℝ) - x i) / h = (z i:ℝ) + -x i / h by field_simp; ring,
      Int.floor_intCast_add]
  rw [cell,he,wrap_add,bin,sub_neg_eq_add]

end SeedCore.V5.B8PhysicalGreen
