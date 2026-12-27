import SeedCore.V5.Green.B8DeltaErrorScale

/-!
The parity of the number of sites fixes the relative position of the
sample in each half-open unit cell. The centered unit lattice is used
for odd periods. The upper corner is used for even periods.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

def parityIndex (d : Fin 2) (n : ℕ) := 2 * n + d.val

def parityShift (d : Fin 2) : ℝ := ((d.val : ℝ) + 1) / 2

def paritySite (d : Fin 2) (x : R3) : Z3 := fun a ↦ ⌊x a + parityShift d⌋

def infiniteError (d : Fin 2) (x : R3) := infiniteGreen (paritySite d x) - green x

def unitError (d : Fin 2) (n : ℕ) :=
  kernelErrorField (width (parityIndex d n)) (parityIndex d n)

theorem parityIndex_tendsto (d : Fin 2) : Tendsto (parityIndex d) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by change n ≤ 2 * n + d.val; omega) tendsto_id

theorem periodMesh_width_one (k : ℕ) : periodMesh (width k) k = 1 :=
  div_self (width_pos k).ne'

theorem parity_periodOffset (d : Fin 2) (n : ℕ) (a : Fin 3) :
    periodOffset (parityIndex d n) 1 (width (parityIndex d n)) a = -parityShift d := by
  have he : parityIndex d n / 2 = n := by unfold parityIndex; omega
  change (↑(parityIndex d n / 2) : ℝ) * 1 - width (parityIndex d n) / 2 = _
  rw [he, width, parityIndex, parityShift]
  push_cast
  ring

theorem torusGridKernel_parity (d : Fin 2) (n : ℕ) (x : R3)
    (hx : ‖integerPoint (paritySite d x)‖ < width (parityIndex d n) / 2) :
    torusGridKernel (width (parityIndex d n)) (parityIndex d n) x =
      finiteKernel (parityIndex d n) (paritySite d x) := by
  have hi : x - periodOffset (parityIndex d n) 1 (width (parityIndex d n)) ∈
      cell 1 (integerNode (parityIndex d n) (paritySite d x)) := by
    refine mem_cell.mpr fun a ↦ ?_
    rw [grid_integerNode hx, PiLp.sub_apply, parity_periodOffset, sub_neg_eq_add, integerPoint_apply]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [torusGridKernel, periodField, periodMesh_width_one, cellField_eq one_pos _ hi,
    scaledGreen, div_one, finiteKernel]

theorem torusGridKernel_parity_tendsto (d : Fin 2) (x : R3) :
    Tendsto (fun n ↦ torusGridKernel (width (parityIndex d n)) (parityIndex d n) x)
      atTop (𝓝 (infiniteGreen (paritySite d x))) := by
  have ht := width_tendsto.comp (parityIndex_tendsto d)
  refine ((finiteKernel_tendsto (paritySite d x)).comp (parityIndex_tendsto d)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (2 * ‖integerPoint (paritySite d x)‖))]
    with n hn
  change _ < width (parityIndex d n) at hn
  exact (torusGridKernel_parity d n x (by linarith)).symm

theorem unitError_tendsto (d : Fin 2) {x : R3} (hx : x ≠ 0) :
    Tendsto (fun n ↦ unitError d n x) atTop (𝓝 (infiniteError d x)) :=
  (torusGridKernel_parity_tendsto d x).sub (torusGreen_expanding_limit
    (width_tendsto.comp (parityIndex_tendsto d)) tendsto_const_nhds hx)

theorem unitError_memLp (d : Fin 2) (n : ℕ) : MemLp (unitError d n) 2 volume :=
  kernelErrorField_memLp (width_pos _) _

theorem unitError_domination :
    ∃ B : ℝ, 0 < B ∧ ∀ d : Fin 2, ∀ n : ℕ, ∀ᵐ x ∂volume,
      ‖unitError d n x‖ ^ 2 ≤ B * meshWeight 1 x := by
  obtain ⟨B, hb, hB⟩ := torusGridKernel_squared_majorant
  refine ⟨B, hb, ?_⟩
  intro d n
  let k := parityIndex d n
  have hp := width_pos k
  filter_upwards [(ae_restrict_iff' (measurableSet_periodCell (width k))).mp
    (periodCell_ae_interior (width k)), volume.ae_ne (0 : R3)] with y hy hn
  by_cases he : y ∈ periodCell (width k)
  · have hu := hB _ hp k y (hy he) hn
    rw [periodMesh_width_one] at hu
    exact hu
  · change ‖kernelErrorField (width k) k y‖ ^ 2 ≤ _
    rw [kernelErrorField_outside hp k he, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hb.le (meshWeight_nonneg _ _)

end SeedCore.V5.B8Delta
