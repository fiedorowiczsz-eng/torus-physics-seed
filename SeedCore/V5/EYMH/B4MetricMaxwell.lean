import SeedCore.V5.EYMH.B4MetricCoordinates

/-!
The four-dimensional equations in the chart.  Signature (-,+,+,+);
the sourced convention is ∂ν(√(-g) F^μν) = √(-g) J^μ.  The homogeneous
equation is quantified over all ordered triples, including repeated indices.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

def raised (g F : Tensor) : Tensor := fun y => density (g y) (F y)
def sourceDensity (g : Tensor) (J : Current) (x : Point) (i : Ix) : ℝ :=
  volume (g x) * J x i

def exterior (F : Tensor) (x : Point) (i j k : Ix) : ℝ :=
  pd i (fun y => F y j k) x + pd j (fun y => F y k i) x + pd k (fun y => F y i j) x

def ClosedAt (F : Tensor) (x : Point) : Prop := ∀ i j k, exterior F x i j k = 0

def divFour (T : Tensor) (x : Point) (i : Ix) : ℝ :=
  ∑ j : Ix, pd j (fun y => T y i j) x

/-- All derivatives used in the classical system must exist. -/
def MaxwellAt (g F : Tensor) (J : Current) (x : Point) : Prop :=
  (∀ᶠ y in 𝓝 x, Skew (F y)) ∧ TensorDiff F x ∧ TensorDiff (raised g F) x ∧
  ClosedAt F x ∧ divFour (raised g F) x = sourceDensity g J x

theorem exterior_congr {F G : Tensor} {x : Point} (h : F =ᶠ[𝓝 x] G) (i j k : Ix) :
    exterior F x i j k = exterior G x i j k := by
  unfold exterior
  rw [pd_congr (component_congr h j k), pd_congr (component_congr h k i),
    pd_congr (component_congr h i j)]

theorem closed_congr {F G : Tensor} {x : Point} (h : F =ᶠ[𝓝 x] G) :
    ClosedAt F x ↔ ClosedAt G x := by
  unfold ClosedAt
  simp only [exterior_congr h]

theorem divFour_congr {F G : Tensor} {x : Point} (h : F =ᶠ[𝓝 x] G) :
    divFour F x = divFour G x := by
  funext i
  exact Finset.sum_congr rfl fun j _ => pd_congr (component_congr h i j) j

theorem raised_congr {g g' F F' : Tensor} {x : Point}
    (hg : g =ᶠ[𝓝 x] g') (hf : F =ᶠ[𝓝 x] F') :
    raised g F =ᶠ[𝓝 x] raised g' F' := by
  filter_upwards [hg, hf] with y hy hfy
  exact congrArg₂ density hy hfy

theorem maxwell_congr {g g' F F' : Tensor} {x : Point} (hg : g =ᶠ[𝓝 x] g')
    (hf : F =ᶠ[𝓝 x] F') (J : Current) :
    MaxwellAt g F J x ↔ MaxwellAt g' F' J x := by
  have hs : (∀ᶠ y in 𝓝 x, Skew (F y)) ↔ ∀ᶠ y in 𝓝 x, Skew (F' y) := by
    constructor
    · intro h
      filter_upwards [hf, h] with y he hy using he ▸ hy
    · intro h
      filter_upwards [hf, h] with y he hy using he.symm ▸ hy
  have hr := raised_congr hg hf
  have hj : sourceDensity g J x = sourceDensity g' J x := by
    funext i
    unfold sourceDensity
    rw [hg.eq_of_nhds]
  unfold MaxwellAt
  rw [hs, tensorDiff_congr hf, tensorDiff_congr hr, closed_congr hf, divFour_congr hr, hj]

theorem exterior_rotate (F : Tensor) (x : Point) (i j k : Ix) :
    exterior F x i j k = exterior F x j k i := by
  unfold exterior
  ring

theorem exterior_swap {F : Tensor} {x : Point} (h : ∀ᶠ y in 𝓝 x, Skew (F y))
    (i j k : Ix) : exterior F x i j k = -exterior F x i k j := by
  have hs (a b c : Ix) : pd a (fun y => F y b c) x = -pd a (fun y => F y c b) x := by
    rw [← pd_neg]
    apply pd_congr
    filter_upwards [h] with y hy using hy b c
  unfold exterior
  rw [hs i j k, hs j k i, hs k i j]
  ring

private theorem sorted_indices : ∀ i j k : Ix, i < j → j < k →
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
    (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by
  decide

/-- The four displayed equations exhaust the full exterior derivative. -/
theorem closed_iff_four {F : Tensor} {x : Point} (h : ∀ᶠ y in 𝓝 x, Skew (F y)) :
    ClosedAt F x ↔ exterior F x 1 2 3 = 0 ∧ exterior F x 0 2 3 = 0 ∧
      exterior F x 0 3 1 = 0 ∧ exterior F x 0 1 2 = 0 := by
  constructor
  · exact fun hz => ⟨hz 1 2 3, hz 0 2 3, hz 0 3 1, hz 0 1 2⟩
  rintro ⟨h123, h023, h031, h012⟩
  have hd (i j : Ix) : exterior F x i j j = 0 :=
    CharZero.eq_neg_self_iff.mp (exterior_swap h i j j)
  have sorted (i j k : Ix) (hij : i ≤ j) (hjk : j ≤ k) : exterior F x i j k = 0 := by
    rcases hij.eq_or_lt with he | hij
    · subst j
      rw [exterior_rotate, exterior_rotate F x i k i]
      exact hd k i
    rcases hjk.eq_or_lt with he | hjk
    · subst k
      exact hd i j
    rcases sorted_indices i j k hij hjk with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h012
    · rw [exterior_swap h, h031, neg_zero]
    · exact h023
    · exact h123
  have firstMin (i j k : Ix) (hij : i ≤ j) (hik : i ≤ k) : exterior F x i j k = 0 := by
    rcases le_total j k with hjk | hkj
    · exact sorted i j k hij hjk
    · rw [exterior_swap h, sorted i k j hik hkj, neg_zero]
  intro i j k
  rcases le_total i j with hij | hji
  · rcases le_total i k with hik | hki
    · exact firstMin i j k hij hik
    · rw [← exterior_rotate F x k i j]
      exact firstMin k i j hki (hki.trans hij)
  · rcases le_total j k with hjk | hkj
    · rw [exterior_rotate]
      exact firstMin j k i hjk hji
    · rw [← exterior_rotate F x k i j]
      exact firstMin k i j (hkj.trans hji) hkj

end SeedCore.V5.B4Metric
