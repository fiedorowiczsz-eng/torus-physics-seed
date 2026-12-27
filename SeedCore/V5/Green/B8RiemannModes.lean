import SeedCore.V5.Green.B8RiemannSymbol
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# From centered frequencies to the standard finite Fourier transform

The residues (Fin N)³ are used both as sites and as Fourier indices.
Integer displacements are reduced modulo N only after the choice of a
fixed infinite-lattice site.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real

variable {N : ℕ}

/-- The coordinate unit displacement in the integer lattice. -/
def axis (a : Fin 3) : Site := Pi.single a 1

/-- Frequency of an integer representative. -/
def frequency (N : ℕ) (p : Site) : Freq := fun i => (p i : ℝ) / N

/-- Unsigned representatives of the classes modulo N. -/
def indices (k : Grid N) : Site := fun i => ((k i).val : ℤ)

/-- Uncentered node, with all coordinates in [0,1). -/
def raw (k : Grid N) : Freq := frequency N (indices k)

/-- Symbol at the ordinary finite Fourier index. -/
def eigenvalue (k : Grid N) : ℝ := symbol (raw k)

theorem wave_axis (a : Fin 3) (ξ : Freq) :
    wave (axis a) ξ = Complex.exp (↑(2 * π * ξ a) * Complex.I) := by
  simp [wave, axis, Pi.single_apply]

theorem symbol_wave (ξ : Freq) :
    symbol ξ = ∑ i, (2 - 2 * (wave (axis i) ξ).re) := by
  simp only [wave_axis, Complex.exp_ofReal_mul_I_re, symbol_cos]

theorem raw_apply (k : Grid N) (i : Fin 3) : raw k i = ((k i).val : ℝ) / N := by
  simp [raw, frequency, indices]

theorem eigenvalue_eq (k : Grid N) :
    eigenvalue k = ∑ i, 4 * Real.sin (π * ((k i).val / (N : ℝ))) ^ 2 := by
  simp only [eigenvalue, symbol, raw_apply]

variable [NeZero N]

/-- Reduction of a fixed integer vector, including negative components. -/
def wrap (N : ℕ) [NeZero N] (x : Site) : Grid N :=
  fun i => (ZMod.finEquiv N).symm (x i : ZMod N)

/-- Cell containing the zero frequency. -/
def middle (N : ℕ) [NeZero N] : Grid N :=
  fun _ => ⟨N / 2, Nat.div_lt_self (NeZero.pos N) (by decide)⟩

/-- Characters on the finite cubic torus. -/
def character (k y : Grid N) : ℂ :=
  ∏ i, ZMod.stdAddChar (ZMod.finEquiv N (k i) * ZMod.finEquiv N (y i))

theorem wrap_apply (x : Site) (i : Fin 3) :
    ZMod.finEquiv N (wrap N x i) = (x i : ZMod N) :=
  (ZMod.finEquiv N).apply_symm_apply _

open scoped Fin.CommRing in
theorem wrap_indices (k : Grid N) : wrap N (indices k) = k := by
  funext i
  apply (ZMod.finEquiv N).injective
  rw [wrap_apply, indices, Int.cast_natCast, ← map_natCast (ZMod.finEquiv N), Fin.cast_val_eq_self]

theorem wrap_zero (N : ℕ) [NeZero N] : wrap N 0 = 0 := by
  funext i
  simp [wrap]

theorem wrap_add (x y : Site) : wrap N (x + y) = wrap N x + wrap N y := by
  funext i
  simp [wrap]

theorem wrap_sub (x y : Site) : wrap N (x - y) = wrap N x - wrap N y := by
  funext i
  simp [wrap]

theorem wrap_axis (a : Fin 3) : wrap N (axis a) = Pi.single a 1 := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [wrap, axis]
  · simp [wrap, axis, hi]

theorem wave_frequency (p x : Site) :
    wave x (frequency N p) = character (wrap N p) (wrap N x) := by
  unfold character wave frequency
  simp only [wrap_apply, ← Int.cast_mul, ZMod.stdAddChar_coe, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem wave_raw (k : Grid N) (x : Site) : wave x (raw k) = character k (wrap N x) := by
  rw [raw, wave_frequency, wrap_indices]

theorem node_frequency (k : Grid N) :
    node k = frequency N (indices k - indices (middle N)) := by
  funext i
  change ((k i).val - (↑(N / 2) : ℝ)) / N =
    (↑(((k i).val : ℤ) - ↑(N / 2)) : ℝ) / N
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem wave_node (k : Grid N) (x : Site) :
    wave x (node k) = character (k - middle N) (wrap N x) := by
  rw [node_frequency, wave_frequency, wrap_sub, wrap_indices, wrap_indices]

theorem wave_node_raw (k : Grid N) (x : Site) :
    wave x (node k) = wave x (raw (k - middle N)) := by
  rw [wave_node, wave_raw]

theorem symbol_node_raw (k : Grid N) : symbol (node k) = eigenvalue (k - middle N) := by
  simp only [eigenvalue, symbol_wave, wave_node_raw]

theorem mode_node_raw (k : Grid N) (x : Site) :
    mode x (node k) = mode x (raw (k - middle N)) := by
  rw [mode, wave_node_raw, symbol_node_raw]
  rfl

theorem node_middle (N : ℕ) [NeZero N] : node (middle N) = 0 := by
  funext i
  simp [node, middle]

theorem node_eq_zero_iff (k : Grid N) : node k = 0 ↔ k = middle N := by
  constructor
  · intro hk
    have hc := node_mem_cell k
    rw [hk] at hc
    exact cell_unique hc (by simpa only [node_middle] using node_mem_cell (middle N))
  · rintro rfl
    exact node_middle N

theorem eigenvalue_zero (N : ℕ) [NeZero N] : eigenvalue (0 : Grid N) = 0 := by
  simpa only [sub_self, node_middle, symbol_zero] using (symbol_node_raw (middle N)).symm

theorem eigenvalue_pos {k : Grid N} (hk : k ≠ 0) : 0 < eigenvalue k := by
  have hn : node (k + middle N) ≠ 0 := by
    rw [Ne, node_eq_zero_iff, add_eq_right]
    exact hk
  have hs := symbol_pos (node_mem_zone _) hn
  rwa [symbol_node_raw, add_sub_cancel_right] at hs

theorem eigenvalue_char (k : Grid N) :
    eigenvalue k = ∑ i, (2 - 2 * (character k (wrap N (axis i))).re) := by
  simp only [eigenvalue, symbol_wave, wave_raw]

end SeedCore.V5.B8Riemann

end
