import SeedCore.V5.Sector.SpinUAligned
import SeedCore.V5.YangMills.B1RestrictSources

/-!
# Neutralne dane bez tła o niezerowym poprzecznym źródle Yukawy

Jeden i ten sam stan służy do obliczeń z macierzą chiralną i skalarną.
Fazy dobrano tak, by rzeczywista i urojona część interferencji były niezerowe.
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
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

open SeedCore.V5.B1Restrict (transverse transverse_alg transverse_axis)

def transverseC : Color := ⟨transverse, transverse_alg⟩

theorem transverse_orthogonal : trPair Z transverseC.val = 0 := by
  rw [trPair_comm]
  exact transverse_axis

theorem Along.no_transverse {A : Color} (h : Along A) : trPair A.val transverseC.val = 0 := by
  obtain ⟨r,rfl⟩ := h
  rw [Submodule.coe_smul, trPair_smul_left]
  exact mul_eq_zero_of_right _ transverse_orthogonal

/-- W obu smakach |L|² = |R|² = 2 oraz ⟨L,R⟩ = 1+i jako iloczyn
dwuskładnikowych spinorów Weyla. Czteroskładnikowe spinory Diraca są
ortogonalne, bo nośniki w składnikach chiralnych są rozłączne. -/
def pair (i : Fin 2) : IsoSpinor :=
  if i = 0 then ![((1,1),0), (0,(1 + Complex.I,0))]
  else ![((1,-1),0), (0,(0,-(1 + Complex.I)))]

theorem pair_split (i : Fin 2) : Split (pair i) := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem pair_density (i : Fin 2) : jrDensity (pair i) = 4 := by
  apply Complex.ofReal_injective
  rw [← jrInner_self]
  fin_cases i <;> norm_num [pair, jrInner, Fin.sum_univ_two, diracInner, pairInner,
    Complex.star_def] <;> linear_combination -Complex.I_sq

theorem pair_charge (i : Fin 2) : charge (pair i) = 0 := by
  have h : coord (charge (pair i)) = 0 := by
    change trPair (charge (pair i)).val (fromSeed pole).val = 0
    rw [charge_pair]
    change -(jrInner (pair i) (isoActSpinor Z (pair i))).re = 0
    rw [Z_matrix]
    fin_cases i <;> norm_num [pair, jrInner, Fin.sum_univ_two, diracInner, pairInner,
      actSpinor_apply, diag₂, Complex.mul_re, Complex.mul_im]
  rw [(pair_split i).charge_along.reconstruct, h, zero_smul]

theorem pair_source (i : Fin 2) (b : Mode) (y : ℝ) :
    sourceY b y (pair i) transverseC = y * 2 := by
  unfold sourceY
  congr 1
  cases b <;> fin_cases i <;> norm_num [pair, jrInner, Fin.sum_univ_two, diracInner, pairInner,
    actSpinor_apply, transverseC, transverse, massOp, onSpin, axial, betaSpin,
    Complex.mul_re, Complex.mul_im]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Obsadzona tylko warstwa x₀ = 0. -/
def layer (i : Fin 2) : DoubletField n := fun x => if x 0 = 0 then pair i else 0

theorem layer_origin (i : Fin 2) : layer i (0 : Sites n) = pair i := by simp [layer]

theorem layer_nonzero (i : Fin 2) : layer (n := n) i ≠ 0 := by
  intro h
  have he := pair_density i
  rw [← layer_origin (n := n), h] at he
  norm_num [jrDensity, diracDensity, normSq] at he

theorem layer_split (i : Fin 2) (x : Sites n) : Split (layer i x) := by
  unfold layer
  split
  · exact pair_split i
  · exact ⟨rfl,rfl⟩

theorem layer_charge (i : Fin 2) (x : Sites n) : charge (layer i x) = 0 := by
  unfold layer
  split
  · exact pair_charge i
  · apply color_ext
    intro K
    rw [charge_pair]
    simp [jrInner, diracInner, pairInner, trPair]

theorem layer_density (i : Fin 2) (x : Sites n) :
    jrDensity (layer i x) = if x 0 = 0 then 4 else 0 := by
  by_cases h : x 0 = 0
  · simp [layer, h, pair_density]
  · simp [layer, h, jrDensity, diracDensity, normSq]

def witness (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (K : Color) : World n (Fin 2) :=
  (((fun _ _ => 1, fun _ => K), 0, layer), (0,0), 0)

theorem witness_valid (K : Color) : valid (witness n K) := by
  intro a x
  change IsSU2Mat (1 : Mat2)
  simp [IsSU2Mat]

theorem witness_law (c : Couplings) (b : Mode) (q : ℝ) (K : Color) :
    Law (duo c b q) (witness n K) := by
  constructor
  · intro x
    simp [gaussSU, witness, layer_charge, covDivE, bracket]
  · intro x
    simp [gaussR, witness, layer_density, duo, pol, Fin.sum_univ_two, divergence, diff]

theorem witness_sector : Sector (witness n (fromSeed pole)) := by
  refine ⟨?_,?_,?_,?_,layer_split⟩
  · intro a x
    exact (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  · intro a x
    exact ⟨0, (zero_smul _ _).symm⟩
  · intro x
    exact ⟨1, (one_smul _ _).symm⟩
  · intro x
    exact ⟨0, (zero_smul _ _).symm⟩

theorem witness_fixed : sigma (witness n (fromSeed pole)) = witness n (fromSeed pole) :=
  (fixed_iff _).mpr witness_sector

theorem witness_nontrivial (K : Color) (i : Fin 2) :
    (witness n K).1.2.2 i ≠ 0 ∧ jrDensity ((witness n K).1.2.2 i 0) = 4 :=
  ⟨layer_nonzero i, (congrArg jrDensity (layer_origin (n := n) i)).trans (pair_density i)⟩

end SeedCore.V5.SpinU
