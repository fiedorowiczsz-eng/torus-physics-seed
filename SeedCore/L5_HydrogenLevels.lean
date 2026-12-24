import SeedCore.L5_FockSphereAndMadelungBounds
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Powłoki n = k + 1 i operator algebraiczny

Na algebraicznej sumie prostej (skończony nośnik, jedna kopia każdego
zrównoważonego tensora) wyznaczamy całe widmo i przestrzenie własne.
Pracujemy bez dopełnienia Hilberta. To algebraiczny model Pauliego–Focka
jednego elektronu bez dodatkowej krotności spinowej. Wyprowadzenie dynamiki
atomu i ekranowania wieloelektronowego z SEED (31.b) pozostaje otwarte.
Tożsamość Coulomba wymuszającą poniższy ciąg energii sprawdza osobny moduł.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_HydrogenLevels

open SeedCore.L5_FockSphereAndMadelungBounds
open Module
open scoped DirectSum TensorProduct

abbrev V (k : ℕ) := Fin (k+1) → ℂ
abbrev PairIndex (k : ℕ) := Fin (k+1) × Fin (k+1)
abbrev Level (k : ℕ) := PairIndex k → ℂ
abbrev BoundSpace := ⨁ k : ℕ, Level k

def tensorChart (k : ℕ) : V k ⊗[ℂ] V k ≃ₗ[ℂ] Level k :=
  ((Pi.basisFun ℂ (Fin (k+1))).tensorProduct (Pi.basisFun ℂ (Fin (k+1)))).equivFun

theorem level_dimension (k : ℕ) : finrank ℂ (Level k) = (k+1)^2 := by
  simp [Level, PairIndex, sq]

theorem tensor_dimension (k : ℕ) : finrank ℂ (V k ⊗[ℂ] V k) = (k+1)^2 :=
  (tensorChart k).finrank_eq.trans (level_dimension k)

theorem orbital_sum (n : ℕ) : ∑ l ∈ Finset.range n, (2*l + 1) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem valid_physical (k l : ℕ) : Madelung.Valid true (k+1,l) ↔ l < k+1 := by
  simp [Madelung.Valid]

theorem admissible_count (k : ℕ) :
    finrank ℂ (V k ⊗[ℂ] V k) =
      ∑ l ∈ Finset.range (k+1), (2*l + 1) ∧
    ∀ l, l ∈ Finset.range (k+1) ↔ Madelung.Valid true (k+1,l) := by
  simp only [tensor_dimension, orbital_sum, valid_physical, Finset.mem_range, iff_self,
    implies_true, and_self]

def energy (e : ℝ) (k : ℕ) := -e / ((k : ℝ) + 1)^2

theorem energy_neg {e : ℝ} (he : 0 < e) (k : ℕ) : energy e k < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos he) (by positivity)

theorem energy_injective {e : ℝ} (he : 0 < e) : Function.Injective (energy e) := by
  intro i j h
  have hi : 0 < (i : ℝ) + 1 := by positivity
  have hj : 0 < (j : ℝ) + 1 := by positivity
  unfold energy at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have hh := mul_left_cancel₀ (neg_ne_zero.mpr he.ne') h
  have hsq := congrArg Real.sqrt hh
  rw [Real.sqrt_sq hj.le, Real.sqrt_sq hi.le] at hsq
  exact_mod_cast (add_right_cancel hsq).symm

def diagonal (d : ℕ → ℂ) : End ℂ BoundSpace :=
  DirectSum.lmap (fun i => d i • (LinearMap.id : End ℂ (Level i)))

theorem diagonal_apply (d : ℕ → ℂ) (v : BoundSpace) (i : ℕ) :
    diagonal d v i = d i • v i := rfl

theorem diagonal_lof (d : ℕ → ℂ) (i : ℕ) (u : Level i) :
    diagonal d (DirectSum.lof ℂ ℕ Level i u) = d i • DirectSum.lof ℂ ℕ Level i u := by
  rw [diagonal, DirectSum.lmap_lof, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

theorem diagonal_eigen (d : ℕ → ℂ) (i : ℕ) : (diagonal d).HasEigenvalue (d i) := by
  let v : Level i := fun _ => 1
  refine End.hasEigenvalue_of_hasEigenvector
    (x := DirectSum.lof ℂ ℕ Level i v) ⟨End.mem_eigenspace_iff.mpr (diagonal_lof d i v), ?_⟩
  intro hz
  have h := congrArg (DirectSum.component ℂ ℕ Level i) hz
  rw [DirectSum.component.lof_self, map_zero] at h
  exact one_ne_zero (congrFun h (0,0))

/-- Poza zbiorem wartości jawna odwrotność ma mnożniki (z - dᵢ)⁻¹.
Nie wymagamy jednostajnego ograniczenia tych odwrotności. -/
theorem algebraic_spectrum (d : ℕ → ℂ) : spectrum ℂ (diagonal d) = Set.range d := by
  ext z
  constructor
  · intro hz
    by_contra hn
    have hc (i : ℕ) : z - d i ≠ 0 := sub_ne_zero.mpr fun h => hn ⟨i, h.symm⟩
    let B := algebraMap ℂ (End ℂ BoundSpace) z - diagonal d
    have hb (v : BoundSpace) (i : ℕ) : B v i = (z - d i) • v i := by
      rw [sub_smul]
      rfl
    let S := diagonal (fun i => (z - d i)⁻¹)
    have hl : Function.LeftInverse S B := by
      intro v
      refine DirectSum.ext fun i => ?_
      rw [show S (B v) i = (z-d i)⁻¹ • B v i from rfl, hb, inv_smul_smul₀ (hc i)]
    have hr : Function.RightInverse S B := by
      intro v
      refine DirectSum.ext fun i => ?_
      rw [hb, show S v i = (z-d i)⁻¹ • v i from rfl, smul_inv_smul₀ (hc i)]
    exact (spectrum.mem_iff.mp hz) ((End.isUnit_iff B).mpr ⟨hl.injective, hr.surjective⟩)
  · rintro ⟨i,rfl⟩
    exact (diagonal_eigen d i).mem_spectrum

theorem diagonal_eigen_iff (d : ℕ → ℂ) (z : ℂ) :
    (diagonal d).HasEigenvalue z ↔ ∃ i, d i = z := by
  constructor
  · intro h
    exact (show z ∈ Set.range d by rw [← algebraic_spectrum]; exact h.mem_spectrum)
  · rintro ⟨i, rfl⟩
    exact diagonal_eigen d i

theorem support_one {d : ℕ → ℂ} (hd : Function.Injective d) (i : ℕ)
    (v : BoundSpace) (hv : v ∈ (diagonal d).eigenspace (d i)) :
    DirectSum.lof ℂ ℕ Level i (v i) = v := by
  refine DirectSum.ext fun j => ?_
  rw [DirectSum.lof_eq_of]
  by_cases h : j = i
  · subst j
    rw [DirectSum.of_eq_same]
  rw [DirectSum.of_eq_of_ne i j _ h]
  have hsub : (d j - d i) • v j = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (congrArg (fun x : BoundSpace => x j) (End.mem_eigenspace_iff.mp hv))
  exact ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hd.ne h))).symm

def eigenChart (d : ℕ → ℂ) (hd : Function.Injective d) (i : ℕ) :
    Level i ≃ₗ[ℂ] (diagonal d).eigenspace (d i) := by
  let L := (DirectSum.lof ℂ ℕ Level i).codRestrict ((diagonal d).eigenspace (d i))
    (fun u => End.mem_eigenspace_iff.mpr (diagonal_lof d i u))
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro x y he
    have hh : DirectSum.lof ℂ ℕ Level i x = DirectSum.lof ℂ ℕ Level i y :=
      congrArg Subtype.val he
    have heq := congrArg (DirectSum.component ℂ ℕ Level i) hh
    rwa [DirectSum.component.lof_self, DirectSum.component.lof_self] at heq
  · intro v
    exact ⟨v.val i, Subtype.ext (support_one hd i v.val v.property)⟩

def pauliH (e : ℝ) : End ℂ BoundSpace := diagonal (fun i => (energy e i : ℂ))

theorem pauli_spectrum (e : ℝ) :
    spectrum ℂ (pauliH e) = Set.range (fun k => (energy e k : ℂ)) :=
  algebraic_spectrum _

def shellChart {e : ℝ} (he : 0 < e) (k : ℕ) :
    V k ⊗[ℂ] V k ≃ₗ[ℂ] (pauliH e).eigenspace (energy e k : ℂ) :=
  (tensorChart k).trans (eigenChart (fun i => (energy e i : ℂ))
    (Complex.ofReal_injective.comp (energy_injective he)) k)

theorem multiplicity {e : ℝ} (he : 0 < e) (k : ℕ) :
    finrank ℂ ((pauliH e).eigenspace (energy e k : ℂ)) = (k+1)^2 :=
  (shellChart he k).finrank_eq.symm.trans (tensor_dimension k)

theorem bound_levels {e : ℝ} (he : 0 < e) (z : ℂ) :
    (pauliH e).HasEigenvalue z ↔ ∃! k : ℕ, (energy e k : ℂ) = z := by
  rw [pauliH, diagonal_eigen_iff]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,rfl,fun _ h => energy_injective he (Complex.ofReal_injective h)⟩
  · exact ExistsUnique.exists

/-- Przeliczenie ujemnej energii na dodatnią skalę pędu. -/
def momentum (m e : ℝ) (k : ℕ) := Real.sqrt (-2 * m * energy e k)

theorem momentum_eq {m e : ℝ} (hm : 0 < m) (he : 0 < e) (k : ℕ) :
    momentum m e k = Real.sqrt (2*m*e) / ((k : ℝ)+1) := by
  unfold momentum energy
  rw [show (-2 : ℝ) * m * (-e / ((k:ℝ)+1)^2) = 2*m*e / ((k:ℝ)+1)^2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

theorem momentum_pos {m e : ℝ} (hm : 0 < m) (he : 0 < e) (k : ℕ) :
    0 < momentum m e k := by
  rw [momentum_eq hm he]
  positivity

theorem fock_level {m e : ℝ} (hm : 0 < m) (he : 0 < e) (k : ℕ) (p : ℝ × ℝ × ℝ) :
    Sphere3 (fockForward p (momentum m e k)) ∧
    fockForward p (momentum m e k) ≠ southPole ∧
    fockInverse (fockForward p (momentum m e k)) (momentum m e k) = p ∧
    (∀ u, (∃! q, fockForward q (momentum m e k) = u) ↔ Sphere3 u ∧ u ≠ southPole) := by
  have hp := momentum_pos hm he k
  exact ⟨fockForward_onS3 p hp, fun h => fock_omits_southPole hp ⟨p,h⟩,
    fockInverse_fockForward p hp, fun _ => fock_unique_preimage hp⟩

/-- Identyczne indeksy dopuszczalne, inne pytanie. Porządek ekranowanej wagi
jest warunkowy i nie wynika z widma jednego elektronu. -/
theorem shell_and_madelung {e : ℝ} (he : 0 < e) (k : ℕ) (ε : ℝ) :
    finrank ℂ ((pauliH e).eigenspace (energy e k : ℂ)) =
      ∑ l ∈ Finset.range (k+1), (2*l+1) ∧
    (∀ l, l ∈ Finset.range (k+1) ↔ Madelung.Valid true (k+1,l)) ∧
    (Madelung.Agreement false ε ↔ 0 < ε ∧ ε < 4/5) ∧
    (Madelung.Agreement true ε ↔ 0 < ε ∧ ε < 6/7) := by
  rw [multiplicity he, orbital_sum]
  exact ⟨rfl, (admissible_count k).2, Madelung.full ε, Madelung.physical_indices ε⟩

end SeedCore.L5_HydrogenLevels
end

namespace SeedCore.L5_HydrogenLevels

/-! ## Audyt zależności -/

#print axioms V
#print axioms PairIndex
#print axioms Level
#print axioms BoundSpace
#print axioms tensorChart
#print axioms level_dimension
#print axioms tensor_dimension
#print axioms orbital_sum
#print axioms valid_physical
#print axioms admissible_count
#print axioms energy
#print axioms energy_neg
#print axioms energy_injective
#print axioms diagonal
#print axioms diagonal_apply
#print axioms diagonal_lof
#print axioms diagonal_eigen
#print axioms algebraic_spectrum
#print axioms diagonal_eigen_iff
#print axioms support_one
#print axioms eigenChart
#print axioms pauliH
#print axioms pauli_spectrum
#print axioms shellChart
#print axioms multiplicity
#print axioms bound_levels
#print axioms momentum
#print axioms momentum_eq
#print axioms momentum_pos
#print axioms fock_level
#print axioms shell_and_madelung

end SeedCore.L5_HydrogenLevels
