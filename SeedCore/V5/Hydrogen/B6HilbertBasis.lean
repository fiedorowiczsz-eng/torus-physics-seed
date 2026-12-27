import SeedCore.V5.Hydrogen.B6HilbertCompact

/-!
# B6.1. Jawna baza Hilberta i rozwinięcie spektralne

Wektory bazy niosą indeks powłoki i parę współrzędnych tensora. Z ich
zupełności dostajemy rozwinięcie Hamiltonianu na dowolnym stanie w normie
Hilberta, a wybór jednej współrzędnej na każdej powłoce daje ciąg jednostkowy
z obrazami zbieżnymi do zera.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open SeedCore.L5_HydrogenLevels Filter Topology Submodule

abbrev StateIndex := Σ k, PairIndex k

def shellVector (i : StateIndex) : Hilbert :=
  lp.single (E := Block) 2 i.1 (EuclideanSpace.single i.2 1)

theorem shellVector_inner (i : StateIndex) (x : Hilbert) :
    inner ℂ (shellVector i) x = x i.1 i.2 := by
  rw [shellVector, lp.inner_single_left, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem shellVector_orthonormal : Orthonormal ℂ shellVector := by
  constructor
  · intro i
    rw [shellVector, lp.norm_single (by norm_num)]
    exact EuclideanSpace.orthonormal_single.norm_eq_one _
  · rintro ⟨k, p⟩ ⟨j, q⟩ h
    change inner ℂ (lp.single (E := Block) 2 k (EuclideanSpace.single p 1))
      (lp.single (E := Block) 2 j (EuclideanSpace.single q 1)) = 0
    rw [lp.inner_single_left]
    by_cases hkj : k = j
    · subst j
      rw [lp.single_apply_self]
      exact EuclideanSpace.orthonormal_single.inner_eq_zero
        (fun hpq => h (congrArg (Sigma.mk k) hpq))
    rw [lp.single_apply_ne _ _ _ hkj, inner_zero_right]

/-- Wektor prostopadły do wszystkich tych wektorów ma wszystkie współrzędne zerowe. -/
theorem shellVector_total : (span ℂ (Set.range shellVector))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  refine lp.ext (funext fun k => ?_)
  apply PiLp.ext
  intro p
  have h := hx (shellVector ⟨k, p⟩) (subset_span (Set.mem_range_self _))
  rw [shellVector_inner] at h
  exact h

def eigenbasis : HilbertBasis StateIndex ℂ Hilbert :=
  HilbertBasis.mkOfOrthogonalEqBot shellVector_orthonormal shellVector_total

@[simp] theorem eigenbasis_apply (i : StateIndex) : eigenbasis i = shellVector i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot shellVector_orthonormal shellVector_total) i

@[simp] theorem eigenbasis_repr (x : Hilbert) (i : StateIndex) :
    eigenbasis.repr x i = x i.1 i.2 := by
  rw [eigenbasis.repr_apply_apply, eigenbasis_apply, shellVector_inner]

theorem pauliH_hilbert_shellVector (e : ℝ) (i : StateIndex) :
    pauliH_hilbert e (shellVector i) = (energy e i.1 : ℂ) • shellVector i :=
  pauliH_hilbert_single e _ _

/-- Szereg spektralny zbiega w normie nawet dla stanów o nieskończonym nośniku. -/
theorem pauliH_hilbert_hasSum (e : ℝ) (x : Hilbert) :
    HasSum (fun i : StateIndex =>
      ((energy e i.1 : ℂ) * x i.1 i.2) • shellVector i) (pauliH_hilbert e x) := by
  have h := (eigenbasis.hasSum_repr x).mapL (pauliH_hilbert e)
  simpa only [eigenbasis_repr, eigenbasis_apply, map_smul, pauliH_hilbert_shellVector,
    smul_smul, mul_comm] using h

/-- Po jednej kolumnie bazy z kolejnych powłok. -/
def shellUnit (k : ℕ) : Hilbert := shellVector ⟨k, 0, 0⟩

theorem shellUnit_orthonormal : Orthonormal ℂ shellUnit :=
  shellVector_orthonormal.comp (fun k => ⟨k, 0, 0⟩)
    (fun _ _ h => congrArg Sigma.fst h)

theorem hilbert_infiniteDimensional : ¬ FiniteDimensional ℂ Hilbert := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite shellUnit shellUnit_orthonormal.linearIndependent

theorem shellUnit_approx_zero (e : ℝ) :
    Tendsto (fun k => pauliH_hilbert e (shellUnit k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (energy_tendsto_zero e).norm
  rw [norm_zero] at h
  refine h.congr fun k => ?_
  rw [show pauliH_hilbert e (shellUnit k) = (energy e k : ℂ) • shellUnit k from
    pauliH_hilbert_shellVector e ⟨k, 0, 0⟩, norm_smul,
    shellUnit_orthonormal.norm_eq_one, mul_one]

end SeedCore.V5.B6Hilbert
end
