import SeedCore.V5.Optics.B5CFLWeights

/-!
Rozkład na mody dla dowolnych dodatnich wag. Liczba modów to dokładnie
wymiar całej przestrzeni łączy. Wartość maksymalna jest zarazem najlepszą
stałą w nierówności form i wartością własną operatora SEED.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open scoped RealInnerProductSpace

abbrev ModeIndex (n : Fin 3 → ℕ) := Fin (Module.finrank ℝ (LinkSpace n))

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def topIndex (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : ModeIndex n :=
  ⟨0, Module.finrank_pos⟩

namespace Medium

variable (M : Medium n)

def normalizedK : Module.End ℝ (LinkSpace n) := M.weight.conj M.K

theorem normalizedK_weight (A : LinkArray n) :
    M.normalizedK (M.weight A) = M.weight (M.K A) := by
  rw [normalizedK, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

theorem normalizedK_symmetric : M.normalizedK.IsSymmetric := by
  intro u v
  obtain ⟨A, rfl⟩ := M.weight.surjective u
  obtain ⟨B, rfl⟩ := M.weight.surjective v
  rw [normalizedK_weight, normalizedK_weight, weighted_symmetric]

theorem normalizedK_positive : M.normalizedK.IsPositive := by
  refine (LinearMap.isPositive_iff _).mpr ⟨M.normalizedK_symmetric, fun u => ?_⟩
  obtain ⟨A, rfl⟩ := M.weight.surjective u
  rw [normalizedK_weight, ← stiffness_eq]
  exact M.stiffness_nonneg A

theorem normalizedK_selfAdjoint : IsSelfAdjoint M.normalizedK :=
  M.normalizedK_positive.isSelfAdjoint

def basis : OrthonormalBasis (ModeIndex n) ℝ (LinkSpace n) :=
  M.normalizedK_symmetric.eigenvectorBasis rfl

def eigenvalue : ModeIndex n → ℝ := M.normalizedK_symmetric.eigenvalues rfl

def lambdaMax : ℝ := M.eigenvalue (topIndex n)

def mode (i : ModeIndex n) : LinkArray n := M.weight.symm (M.basis i)

def topMode : LinkArray n := M.mode (topIndex n)

def coeff : LinkArray n ≃ₗ[ℝ] (ModeIndex n → ℝ) :=
  (M.weight.trans M.basis.repr.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ _)

theorem coeff_apply (A : LinkArray n) (i : ModeIndex n) :
    M.coeff A i = M.basis.repr (M.weight A) i := rfl

theorem weight_mode (i : ModeIndex n) : M.weight (M.mode i) = M.basis i :=
  M.weight.apply_symm_apply _

theorem mode_mass (i : ModeIndex n) : M.mass (M.mode i) = 1 := by
  rw [← norm_weight_sq, weight_mode, OrthonormalBasis.norm_eq_one, one_pow]

theorem mode_ne_zero (i : ModeIndex n) : M.mode i ≠ 0 := by
  intro h
  have he := M.mode_mass i
  rw [h, ← norm_weight_sq, map_zero, norm_zero] at he
  norm_num at he

theorem K_mode (i : ModeIndex n) : M.K (M.mode i) = M.eigenvalue i • M.mode i := by
  apply M.weight.injective
  rw [← normalizedK_weight, map_smul, weight_mode]
  exact M.normalizedK_symmetric.apply_eigenvectorBasis rfl i

theorem coeff_K (A : LinkArray n) (i : ModeIndex n) :
    M.coeff (M.K A) i = M.eigenvalue i * M.coeff A i := by
  rw [coeff_apply, coeff_apply, ← normalizedK_weight]
  exact M.normalizedK_symmetric.eigenvectorBasis_apply_self_apply rfl _ i

theorem eigenvalue_nonneg (i : ModeIndex n) : 0 ≤ M.eigenvalue i :=
  M.normalizedK_positive.nonneg_eigenvalues rfl i

theorem eigenvalue_le_max (i : ModeIndex n) : M.eigenvalue i ≤ M.lambdaMax :=
  M.normalizedK_symmetric.eigenvalues_antitone rfl
    (show topIndex n ≤ i from Nat.zero_le _)

theorem lambdaMax_nonneg : 0 ≤ M.lambdaMax := M.eigenvalue_nonneg _

theorem topMode_mass : M.mass M.topMode = 1 := M.mode_mass _

theorem topMode_ne_zero : M.topMode ≠ 0 := M.mode_ne_zero _

theorem K_topMode : M.K M.topMode = M.lambdaMax • M.topMode := M.K_mode _

theorem topMode_stiffness : M.stiffness M.topMode = M.lambdaMax := by
  rw [M.stiffness_of_eigen M.K_topMode, topMode_mass, mul_one]

theorem mode_hasEigenvector (i : ModeIndex n) :
    Module.End.HasEigenvector M.K (M.eigenvalue i) (M.mode i) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (M.K_mode i), M.mode_ne_zero i⟩

theorem eigenvalue_of_mode {P : LinkArray n} {μ : ℝ} (hp : P ≠ 0) (h : M.K P = μ • P) :
    ∃ i : ModeIndex n, M.eigenvalue i = μ := by
  apply M.normalizedK_symmetric.exists_eigenvalues_eq rfl
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := M.weight P)
  constructor
  · rw [Module.End.mem_eigenspace_iff, normalizedK_weight, h, map_smul]
  · intro hz
    exact hp (M.weight.injective (hz.trans (map_zero M.weight).symm))

theorem zero_mode : ∃ i : ModeIndex n, M.eigenvalue i = 0 := by
  let P : LinkArray n := fun _ _ => 1
  have hp : P ≠ 0 := by
    intro hz
    have hc := congrFun (congrFun hz 0) (0 : Sites n)
    exact one_ne_zero hc
  apply M.eigenvalue_of_mode hp
  rw [zero_smul, K_zero_iff]
  intro a b x
  simp [flux, P]

theorem mass_parseval (A : LinkArray n) :
    M.mass A = ∑ i, M.coeff A i ^ 2 := by
  rw [← norm_weight_sq, ← M.basis.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem stiffness_parseval (A : LinkArray n) :
    M.stiffness A = ∑ i, M.eigenvalue i * M.coeff A i ^ 2 := by
  rw [stiffness_eq, ← M.basis.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply, ← coeff_apply, ← coeff_apply, coeff_K, sq, mul_assoc]

theorem rayleigh_bound (A : LinkArray n) :
    M.stiffness A ≤ M.lambdaMax * M.mass A := by
  rw [stiffness_parseval, mass_parseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (M.eigenvalue_le_max i) (sq_nonneg _)

/-- Optymalny iloraz Rayleigha jest osiągnięty, nawet gdy operator jest zerowy. -/
theorem rayleigh_maximum :
    IsGreatest {r : ℝ | ∃ A : LinkArray n, A ≠ 0 ∧ r = M.stiffness A / M.mass A}
      M.lambdaMax := by
  refine ⟨⟨M.topMode, M.topMode_ne_zero, ?_⟩, ?_⟩
  · rw [topMode_stiffness, topMode_mass, div_one]
  · rintro _ ⟨A, hA, rfl⟩
    exact (div_le_iff₀ (M.mass_pos hA)).mpr (M.rayleigh_bound A)

theorem lambdaMax_le_iff (r : ℝ) :
    M.lambdaMax ≤ r ↔ ∀ A : LinkArray n, M.stiffness A ≤ r * M.mass A := by
  constructor
  · intro h A
    refine le_trans (M.rayleigh_bound A) (mul_le_mul_of_nonneg_right h ?_)
    rw [← norm_weight_sq]
    exact sq_nonneg _
  · intro h
    simpa only [topMode_stiffness, topMode_mass, mul_one] using h M.topMode

theorem K_maximum : IsGreatest (spectrum ℝ M.K) M.lambdaMax := by
  refine ⟨Module.End.hasEigenvalue_iff_mem_spectrum.mp
    (Module.End.hasEigenvalue_of_hasEigenvector (M.mode_hasEigenvector (topIndex n))), ?_⟩
  intro r hr
  obtain ⟨A, hA, hn⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hr).exists_hasEigenvector
  have h := M.rayleigh_bound A
  rw [M.stiffness_of_eigen (Module.End.mem_eigenspace_iff.mp hA)] at h
  exact le_of_mul_le_mul_right h (M.mass_pos hn)

end Medium
end SeedCore.V5.B5CFL
