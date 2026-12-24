import SeedCore.L5_CoulombCasimir

/-! # Operatorowe rozwiązanie znormalizowanej relacji Coulomba

C = L² + A² + 1 dla przeskalowanego A. Równanie H C = -E₀·1 ma dokładnie
jedno rozwiązanie wśród wszystkich endomorfizmów algebraicznej sumy prostej.
Nie nakładamy z góry diagonalności, samosprzężoności ani relacji komutacji H.
Wniosek zależy od tożsamości Coulomba i doboru reprezentacji. Skończony
nośnik w `BoundSpace` pozwala odwracać niezerowe bloki osobno. Widmo
algebraiczne pomija punkt skupienia 0. Nie przechodzimy do dopełnienia
Hilberta, dynamiki atomu ani ekranowania wieloelektronowego (31.b).
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_HydrogenOperator
open SeedCore.L5_HydrogenLevels SeedCore.L5_CoulombCasimir

open Matrix Module
open scoped TensorProduct DirectSum
open SeedCore.L5_FockSphereAndMadelungBounds
attribute [local instance] LieRing.ofAssociativeRing

theorem block_add (T U : ∀ k, L5_SO4Shell.Op k) : block T + block U = block (fun k => T k + U k) := by
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  exact (Matrix.add_mulVec (T i) (U i) (v i)).symm

theorem block_mul (T U : ∀ k, L5_SO4Shell.Op k) : block T * block U = block (fun k => T k * U k) := by
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  exact Matrix.mulVec_mulVec (v i) (T i) (U i)

theorem block_one : block (fun k => (1 : L5_SO4Shell.Op k)) = 1 := by
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  exact Matrix.one_mulVec (v i)

def whole (T : ∀ k, Fin 3 → L5_SO4Shell.Op k) (i : Fin 3) : End ℂ BoundSpace :=
  block (fun k => T k i)

theorem whole_dot (T U : ∀ k, Fin 3 → L5_SO4Shell.Op k) :
    dotOp (whole T) (whole U) = block (fun k => dotOp (T k) (U k)) := by
  simp only [dotOp, Fin.sum_univ_three, whole, block_mul, block_add]

theorem whole_orthogonal : dotOp (whole L5_SO4Shell.L) (whole L5_SO4Shell.A) = 0 := by
  rw [whole_dot]
  have h (k : ℕ) : dotOp (L5_SO4Shell.L k) (L5_SO4Shell.A k) = 0 := L5_SO4Shell.L_dot_A k
  simp only [h]
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  exact Matrix.zero_mulVec (v i)

def principal : End ℂ BoundSpace :=
  dotOp (whole L5_SO4Shell.L) (whole L5_SO4Shell.L) + dotOp (whole L5_SO4Shell.A) (whole L5_SO4Shell.A) + 1

theorem principal_diagonal : principal = L5_HydrogenLevels.diagonal (fun k => ((k:ℂ)+1)^2) := by
  unfold principal
  rw [whole_dot, whole_dot, block_add, ← block_one, block_add]
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  rw [block_apply, L5_HydrogenLevels.diagonal_apply, casimir_scalar i _ _ (L5_SO4Shell.casimir i),
    Matrix.smul_mulVec, Matrix.one_mulVec]

theorem principal_inverse :
    principal * L5_HydrogenLevels.diagonal (fun k => (((k:ℂ)+1)^2)⁻¹) = 1 := by
  rw [principal_diagonal]
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  have hi : ((i:ℂ)+1)^2 ≠ 0 := by
    exact_mod_cast (by positivity : ((i:ℝ)+1)^2 ≠ 0)
  rw [mul_apply_eq_comp, L5_HydrogenLevels.diagonal_apply, L5_HydrogenLevels.diagonal_apply, smul_inv_smul₀ hi]
  rfl

theorem hamiltonian_relation (e : ℝ) :
    pauliH e * principal = -(e:ℂ) • (1 : End ℂ BoundSpace) := by
  rw [principal_diagonal]
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  rw [mul_apply_eq_comp, pauliH, L5_HydrogenLevels.diagonal_apply, L5_HydrogenLevels.diagonal_apply, smul_smul]
  have h : (energy e i : ℂ) * ((i:ℂ)+1)^2 = -(e:ℂ) := by
    have hr : energy e i * ((i:ℝ)+1)^2 = -e := div_mul_cancel₀ _ (by positivity)
    exact_mod_cast hr
  rw [h]
  rfl

/-- Nie zakładamy, że H zachowuje powłoki. -/
theorem hamiltonian_iff (e : ℝ) (H : End ℂ BoundSpace) :
    H * principal = -(e:ℂ) • (1 : End ℂ BoundSpace) ↔ H = pauliH e := by
  constructor
  · intro h
    let B := L5_HydrogenLevels.diagonal (fun k => (((k:ℂ)+1)^2)⁻¹)
    have h' := congrArg (fun X : End ℂ BoundSpace => X * B) (h.trans (hamiltonian_relation e).symm)
    dsimp only [B] at h'
    rwa [mul_assoc, mul_assoc, principal_inverse, mul_one, mul_one] at h'
  · rintro rfl
    exact hamiltonian_relation e

theorem operator_solution {e : ℝ} (he : 0 < e) (H : End ℂ BoundSpace)
    (h : H * principal = -(e:ℂ) • (1 : End ℂ BoundSpace)) :
    (∀ X, Commute H (action X)) ∧
    spectrum ℂ H = Set.range (fun k => (energy e k : ℂ)) ∧
    (∀ z : ℂ, H.HasEigenvalue z ↔ ∃! k : ℕ, (energy e k : ℂ) = z) ∧
    ∀ k : ℕ, finrank ℂ (H.eigenspace (energy e k : ℂ)) = (k+1)^2 ∧
     CoulombIdentity e (energy e k) (L5_SO4Shell.L k) (rawR e (energy e k) (L5_SO4Shell.A k)) := by
  rw [(hamiltonian_iff e H).mp h]
  exact ⟨symmetry e, pauli_spectrum e, bound_levels he, fun k =>
    ⟨multiplicity he k, (shell_pauli he (energy_neg he k) k).mpr rfl⟩⟩

/-- Zależny od powłoki surowy wektor R. -/
def runge (e : ℝ) (i : Fin 3) : End ℂ BoundSpace :=
  whole (fun k => rawR e (energy e k) (L5_SO4Shell.A k)) i

theorem block_unit_scale (d : ℕ → ℂ) (T : ∀ k, L5_SO4Shell.Op k) :
    L5_HydrogenLevels.diagonal d * block T = block (fun k => d k • T k) := by
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  rw [mul_apply_eq_comp, L5_HydrogenLevels.diagonal_apply, block_apply, block_apply, Matrix.smul_mulVec]

theorem runge_orthogonal (e : ℝ) : dotOp (whole L5_SO4Shell.L) (runge e) = 0 := by
  unfold runge
  rw [whole_dot]
  have h (k : ℕ) :
      dotOp (L5_SO4Shell.L k) (rawR e (energy e k) (L5_SO4Shell.A k)) = 0 :=
    raw_orthogonal e _ _ _ (L5_SO4Shell.L_dot_A k)
  simp only [h]
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  exact Matrix.zero_mulVec (v i)

theorem runge_coulomb {e : ℝ} (he : 0 < e) :
    dotOp (runge e) (runge e) = 1 +
      (e:ℂ)⁻¹ • (pauliH e * (dotOp (whole L5_SO4Shell.L) (whole L5_SO4Shell.L) + 1)) := by
  unfold runge pauliH
  rw [whole_dot, whole_dot, ← block_one, block_add, block_unit_scale]
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  have hi := (shell_pauli he (energy_neg he i) i).mpr rfl
  unfold CoulombIdentity at hi
  rw [block_apply, hi, Matrix.add_mulVec, Matrix.smul_mulVec]
  change _ = (1 : L5_SO4Shell.Op i) *ᵥ v i + (e:ℂ)⁻¹ •
    (((energy e i : ℂ) • (dotOp (L5_SO4Shell.L i) (L5_SO4Shell.L i) + 1)) *ᵥ v i)
  rw [Matrix.smul_mulVec, smul_smul, Complex.ofReal_div, div_eq_mul_inv, mul_comm]

theorem atomic_operator :
    dotOp (runge (1/2)) (runge (1/2)) = 1 +
      (2:ℂ) • (pauliH (1/2) * (dotOp (whole L5_SO4Shell.L) (whole L5_SO4Shell.L) + 1)) := by
  simpa using runge_coulomb (by norm_num : (0 : ℝ) < 1 / 2)

theorem diagonal_family_iff {e : ℝ} (he : 0 < e) (E : ℕ → ℝ) (h : ∀ k, E k < 0) :
    (∀ k, CoulombIdentity e (E k) (L5_SO4Shell.L k) (rawR e (E k) (L5_SO4Shell.A k))) ↔
      E = energy e := by
  simp only [shell_pauli he (h _), funext_iff]

open Filter Topology

/-- Dla dodatniej skali punkt 0 jest jedynym elementem dodanym przez domknięcie
widma w ℂ. Granica jest topologiczna i nie wymaga zmiany przestrzeni operatora. -/
theorem spectrum_closure {e : ℝ} (he : 0 < e) (H : End ℂ BoundSpace)
    (h : H * principal = -(e:ℂ) • (1 : End ℂ BoundSpace)) :
    Tendsto (fun k => (energy e k : ℂ)) atTop (𝓝 0) ∧
    0 ∉ spectrum ℂ H ∧ closure (spectrum ℂ H) = insert 0 (spectrum ℂ H) := by
  have hp : Tendsto (fun k : ℕ => ((k : ℝ) + 1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun k => (energy e k : ℂ)) atTop (𝓝 0) := by
    simpa only [energy, Complex.ofReal_zero] using (hp.const_div_atTop (-e)).ofReal
  rw [(operator_solution he H h).2.1]
  refine ⟨ht, ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro ⟨k, hk⟩
    exact (energy_neg he k).ne (Complex.ofReal_eq_zero.mp hk)
  · exact closure_minimal (Set.subset_insert _ _) ht.isCompact_insert_range.isClosed
  · exact Set.insert_subset (mem_closure_of_tendsto ht (.of_forall Set.mem_range_self))
      subset_closure

end SeedCore.L5_HydrogenOperator
end

namespace SeedCore.L5_HydrogenOperator

/-! ## Audyt zależności -/

#print axioms block_add
#print axioms block_mul
#print axioms block_one
#print axioms whole
#print axioms whole_dot
#print axioms whole_orthogonal
#print axioms principal
#print axioms principal_diagonal
#print axioms principal_inverse
#print axioms hamiltonian_relation
#print axioms hamiltonian_iff
#print axioms operator_solution
#print axioms runge
#print axioms block_unit_scale
#print axioms runge_orthogonal
#print axioms runge_coulomb
#print axioms atomic_operator
#print axioms diagonal_family_iff
#print axioms spectrum_closure

end SeedCore.L5_HydrogenOperator
