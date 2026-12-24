import SeedCore.L5_HydrogenLevels
import Mathlib.Algebra.Lie.OfAssociative
import SeedCore.L5_SO4Lie
import SeedCore.L5_SO4Shell

/-! # Dwie normalizacje wektora Rungego–Lenza

E₀ > 0 to skala energii, E < 0 to szukana energia. W jednostkach
atomowych E₀ = 1/2, zatem E/E₀ = 2E. Operator A jest przeskalowany
i należy do algebry zwartej. Surowy R = √(-E/E₀) A występuje w drugiej
tożsamości Coulomba. Nie używamy jej dla nieprzeskalowanego argumentu A.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_CoulombCasimir
open SeedCore.L5_HydrogenLevels

variable {B : Type} [Ring B] [Algebra ℂ B]

def dotOp (X Y : Fin 3 → B) : B := ∑ a, X a * Y a

def rScale (e E : ℝ) : ℂ := ↑(Real.sqrt (-E / e))

def rawR (e E : ℝ) (A : Fin 3 → B) (a : Fin 3) : B := rScale e E • A a

def CoulombIdentity (e E : ℝ) (L R : Fin 3 → B) : Prop :=
  dotOp R R = 1 + ((E / e : ℝ) : ℂ) • (dotOp L L + 1)

theorem scale_squared {e E : ℝ} (he : 0 < e) (hE : E < 0) :
    rScale e E * rScale e E = -((E / e : ℝ) : ℂ) := by
  rw [← sq, rScale, ← Complex.ofReal_pow, Real.sq_sqrt (div_pos (neg_pos.mpr hE) he).le, neg_div,
    Complex.ofReal_neg]

theorem normalized_again {e E : ℝ} (he : 0 < e) (hE : E < 0) (A : Fin 3 → B) (a : Fin 3) :
    (rScale e E)⁻¹ • rawR e E A a = A a := by
  have hc : rScale e E ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (div_pos (neg_pos.mpr hE) he)).ne'
  exact inv_smul_smul₀ hc _

theorem raw_square {e E : ℝ} (he : 0 < e) (hE : E < 0) (A : Fin 3 → B) :
    dotOp (rawR e E A) (rawR e E A) = -((E / e : ℝ) : ℂ) • dotOp A A := by
  simp only [dotOp, rawR, smul_mul_assoc, mul_smul_comm, smul_smul,
    scale_squared he hE, Finset.smul_sum]

theorem raw_orthogonal (e E : ℝ) (L A : Fin 3 → B) (h : dotOp L A = 0) :
    dotOp L (rawR e E A) = 0 := by
  simp only [dotOp, rawR, mul_smul_comm, ← Finset.smul_sum]
  exact (congrArg (fun z => rScale e E • z) h).trans (smul_zero _)

theorem raw_bracket {e E : ℝ} (he : 0 < e) (hE : E < 0) (L A : Fin 3 → B)
    (h : ∀ i, ⁅A i, A (i+1)⁆ = Complex.I • L (i+2)) (i : Fin 3) :
    ⁅rawR e E A i, rawR e E A (i+1)⁆ =
      (-((E / e : ℝ) : ℂ) * Complex.I) • L (i+2) := by
  have hh (c : ℂ) (X Y : B) : ⁅c • X, c • Y⁆ = (c*c) • ⁅X,Y⁆ := by
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
  rw [rawR, rawR, hh, scale_squared he hE, h, mul_smul]

theorem raw_vector (e E : ℝ) (L A : Fin 3 → B)
    (h : ∀ i, ⁅L i, A (i+1)⁆ = Complex.I • A (i+2)) (i : Fin 3) :
    ⁅L i, rawR e E A (i+1)⁆ = Complex.I • rawR e E A (i+2) := by
  have hh (c : ℂ) (X Y : B) : ⁅X, c • Y⁆ = c • ⁅X,Y⁆ := by
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [rawR, rawR, hh, h, smul_comm]

/-- Upraszczanie bez diagonalizacji L² i A² z osobna. -/
theorem coulomb_balance {e E : ℝ} (he : 0 < e) (hE : E < 0) (L A : Fin 3 → B) :
    CoulombIdentity e E L (rawR e E A) ↔
      -((E/e : ℝ) : ℂ) • (dotOp L L + dotOp A A + 1) = 1 := by
  rw [CoulombIdentity, raw_square he hE, ← sub_eq_iff_eq_add]
  have h (x y : B) (c : ℂ) : (-c) • y - c • (x + 1) = (-c) • (x+y+1) := by
    simp only [neg_smul, smul_add]
    abel
  rw [h]

theorem casimir_scalar (k : ℕ) (L A : Fin 3 → B)
    (hc : dotOp L L + dotOp A A = (((k:ℂ)+1)^2-1) • (1 : B)) :
    dotOp L L + dotOp A A + 1 = ((k:ℂ)+1)^2 • (1 : B) := by
  rw [hc, sub_smul, one_smul, sub_add_cancel]

theorem scalar_level_iff {e : ℝ} (he : 0 < e) (E : ℝ) (k : ℕ) :
    -((E/e : ℝ) : ℂ) * ((k:ℂ)+1)^2 = 1 ↔ E = energy e k := by
  have hh : -((E/e : ℝ) : ℂ) * ((k:ℂ)+1)^2 = ((-(E/e) * ((k:ℝ)+1)^2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hh, ← Complex.ofReal_one, Complex.ofReal_inj]
  unfold energy
  rw [eq_div_iff (by positivity : ((k:ℝ)+1)^2 ≠ 0)]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

variable [Nontrivial B]

/-- Dokładna równoważność. Całą treścią dodatkowej przesłanki fizycznej
jest tożsamość dla R. Nie ma wejściowego założenia o wartości poziomu. -/
theorem pauli_of_casimir {e E : ℝ} (he : 0 < e) (hE : E < 0) (k : ℕ) (L A : Fin 3 → B)
    (hc : dotOp L L + dotOp A A = (((k:ℂ)+1)^2-1) • (1 : B)) :
    CoulombIdentity e E L (rawR e E A) ↔ E = energy e k := by
  rw [coulomb_balance he hE, casimir_scalar k L A hc, smul_smul, ← scalar_level_iff he E k]
  constructor
  · intro h
    apply (FaithfulSMul.algebraMap_injective ℂ B)
    simpa only [Algebra.algebraMap_eq_smul_one, one_smul] using h
  · intro h
    rw [h, one_smul]

theorem atomic_units {E : ℝ} (hE : E < 0) (k : ℕ) (L A : Fin 3 → B)
    (hc : dotOp L L + dotOp A A = (((k:ℂ)+1)^2-1) • (1 : B)) :
    let R := rawR (1/2) E A
    dotOp R R = 1 + ((2 * E : ℝ) : ℂ) • (dotOp L L + 1) ↔
      E = -1 / (2 * ((k:ℝ)+1)^2) := by
  have h := pauli_of_casimir (by norm_num : (0 : ℝ) < 1/2) hE k L A hc
  rw [CoulombIdentity, show E / (1/2) = 2*E by ring,
    show energy (1/2) k = -1 / (2 * ((k:ℝ)+1)^2) by unfold energy; field_simp] at h
  exact h

end SeedCore.L5_CoulombCasimir
end

/-! ## Powłoki Pauliego na algebraicznej sumie prostej

Przenosimy rzeczywisty izomorfizm macierzowy na tensor dwóch równych spinów.
Z tożsamości Coulomba dla surowego R wynika jednoznaczność energii powłok.
Mamy jedną kopię każdej powłoki, bez dodatkowego spinu elektronu.
Nie zakładamy ani nie wyprowadzamy równania Schrödingera dla modelu SEED.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_CoulombCasimir
open SeedCore.L5_HydrogenLevels

open Matrix Module
open scoped TensorProduct DirectSum
open SeedCore.L5_FockSphereAndMadelungBounds
attribute [local instance] LieRing.ofAssociativeRing

def rep (k : ℕ) : L5_SO4Lie.so4 →ₗ⁅ℝ⁆ L5_SO4Shell.Op k :=
  (L5_SO4Shell.pairLie k).comp L5_SO4Lie.so4Equiv.toLieHom

theorem axis_match (i : Fin 3) : L5_SO4Lie.spinEquiv (L5_SO4Lie.axis i) = L5_SO4Spin.axis i := by
  apply Subtype.ext
  change L5_SO4Lie.spin (L5_SO4Lie.axis i) = (-Complex.I) • L5_SO4Spin.J 1 i
  ext j k : 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
    norm_num [L5_SO4Lie.spin, L5_SO4Lie.axis, Pi.single_apply, L5_SO4Spin.J, L5_SO4Spin.Jx, L5_SO4Spin.Jy, L5_SO4Spin.Jz,
      L5_SO4Spin.raising, L5_SO4Spin.lowering, L5_SO4Spin.rung, L5_SO4Spin.weight, Matrix.diagonal]

theorem rep_apply (k : ℕ) (X : L5_SO4Lie.so4) :
    rep k X = L5_SO4Shell.pairLie k (L5_SO4Lie.so4Equiv X) := rfl

theorem rep_axes (k : ℕ) (i : Fin 3) :
    rep k (L5_SO4Lie.L (L5_SO4Lie.axis i)) = -Complex.I • L5_SO4Shell.L k i ∧
    rep k (L5_SO4Lie.A (L5_SO4Lie.axis i)) = -Complex.I • L5_SO4Shell.A k i ∧
    rep k (L5_SO4Lie.Jplus (L5_SO4Lie.axis i)) = -Complex.I • L5_SO4Shell.Jplus k i ∧
    rep k (L5_SO4Lie.Jminus (L5_SO4Lie.axis i)) = -Complex.I • L5_SO4Shell.Jminus k i := by
  simp only [rep_apply, L5_SO4Lie.so4Equiv_L, L5_SO4Lie.so4Equiv_A, L5_SO4Lie.so4Equiv_Jplus,
    L5_SO4Lie.so4Equiv_Jminus, axis_match]
  exact ⟨L5_SO4Shell.pairLie_L k i, L5_SO4Shell.pairLie_A k i, L5_SO4Shell.pairLie_plus k i,
    L5_SO4Shell.pairLie_minus k i⟩

theorem faithful (k : ℕ) (hk : 0 < k) : Function.Injective (rep k) :=
  (L5_SO4Shell.pairLie_injective k hk).comp L5_SO4Lie.so4Equiv.injective

theorem irreducible (k : ℕ) (W : Submodule ℂ (Level k))
    (h : ∀ X v, v ∈ W → rep k X *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  apply L5_SO4Shell.pairLie_irreducible k W
  intro p v hv
  obtain ⟨X,rfl⟩ := L5_SO4Lie.so4Equiv.surjective p
  exact h X v hv

theorem rep_tensor (k : ℕ) (X : L5_SO4Lie.so4) (u v : V k) :
    rep k X *ᵥ tensorChart k (u ⊗ₜ[ℂ] v) =
      tensorChart k (((L5_SO4Spin.spinLie k (L5_SO4Lie.so4Equiv X).1 *ᵥ u) ⊗ₜ[ℂ] v) +
        (u ⊗ₜ[ℂ] (L5_SO4Spin.spinLie k (L5_SO4Lie.so4Equiv X).2 *ᵥ v))) :=
  L5_SO4Shell.pairLie_mulVec_tensor k _ _ u v

theorem shell_pauli {e E : ℝ} (he : 0 < e) (hE : E < 0) (k : ℕ) :
    CoulombIdentity e E (L5_SO4Shell.L k) (rawR e E (L5_SO4Shell.A k)) ↔ E = energy e k :=
  pauli_of_casimir he hE k _ _ (L5_SO4Shell.casimir k)

theorem shell_energy_unique {e : ℝ} (he : 0 < e) (k : ℕ) :
    ∃! E : ℝ, E < 0 ∧ CoulombIdentity e E (L5_SO4Shell.L k) (rawR e E (L5_SO4Shell.A k)) :=
  ⟨energy e k, ⟨energy_neg he k, (shell_pauli he (energy_neg he k) k).mpr rfl⟩,
    fun _ h => (shell_pauli he h.1 k).mp h.2⟩

theorem orbital_multiplicities {e : ℝ} (he : 0 < e) (k : ℕ) :
    finrank ℂ ((pauliH e).eigenspace (energy e k : ℂ)) =
      ∑ l : Fin (k+1), finrank ℂ
        (End.eigenspace (Matrix.toLin' (L5_SO4Shell.square (L5_SO4Shell.L k))) ((l.val : ℂ) * (l.val+1 : ℂ))) ∧
    ∀ l : Fin (k+1), Madelung.Valid true (k+1,l.val) := by
  simp only [L5_SO4Shell.square_L_eigenspace_finrank, multiplicity he, L5_SO4Shell.orbital_count,
    valid_physical]
  exact ⟨trivial, fun l => l.isLt⟩


/-- Konsekwencja błędnego użycia przeskalowanego A zamiast R. -/
theorem wrong_scale_constraint {e E : ℝ} (k : ℕ)
    (h : CoulombIdentity e E (L5_SO4Shell.L k) (L5_SO4Shell.A k)) (l : Fin (k+1)) :
    ((k:ℂ)+1)^2 - 1 - (l.val:ℂ)*(l.val+1 : ℂ) =
      1 + ((E / e : ℝ) : ℂ) * ((l.val:ℂ)*(l.val+1 : ℂ) + 1) := by
  let q : L5_SO4Shell.Orbitals k := ⟨l, ⟨0, by omega⟩⟩
  have hn : L5_SO4Shell.angularBasis k q ≠ 0 := (L5_SO4Shell.angularBasis k).ne_zero q
  change L5_SO4Shell.square (L5_SO4Shell.A k) =
    1 + ((E / e : ℝ) : ℂ) • (L5_SO4Shell.square (L5_SO4Shell.L k) + 1) at h
  have hh := L5_SO4Shell.angularBasis_square_A k q
  rw [h, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, one_mulVec,
    (L5_SO4Shell.joint_spectrum k q).1] at hh
  change ((k:ℂ)+1)^2 - 1 - (q.1.val:ℂ)*(q.1.val+1 : ℂ) =
    1 + ((E / e : ℝ) : ℂ) * ((q.1.val:ℂ)*(q.1.val+1 : ℂ) + 1)
  apply sub_eq_zero.mp
  refine ((smul_eq_zero (R := ℂ) (m := L5_SO4Shell.angularBasis k q)).mp ?_).resolve_right hn
  rw [sub_smul, hh.symm]
  module

/-- Żadne E nie rozwiązuje tak zapisanej tożsamości na powłoce n ≥ 2.
Wystarczy porównać podpowłoki s i p. -/
theorem wrong_scale_impossible (k : ℕ) (hk : 0 < k) (e E : ℝ) :
    ¬ CoulombIdentity e E (L5_SO4Shell.L k) (L5_SO4Shell.A k) := by
  intro h
  have hs := wrong_scale_constraint k h ⟨0,by omega⟩
  have hp := wrong_scale_constraint k h ⟨1,by omega⟩
  norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul] at hs hp
  have hn : ((k:ℂ)+1)^2 = 1 := by linear_combination (3*hs - hp) / 2
  have hr : ((k:ℝ)+1)^2 = 1 := by exact_mod_cast hn
  have hp' : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

/-- Suma prosta macierzy powłok. Zachowuje skończony nośnik. -/
def block (T : ∀ k, L5_SO4Shell.Op k) : End ℂ BoundSpace :=
  DirectSum.lmap fun i => Matrix.toLin' (T i)

theorem block_apply (T : ∀ k, L5_SO4Shell.Op k) (v : BoundSpace) (i : ℕ) :
    block T v i = T i *ᵥ v i := rfl

theorem block_commutes (e : ℝ) (T : ∀ k, L5_SO4Shell.Op k) : Commute (pauliH e) (block T) := by
  apply LinearMap.ext
  intro v
  refine DirectSum.ext fun i => ?_
  simp only [mul_apply_eq_comp, block_apply, pauliH, diagonal_apply, Matrix.mulVec_smul]

def action : L5_SO4Lie.so4 →ₗ⁅ℝ⁆ End ℂ BoundSpace where
  toFun X := block (fun k => rep k X)
  map_add' X Y := by
    apply LinearMap.ext
    intro v
    refine DirectSum.ext fun i => ?_
    change rep i (X+Y) *ᵥ v i = rep i X *ᵥ v i + rep i Y *ᵥ v i
    rw [map_add, Matrix.add_mulVec]
  map_smul' c X := by
    apply LinearMap.ext
    intro v
    refine DirectSum.ext fun i => ?_
    change rep i (c • X) *ᵥ v i = c • rep i X *ᵥ v i
    rw [map_smul, Matrix.smul_mulVec]
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro v
    refine DirectSum.ext fun i => ?_
    rw [Ring.lie_def]
    change rep i ⁅X,Y⁆ *ᵥ v i = rep i X *ᵥ (rep i Y *ᵥ v i) - rep i Y *ᵥ (rep i X *ᵥ v i)
    rw [LieHom.map_lie, Ring.lie_def, Matrix.sub_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem symmetry (e : ℝ) (X : L5_SO4Lie.so4) : Commute (pauliH e) (action X) :=
  block_commutes e (fun k => rep k X)

end SeedCore.L5_CoulombCasimir
end

namespace SeedCore.L5_CoulombCasimir

/-! ## Audyt zależności -/

#print axioms dotOp
#print axioms rScale
#print axioms rawR
#print axioms CoulombIdentity
#print axioms scale_squared
#print axioms normalized_again
#print axioms raw_square
#print axioms raw_orthogonal
#print axioms raw_bracket
#print axioms raw_vector
#print axioms coulomb_balance
#print axioms casimir_scalar
#print axioms scalar_level_iff
#print axioms pauli_of_casimir
#print axioms atomic_units
#print axioms rep
#print axioms axis_match
#print axioms rep_apply
#print axioms rep_axes
#print axioms faithful
#print axioms irreducible
#print axioms rep_tensor
#print axioms shell_pauli
#print axioms shell_energy_unique
#print axioms orbital_multiplicities
#print axioms wrong_scale_constraint
#print axioms wrong_scale_impossible
#print axioms block
#print axioms block_apply
#print axioms block_commutes
#print axioms action
#print axioms symmetry

end SeedCore.L5_CoulombCasimir
