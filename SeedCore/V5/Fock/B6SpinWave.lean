import SeedCore.V5.Fock.B6Total

/-!
The second factor in the matrix-coefficient realization is a dual.
The fixed antisymmetric matrix J intertwines it with precisely the
second symmetric power used by the Pauli shells of SEED.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin

open SeedCore.L5_HydrogenLevels SeedCore.V5.B6Hilbert
open scoped ENNReal

open scoped Kronecker
open SeedCore.V5.B6Spin (symPower coherent)
variable {k : ℕ}

theorem sym_power_transpose (k : ℕ) (A : Spin 1) :
    (symPower k A)ᵀ = symPower k Aᵀ := by
  apply B6Spin.coherent_ext_matrix
  intro v
  apply B6Spin.coherent_ext
  intro u
  rw [dotProduct_mulVec,vecMul_transpose,B6Spin.symPower_coherent,
    B6Spin.symPower_coherent,B6Spin.coherent_dot,B6Spin.coherent_dot,
    dotProduct_mulVec,vecMul_transpose]

theorem J_dual (k : ℕ) (g : SU2) :
    (rho k g)ᵀ * rho k J = rho k J * (rho k g)ᴴ := by
  have he : g.valᵀ * J.val = J.val * g.valᴴ := by
    rw [B6Spin.suAdjoint,Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,J]
  unfold rho
  rw [B6Spin.spinRep_val,B6Spin.spinRep_val,sym_power_transpose,B6Spin.symPower_adjoint,
    ← B6Spin.symPower_mul, ← B6Spin.symPower_mul,he]

def reshape (k : ℕ) : Block k ≃ₗ[ℂ] Spin k where
  toFun x := .of fun i j => x (i,j)
  invFun A := WithLp.toLp 2 fun r => A r.1 r.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def twist (k : ℕ) : Block k ≃ₗ[ℂ] Spin k where
  toFun x := reshape k x * rho k J
  invFun X := (reshape k).symm (X * (rho k J)ᴴ)
  left_inv x := by dsimp only; rw [Matrix.mul_assoc,rho_unitary',mul_one,LinearEquiv.symm_apply_apply]
  right_inv X := by dsimp only; rw [LinearEquiv.apply_symm_apply,Matrix.mul_assoc,rho_unitary,mul_one]
  map_add' x y := by rw [map_add,add_mul]
  map_smul' c x := by rw [map_smul,Matrix.smul_mul]; rfl

theorem twist_apply (x : Block k) : twist k x = reshape k x * rho k J := rfl

theorem twist_pairing (x y : Block k) :
    trace ((twist k x)ᴴ * twist k y) = inner ℂ x y := by
  rw [twist_apply,twist_apply,conjTranspose_mul,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc,
    rho_unitary',one_mul]
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply,conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [RCLike.inner_apply,mul_comm]; rfl

def rotateBlock (R : B6Cover.SO4) (x : Block k) : Block k :=
  (B6Action.blockSO k R).val.toEuclideanLin x

theorem reshape_action (g h : SU2) (x : Block k) :
    reshape k (rotateBlock (cover (g,h)) x) = rho k g * reshape k x * (rho k h)ᵀ := by
  ext i j
  change ((B6Action.blockSO k (cover (g,h))).val *ᵥ x.ofLp) (i,j) = _
  rw [B6Action.block_cover,B6Spin.pairRep_val]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change rho k g i b * rho k h j a * x (b,a) =
    rho k g i b * x (b,a) * rho k h j a
  ring

theorem twist_action (g h : SU2) (x : Block k) :
    twist k (rotateBlock (cover (g,h)) x) = rho k g * twist k x * (rho k h)ᴴ := by
  rw [twist_apply,reshape_action,Matrix.mul_assoc _ (rho k h)ᵀ,J_dual,
    ← Matrix.mul_assoc,Matrix.mul_assoc (rho k g) (reshape k x),twist_apply]

theorem rotate_wave (g h : SU2) (A : Spin k) :
    wave (rho k g * A * (rho k h)ᴴ) = act (cover (g,h)) (wave A) := by
  funext u
  obtain ⟨v,rfl⟩ := (move g h).surjective u
  have he : act (cover (g,h)) (wave A) (move g h v) = wave A v :=
    congrArg (wave A) ((move g h).left_inv v)
  rw [he,wave,wave,weight_move,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose]
  calc
    _ = trace (rho k h * ((weight k v)ᴴ * ((rho k g)ᴴ * rho k g) * A) * (rho k h)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [rho_unitary,mul_one,trace_mul_cycle,rho_unitary,one_mul]

end SeedCore.V5.B6Sphere
