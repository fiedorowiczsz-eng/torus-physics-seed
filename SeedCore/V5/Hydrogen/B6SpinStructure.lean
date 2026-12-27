import SeedCore.V5.Hydrogen.B6SpinLog
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Reprezentacja wykładnicza, nieprzywiedlność i rozkład diagonalnego SU(2)

Niezmienniczość względem całej grupy pociąga niezmienniczość względem
pochodnych. Wykorzystujemy przy tym domkniętość podprzestrzeni na każdej
skończeniewymiarowej powłoce.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix NormedSpace SeedCore.L5_SO4Spin SeedCore.L5_SO4Shell

/-- Bezpośredni dowód unitarności z antyhermitowskości generatora powłoki. -/
theorem pairLie_exp_unitary (k : ℕ) (p : su2 × su2) :
    exp (pairLie k p) ∈ unitaryGroup (Index k) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    (pairLie_skew_trace k p).1, ← Matrix.exp_add_of_commute _ _
      (Commute.refl (pairLie k p)).neg_left, neg_add_cancel, exp_zero]

/-- Ta sama reprezentacja zdefiniowana bezpośrednio przez eksponentę.
Multiplikatywność wynika z globalnej tożsamości z potęgą symetryczną. -/
def pairRepByExp (k : ℕ) :
    (SU2 × SU2) →* ↥(unitaryGroup (SeedCore.L5_HydrogenLevels.PairIndex k) ℂ) where
  toFun p := ⟨exp (pairLie k (pairLog p)), pairLie_exp_unitary k (pairLog p)⟩
  map_one' := by
    apply Subtype.ext
    change exp (pairLie k (pairLog 1)) = (1 : Op k)
    rw [← pairRep_eq_exp, map_one]
    rfl
  map_mul' p q := by
    apply Subtype.ext
    change exp (pairLie k (pairLog (p*q))) =
      exp (pairLie k (pairLog p)) * exp (pairLie k (pairLog q))
    rw [← pairRep_eq_exp, ← pairRep_eq_exp, ← pairRep_eq_exp, map_mul]
    rfl

theorem pairRepByExp_eq (k : ℕ) : pairRepByExp k = pairRep k := by
  apply MonoidHom.ext
  intro p
  exact Subtype.ext (pairRep_eq_exp k p).symm

/-- Ciągłość nie wymaga ciągłego wyboru logarytmu. -/
theorem continuous_pairRepByExp (k : ℕ) : Continuous (pairRepByExp k) := by
  rw [pairRepByExp_eq]
  exact continuous_pairRep k

open scoped Matrix.Norms.Operator

/-- Niezmienniczość względem pochodnej wzdłuż krzywej macierzy. -/
theorem invariant_deriv {ι : Type} [Fintype ι] (W : Submodule ℂ (ι → ℂ))
    {M : ℝ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ} (d : HasDerivAt M B 0)
    (v : ι → ℂ) (h : ∀ t, M t *ᵥ v ∈ W) : B *ᵥ v ∈ W := by
  have hd := hasDerivAt_mulVec d (hasDerivAt_const (0 : ℝ) v)
  rw [mulVec_zero, add_zero] at hd
  refine W.isClosed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [slope_def_module]
  exact W.smul_of_tower_mem _ (W.sub_mem (h t) (h 0))

/-- Nieprzywiedlność pojedynczego spinu jako reprezentacji grupy SU(2). -/
theorem spinRep_irreducible (k : ℕ) (W : Submodule ℂ (Fin (k+1) → ℂ))
    (h : ∀ g v, v ∈ W → (spinRep k g).val *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  apply spin_irreducible k W
  intro a v hv
  have hd := invariant_deriv W (spinRep_deriv k (axis a)) v (fun _ => h _ v hv)
  have he := W.smul_mem Complex.I hd
  rwa [spinLie_axis, Matrix.smul_mulVec, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul] at he

/-- Nieprzywiedlność powłoki dla pełnej grupy iloczynowej. -/
theorem pairRep_irreducible (k : ℕ) (W : Submodule ℂ (State k))
    (h : ∀ p v, v ∈ W → (pairRep k p).val *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  apply pairLie_irreducible k W
  intro p v hv
  exact invariant_deriv W (pairRep_deriv k p) v (fun _ => h _ v hv)

/-- W bazie Clebscha–Gordana rzeczywiste działanie diagonalnej grupy
rozkłada się na bloki o spinach całkowitych od zera do k. -/
theorem pairRep_diagonal_blocks (k : ℕ) (g : SU2) :
    angularChange k (pairRep k (g,g)).val =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => (spinRep (2*ℓ.val) g).val) := by
  obtain ⟨X,rfl⟩ := suExp_surjective g
  change angularChange k (pairRep k (pairExp (X,X))).val = _
  rw [pairRep_exp, angularChange_exp, diagonalLie_blocks, exp_blockDiagonal']
  congr 1
  funext ℓ
  rw [spinRep_exp]
  exact Pi.coe_exp (𝔸 := fun i : Fin (k+1) => Spin (2*i.val))
    (fun i : Fin (k+1) => spinLie (2*i.val) X) ℓ

end SeedCore.V5.B6Spin
end
