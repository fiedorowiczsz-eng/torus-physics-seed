import SeedCore.V5.Hydrogen.B6CoverLie
import SeedCore.V5.Hydrogen.B6HilbertMatrix
import SeedCore.V5.Hydrogen.B6SpinKernel
import SeedCore.V5.Hydrogen.B6SpinStructure
import SeedCore.V5.Hydrogen.B6SpinLieBridge

/-!
One concrete representation on all bound levels. The two ways of passing
to the quotient (one block at a time, or after completing the direct sum)
agree. Faithfulness is detected on the first excited shell.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L5_SO4Lie SeedCore.L5_HydrogenLevels SeedCore.L5_CoulombCasimir
open Matrix
open SeedCore.V5.B6Cover SeedCore.V5.B6Hilbert
open scoped Topology InnerProductSpace

namespace SeedCore.V5.B6Action

theorem center (k : ℕ) : B6Spin.pairRep k minusOne = 1 := B6Spin.pairRep_center k

def blockSO (k : ℕ) : SO4 →* ShellUnitary k :=
  descend (B6Spin.pairRep k) (center k)

theorem block_cover (k : ℕ) (g : Spin4) : blockSO k (cover g) = B6Spin.pairRep k g :=
  descend_cover _ _ _

theorem block_continuous (k : ℕ) : Continuous (blockSO k) :=
  continuous_descend _ _ (B6Spin.continuous_pairRep k)

theorem exp_identical (Y : su2) : expSU2 Y = B6Spin.suExp Y := by
  apply Subtype.ext
  exact expSU2_val Y

theorem block_exp (k : ℕ) (Z : so4) (t : ℝ) :
    (blockSO k (expSO4 (t • Z))).val = NormedSpace.exp (t • B6Spin.shellLie k Z) := by
  rw [blockSO,descend_expSO4,map_smul,exp_identical,exp_identical]
  exact B6Spin.shellLie_exp k Z t

theorem block_by_exp (k : ℕ) (g : Spin4) :
    blockSO k (cover g) = B6Spin.pairRepByExp k g := by
  rw [B6Spin.pairRepByExp_eq,block_cover]

theorem trivial_ground (R : SO4) : blockSO 0 R = 1 := by
  obtain ⟨g,rfl⟩ := cover_surjective R
  rw [block_cover,B6Spin.pairRep_ground]

theorem faithful_shell : Function.Injective (blockSO 1) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro R h
  obtain ⟨g,rfl⟩ := cover_surjective R
  rw [block_cover] at h
  exact (cover_eq_one_iff _).mpr ((B6Spin.pairRep_fundamental_ker_iff g).mp h)

def spin : Spin4 →* (Hilbert ≃ₗᵢ[ℂ] Hilbert) := liftMatrixRep B6Spin.pairRep

def action : SO4 →* (Hilbert ≃ₗᵢ[ℂ] Hilbert) := liftMatrixRep blockSO

theorem square (g : Spin4) : action (cover g) = spin g := by
  apply LinearIsometryEquiv.ext
  intro x
  refine lp.ext (funext fun k => ?_)
  rw [action,spin,liftMatrixRep_apply,liftMatrixRep_apply,block_cover]

theorem spin_center : spin minusOne = 1 := by rw [← square,cover_minusOne,map_one]

theorem descends_unique : ∃! ρ : SO4 →* (Hilbert ≃ₗᵢ[ℂ] Hilbert), ρ.comp cover = spin :=
  (descends_iff _).mpr spin_center

theorem descent_commutes : action = descend spin spin_center := by
  apply MonoidHom.ext
  intro R
  obtain ⟨g,rfl⟩ := cover_surjective R
  rw [square,descend_cover]

theorem on_shell (R : SO4) (x : Hilbert) (k : ℕ) :
    action R x k = WithLp.toLp 2 ((blockSO k R).val *ᵥ (x k).ofLp) := rfl

theorem on_subspace (R : SO4) (v : BoundSpace) :
    action R (includeBound v) = includeBound (block (fun k => (blockSO k R).val) v) :=
  liftMatrixRep_includeBound blockSO R v

theorem on_exp (Z : so4) (t : ℝ) (x : Hilbert) (k : ℕ) :
    action (expSO4 (t • Z)) x k =
    WithLp.toLp 2 (NormedSpace.exp (t • B6Spin.shellLie k Z) *ᵥ (x k).ofLp) := by
  rw [on_shell,block_exp]

theorem faithful : Function.Injective action := by
  intro P Q h
  apply faithful_shell
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : Block 1 := WithLp.toLp 2 (Pi.single j 1)
  let x := lp.single (E := Block) 2 1 v
  have he := congrArg (fun T : Hilbert ≃ₗᵢ[ℂ] Hilbert => T x 1) h
  dsimp only [x] at he
  rw [on_shell,on_shell,lp.single_apply_self] at he
  exact congrArg (fun w : Block 1 => w.ofLp) he

theorem spin_kernel (g : Spin4) : spin g = 1 ↔ g = 1 ∨ g = minusOne := by
  rw [← square,← cover_eq_one_iff,← map_one action,faithful.eq_iff]

theorem commute (e : ℝ) (R : SO4) :
    Commute (pauliH_hilbert e) (action R : Hilbert →L[ℂ] Hilbert) :=
  liftMatrixRep_commute blockSO e R

theorem spin_commute (e : ℝ) (g : Spin4) :
    Commute (pauliH_hilbert e) (spin g : Hilbert →L[ℂ] Hilbert) :=
  liftMatrixRep_commute B6Spin.pairRep e g

theorem strongly_continuous (x : Hilbert) : Continuous fun R => action R x :=
  liftMatrixRep_stronglyContinuous blockSO
    (fun k i j => (continuous_subtypeVal.comp (block_continuous k)).matrix_elem i j) x

theorem spin_continuous (x : Hilbert) : Continuous fun g => spin g x := by
  simp_rw [← square]
  exact (strongly_continuous x).comp continuous_cover

theorem joint : Continuous (fun p : SO4 × Hilbert => action p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs : ContinuousAt (fun q : SO4 × Hilbert => action q.1 p.2) p :=
    ((strongly_continuous p.2).comp continuous_fst).continuousAt
  filter_upwards [Metric.tendsto_nhds.mp hs.tendsto _ (half_pos hε),
    Metric.tendsto_nhds.mp (continuous_snd.continuousAt (x := p)).tendsto _ (half_pos hε)]
    with q h₁ h₂
  exact (dist_triangle _ (action q.1 p.2) _).trans_lt
    ((add_lt_add (((action q.1).isometry.dist_eq q.2 p.2).trans_lt h₂) h₁).trans_eq (add_halves ε))

theorem unitary (R : SO4) (x y : Hilbert) :
    ⟪action R x,action R y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (action R).inner_map_map x y

theorem hilbert_SO4 (e : ℝ) :
    Function.Injective action ∧ (∀ x, Continuous fun R => action R x) ∧
    (∀ g, action (cover g) = spin g) ∧
    (∀ R, Commute (pauliH_hilbert e) (action R : Hilbert →L[ℂ] Hilbert)) ∧
    (∀ (Z : so4) (t : ℝ) (x : Hilbert) (k : ℕ), action (expSO4 (t • Z)) x k =
      WithLp.toLp 2 (NormedSpace.exp (t • B6Spin.shellLie k Z) *ᵥ (x k).ofLp)) :=
  ⟨faithful,strongly_continuous,square,commute e,on_exp⟩

end SeedCore.V5.B6Action
