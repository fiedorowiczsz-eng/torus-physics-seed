import SeedCore.L5_SpinorLLLAndChiralHF
import SeedCore.L5_JRCurrent

/-!
Scalar probe of the full JR doublet. A link profile D includes the
external charge and orientation. Neither flatness nor an Abelian form
of the background is used in the Wilson formula.
-/
set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix
open Filter SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_CurvedJRAndLandauG2
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)

open SeedCore.L5_SpinorLLLAndChiralHF
open SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
namespace SeedCore.V5.B7Zeeman
variable {n : Fin 3 → ℕ}

theorem inner_add (X Y Z : DiracSpinor) :
    diracInner X (Y+Z) = diracInner X Y + diracInner X Z := by
  simp only [diracInner,Prod.fst_add,Prod.snd_add,pairInner_add_right]
  ring

theorem inner_smul (c : ℂ) (X Y : DiracSpinor) :
    diracInner X (c • Y) = c * diracInner X Y := by
  simp only [diracInner,Prod.smul_fst,Prod.smul_snd,pairInner_smul_right,mul_add]

theorem hop_chiral {σ : ℝ} (hσ : σ^2 = 1) (X Y : DiracSpinor)
    (hx : X.2 = (σ:ℂ) • X.1) (hy : Y.2 = (σ:ℂ) • Y.1) (r : ℝ) (a : Fin 3) :
    diracInner X (hop r 1 a Y) = -(r : ℂ) * σ * diracInner X Y := by
  have he : (σ:ℂ)^2 = 1 := by exact_mod_cast hσ
  simp only [diracInner,hop,hx,hy,pauli_smul,pairInner_sub_right,
    pairInner_smul_right,pairInner_smul_left,Complex.ofReal_one,Complex.star_def,Complex.conj_ofReal]
  linear_combination ((r : ℂ) * σ * pairInner X.1 Y.1 +
    Complex.I * pairInner X.1 (pauli a Y.1)) * he

theorem bond_chiral {σ : ℝ} (hσ : σ^2 = 1) (X Y : IsoSpinor)
    (hx : betaAct X = (σ:ℂ) • X) (hy : betaAct Y = (σ:ℂ) • Y) (r : ℝ) (a : Fin 3) (M : Mat2) :
    jrBond r a M X Y = -(r:ℂ) * σ * jrInner X (isoActSpinor M Y) := by
  rw [jrBond,jrInner,jrInner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : Fin 2) := hop_chiral hσ (X i) (Y j)
    (congrArg Prod.fst (congrFun hx i)) (congrArg Prod.fst (congrFun hy j)) r a
  simp only [actSpinor_apply,onSpin,inner_add,inner_smul,h]
  ring

def signState (σ : ℝ) (u : DoubletField n) :=
  ∀ x, betaAct (u x) = (σ:ℂ) • u x

variable [∀ a, NeZero (n a)]

def orbital (U : NonAbelianLinks n 2) (u : DoubletField n) : LinkArray n :=
  fun a x => (jrInner (u x) (isoActSpinor (U a x) (u (after a x)))).im

def dotLinks (D J : LinkArray n) : ℝ := ∑ a, ∑ x, D a x * J a x

theorem current_chiral {σ : ℝ} (hσ : σ^2 = 1) {u : DoubletField n}
    (hu : signState σ u) (r : ℝ) (U : NonAbelianLinks n 2) (a : Fin 3) (x : Sites n) :
    jrNumberCurrent r U u a x = r * σ * orbital U u a x := by
  rw [jrNumber_eval,bondAt,bond_chiral hσ _ _ (hu x) (hu (after a x))]
  simp [orbital,Complex.mul_im]

theorem slope_chiral {σ : ℝ} (hσ : σ^2 = 1) {u : DoubletField n}
    (hu : signState σ u) (r : ℝ) (U : NonAbelianLinks n 2) (D : LinkArray n) :
    dotLinks D (jrNumberCurrent r U u) = r * σ * dotLinks D (orbital U u) := by
  simp only [dotLinks,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [current_chiral hσ hu]
  ring

theorem current_iff {σ : ℝ} (hσ : σ^2 = 1) {u : DoubletField n}
    (hu : signState σ u) (r : ℝ) (U : NonAbelianLinks n 2) (D : LinkArray n) :
    dotLinks D (jrNumberCurrent r U u) ≠ 0 ↔
      r ≠ 0 ∧ dotLinks D (orbital U u) ≠ 0 := by
  have hn : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  rw [slope_chiral hσ hu]
  simp [hn]

theorem current_bound {σ : ℝ} (hσ : σ^2 = 1) {u : DoubletField n}
    (hu : signState σ u) (r : ℝ) (U : NonAbelianLinks n 2) (D : LinkArray n) :
    |dotLinks D (jrNumberCurrent r U u)| = |r| * |dotLinks D (orbital U u)| := by
  have hh : |σ| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,hσ,one_pow]
  rw [slope_chiral hσ hu,abs_mul,abs_mul,hh,mul_one]

end SeedCore.V5.B7Zeeman
