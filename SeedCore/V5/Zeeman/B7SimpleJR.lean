import SeedCore.V5.Zeeman.B7Triplet
import SeedCore.V5.Zeeman.B7Curved

/-! A rank-one eigenspace in the actual 8-dimensional JR problem. -/
set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix
open Filter
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_CurvedJRAndLandauG2
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_SpinorLLLAndChiralHF
open SeedCore.L0_SU2Characterization (U matrix_ok)
open Real (sin cos)
namespace SeedCore.V5.B7Triplet


open B7Field

def middle : W := ![(0,1/2),(1/2,0)]
def bell : D := fun _ i => (middle i,middle i)
def odd : D := fun _ i => (middle i,-middle i)

theorem chiral (x : Sites cell) : betaAct (bell x) = bell x := rfl

theorem normalized : pair bell bell = 1 := by
  have he : (Finset.univ : Finset (Sites cell)) = {0} := by
    ext x
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (one_site x 0))
  rw [pair,he,Finset.sum_singleton]
  norm_num [jrInner,bell,middle,diracInner,pairInner,Fin.sum_univ_two,
    show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]]

theorem ext_LR {u v : D} (hL : ∀ x, L u x = L v x) (hR : ∀ x, R u x = R v x) : u = v :=
  funext fun x => funext fun i => Prod.ext (congrFun (hL x) i) (congrFun (hR x) i)

theorem K_middle (t : ℝ) : K t middle = (1 - (cos t:ℂ)) • middle := by
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [middle,K] <;> ring

theorem block (r t : ℝ) :
    op r t bell = M r t • bell + (1 - (cos t:ℂ)) • odd := by
  apply ext_LR
  · intro x
    rw [op_L]
    change K t middle + M r t • middle = M r t • middle + (1 - (cos t:ℂ)) • middle
    rw [K_middle,add_comm]
  · intro x
    rw [op_R]
    change -K t middle + M r t • middle = M r t • middle + (1 - (cos t:ℂ)) • (-middle)
    rw [K_middle,smul_neg,add_comm]

theorem eigen (r : ℝ) : op r 0 bell = bell := by
  simp [block,M]

theorem kernel {x y : W} (h : K 0 x + y = x) (j : -K 0 y + x = y) :
    ∃ c : ℂ, c • middle = x ∧ c • middle = y := by
  have a := congrArg Prod.fst (congrFun h 0)
  have b := congrArg Prod.snd (congrFun h 0)
  have d := congrArg Prod.snd (congrFun h 1)
  have e := congrArg Prod.fst (congrFun j 0)
  have f := congrArg Prod.snd (congrFun j 0)
  have g := congrArg Prod.fst (congrFun j 1)
  have k := congrArg Prod.snd (congrFun j 1)
  simp only [K,Pi.add_apply,Pi.neg_apply,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
    Matrix.cons_val_zero,Matrix.cons_val_one,Real.cos_zero,Complex.ofReal_one,one_mul] at a b d e f g k
  have hx : (x 1).1 = (x 0).2 := by linear_combination (b + g)/2
  have hy : (y 0).2 = (x 0).2 := by linear_combination (b - g)/2
  have hz : (y 1).1 = (x 0).2 := by linear_combination -f
  have hx₀ : (x 0).1 = 0 := by linear_combination e + 2*a
  have hx₁ : (x 1).2 = 0 := by linear_combination k + 2*d
  have hy₀ : (y 0).1 = 0 := by linear_combination a
  have hy₁ : (y 1).2 = 0 := by linear_combination d
  refine ⟨2*(x 0).2,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    apply Prod.ext <;> simp [middle,hx,hy,hz,hx₀,hx₁,hy₀,hy₁] <;> ring

theorem simple (r : ℝ) : SimpleAt (op r 0) 1 bell := by
  refine ⟨normalized,by rw [Complex.ofReal_one,one_smul,eigen],?_⟩
  intro u hu
  rw [Complex.ofReal_one,one_smul] at hu
  have hL := op_L r 0 u 0
  have hR := op_R r 0 u 0
  rw [hu,show M r 0 = 1 by simp [M],one_smul] at hL hR
  obtain ⟨c,hc,hd⟩ := kernel hL.symm hR.symm
  refine ⟨c,ext_LR (fun x => ?_) (fun x => ?_)⟩
  · rw [one_site x 0]
    exact hc
  · rw [one_site x 0]
    exact hd

end SeedCore.V5.B7Triplet
