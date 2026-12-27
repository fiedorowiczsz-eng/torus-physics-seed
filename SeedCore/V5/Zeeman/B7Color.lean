import SeedCore.V5.Zeeman.B7SimpleJR
import SeedCore.V5.Zeeman.B7Shift

/-!
Two probes of one normalized, simple chiral level. The color rotation
stays inside SU(2), changes the hopping cosine to second order and
changes the Wilson mass to first order. The scalar link phase has
zero slope, as predicted by the antiunitary symmetry.
-/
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


open B7Field B7Reversal
open SeedCore.L5_JRCurrent

def Z (v : W) : W := ![((v 0).1,-(v 0).2), (-(v 1).1,(v 1).2)]

theorem delta_K (t : ℝ) (v : W) :
    K t v = K 0 v + (cos t - 1) • Z v := by
  rw [← Complex.coe_smul]
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [K,Z] <;> ring

def spinZ (ψ : D) : D := fun x i => (Z (L ψ x) i,-Z (R ψ x) i)
def swap (ψ : D) : D := fun x => betaAct (ψ x)

theorem split (r t : ℝ) (ψ : D) :
    op r t ψ = op r 0 ψ + (cos t - 1) • spinZ ψ + (r * sin t) • swap ψ := by
  have hm : M r t = 1 + ((r * sin t:ℝ):ℂ) := by rw [M,Complex.ofReal_mul]
  have h₀ : M r 0 = 1 := by simp [M]
  apply ext_LR
  · intro x
    change L (op r t ψ) x =
      L (op r 0 ψ) x + (cos t - 1) • Z (L ψ x) + (r * sin t) • R ψ x
    rw [op_L,op_L,delta_K t,hm,h₀,add_smul,one_smul,Complex.coe_smul]
    abel
  · intro x
    change R (op r t ψ) x =
      R (op r 0 ψ) x + (cos t - 1) • -Z (R ψ x) + (r * sin t) • L ψ x
    rw [op_R,op_R,delta_K t,hm,h₀,add_smul,one_smul,Complex.coe_smul,smul_neg]
    abel

theorem analytic_op (r : ℝ) (ψ : D) : ContDiff ℝ ω (fun t => op r t ψ) := by
  have h : (fun t => op r t ψ) =
      fun t => op r 0 ψ + (cos t - 1) • spinZ ψ + (r * sin t) • swap ψ :=
    funext fun t => split r t ψ
  rw [h]
  fun_prop

theorem slope (r : ℝ) (ψ : D) : HasDerivAt (fun t => op r t ψ) (r • swap ψ) 0 := by
  have ha := ((hasDerivAt_id' (0:ℝ)).cos.sub_const 1).smul_const (spinZ ψ)
  have hb := ((hasDerivAt_id' (0:ℝ)).sin.const_mul r).smul_const (swap ψ)
  have h : (fun t => op r t ψ) =
      fun t => op r 0 ψ + (cos t - 1) • spinZ ψ + (r * sin t) • swap ψ :=
    funext fun t => split r t ψ
  rw [h]
  exact ((ha.const_add (op r 0 ψ)).add hb).congr_deriv (by simp)

theorem color_branch (r : ℝ) :
    ∃ e v, FieldBranch ω (op r) 0 1 bell e v ∧ HasDerivAt e r 0 ∧
      pair bell (deriv (fun t => op r t bell) 0) = (r:ℂ) := by
  have hs := simple r
  have he : pair bell (deriv (fun t => op r t bell) 0) = (r:ℂ) := by
    rw [(slope r bell).deriv,show swap bell = bell from rfl,← Complex.coe_smul,
      ← inner_eq,map_smul,inner_smul_right,inner_eq,normalized,mul_one]
  obtain ⟨e,v,hb,hf,_⟩ := rellich (k := ω) (H := op r) (by decide)
    (fun w => (analytic_op r w).contDiffAt)
    (fun t => jrDiracH_hermitian _ _ _ _ _ (by simp))
    hs.1 hs.2.1 hs.2.2
  rw [he,Complex.ofReal_re] at hf
  exact ⟨e,v,hb,hf,he⟩

theorem scalar_branch (r : ℝ) (d : LinkArray cell) :
    ∃ e v, FieldBranch ω (family (mass r) r 0 (links 0) 0 d) 0 1 bell e v ∧
      (∀ᶠ B in 𝓝 (0:ℝ), e (-B) = e B) ∧ HasDerivAt e 0 0 ∧
      jrNumberCurrent r (links 0) bell = 0 := by
  have hi := fun a x => twist_unit (admissible 0 a x)
  obtain ⟨e,v,hb,hp,hf,_⟩ := analytic_even (mass r) r 0 1 hi 0 (by simp)
    (by simp) d bell (simple r)
  exact ⟨e,v,hb,hp,hf,B7Zeeman.no_local_current (mass r) r 0 1 hi 0
    (by simp) (by simp) bell (simple r)⟩

end SeedCore.V5.B7Triplet
