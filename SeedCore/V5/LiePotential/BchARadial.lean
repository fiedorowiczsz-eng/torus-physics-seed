import SeedCore.V5.LiePotential.BchASpectral
import SeedCore.V5.LiePotential.BchAAxes
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Bijekcja podnosząca przesunięcie U ↦ −U

Na każdej półprostej przesuwamy promień o |π/q|. Powstaje różnowartościowe
podniesienie zmiany znaku, także z dowolnym ustalonym kierunkiem dla zera.
Twierdzenie Cantora–Bernsteina z relacją zachowuje równanie projekcji.
To konstrukcja teoriomnogościowa bez warunku ciągłości lub zachowania energii.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open SeedCore.L5_JRCurrent (inFrame)
open SeedCore.V5.B1Restrict (axis axis_self inFrame_diagonal inFrame_alg inFrame_injective)
variable {u : SeedPair} {q r : ℝ}

theorem axis_of_color (A : Color) : ∃ u, normSq u = 1 ∧ ∃ t : ℝ, A = t • fromSeed u := by
  obtain ⟨u,z,h,hcol⟩ := first_column A.val
  have hf := frame_su2 h
  let W := inFrame u A.val
  have h10 : W 1 0 = 0 := by
    calc W 1 0 = z * ((frame u)ᴴ * frame u) 1 0 := by
          rw [show W = (frame u)ᴴ * (A.val * frame u) from Matrix.mul_assoc _ _ _,
            Matrix.mul_apply,Matrix.mul_apply]
          simp only [Fin.sum_univ_two,hcol]
          ring
         _ = 0 := by rw [hf.1]; simp
  have h01 : W 0 1 = 0 := by
    have hh : Wᴴ = W := (inFrame_alg h A.property).1
    rw [← hh,conjTranspose_apply,h10,star_zero]
  let t := axis u A.val
  have hd : W 0 0 = (t : ℂ) ∧ W 1 1 = -(t : ℂ) := inFrame_diagonal h A.property
  refine ⟨u,h,t,?_⟩
  apply Subtype.ext
  apply inFrame_injective h
  have he : inFrame u (t • fromSeed u).val = (t : ℂ) • diag₂ 1 (-1) := by
    rw [Submodule.coe_smul,real_scale]
    change (frame u)ᴴ * ((t : ℂ) • blochHiggs u) * frame u = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, higgs_in_frame h,
      ← Matrix.mul_assoc,hf.1,Matrix.one_mul]
  rw [he]
  change W = _
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [h10,h01,hd.1,hd.2,diag₂]

theorem half_rotation (hu : normSq u = 1) (hq : q ≠ 0) (hr : |r| = |Real.pi / q|) :
    link q (r • fromSeed u) = -1 := by
  rw [link_axis hu]
  rcases abs_eq_abs.mp hr with e | e
  · rw [e,mul_div_cancel₀ _ hq]
    simp [hopfRot]
  rw [e,mul_neg,mul_div_cancel₀ _ hq]
  simp [hopfRot]

theorem outward_axis (hq : q ≠ 0) (A : Color) :
    ∃ (Z : Color) (t : ℝ), 0 ≤ t ∧ A = t • Z ∧ trPair Z.val Z.val = 1 ∧
      link q (|Real.pi / q| • Z) = -1 := by
  obtain ⟨u,h,t,he⟩ := axis_of_color A
  have hu : trPair (fromSeed u).val (fromSeed u).val = 1 := axis_self h
  rcases le_total 0 t with hp | hn
  · exact ⟨fromSeed u,t,hp,he,hu,half_rotation h hq (abs_abs _)⟩
  have hm : (-t) • (-fromSeed u) = t • fromSeed u := by
    exact (neg_smul t (-fromSeed u)).trans
      ((congrArg Neg.neg (smul_neg t (fromSeed u))).trans (neg_neg _))
  refine ⟨-fromSeed u,-t,neg_nonneg.mpr hn,he.trans hm.symm,?_,?_⟩
  · rw [trPair_color, norm_neg, ← trPair_color]
    exact hu
  rw [smul_neg,← neg_smul]
  exact half_rotation h hq (by rw [abs_neg,abs_abs])

theorem outward_injection (hq : q ≠ 0) :
    ∃ F : Color → Color, Function.Injective F ∧ ∀ A, link q (F A) = -link q A := by
  let d := |Real.pi / q|
  have hd : 0 < d := abs_pos.mpr (div_ne_zero Real.pi_pos.ne' hq)
  choose Z t ht ha hu hl using outward_axis hq
  let F : Color → Color := fun A => (t A + d) • Z A
  have hlen (A : Color) : trPair (F A).val (F A).val = (t A + d)^2 := by
    unfold F
    rw [Submodule.coe_smul,trPair_smul_left,trPair_smul,hu,mul_one,sq]
  refine ⟨F,?_,?_⟩
  · intro A B he
    have hs : (t A+d)^2 = (t B+d)^2 := by rw [← hlen,← hlen,he]
    have hpos (C : Color) : 0 < t C + d := add_pos_of_nonneg_of_pos (ht C) hd
    have heq := (sq_eq_sq₀ (hpos A).le (hpos B).le).mp hs
    have hz : Z A = Z B := by
      unfold F at he
      rw [heq,smul_right_inj (hpos B).ne'] at he
      exact he
    exact (ha A).trans ((congrArg₂ (fun r : ℝ => fun K : Color => r • K)
      (add_right_cancel heq) hz).trans (ha B).symm)
  · intro A
    have hc : Commute (t A • Z A).val (d • Z A).val := by
      rw [Submodule.coe_smul,Submodule.coe_smul]
      exact ((Commute.refl _).smul_left _).smul_right _
    unfold F
    rw [add_smul, link_add q hc, show link q (d • Z A) = -1 from hl A, ← ha A,
      Matrix.mul_neg,Matrix.mul_one]

theorem sign_bijection (hq : q ≠ 0) :
    ∃ F : Color ≃ Color, ∀ A, link q (F A) = -link q A := by
  obtain ⟨f,hi,hl⟩ := outward_injection hq
  obtain ⟨g,hg,he⟩ := Function.Embedding.schroeder_bernstein_of_rel hi hi
    (fun X Y => link q Y = -link q X) hl (fun X => by rw [hl,neg_neg])
  exact ⟨Equiv.ofBijective g hg,he⟩

end SeedCore.V5.BchA
