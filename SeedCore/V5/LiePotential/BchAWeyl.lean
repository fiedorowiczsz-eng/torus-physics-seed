import SeedCore.V5.LiePotential.BchAReflection
import SeedCore.V5.LiePotential.BchAOrientation

/-!
# Realizacja drugiej składowej normalizatora

W bazie własnej osi używamy macierzy zamieniającej obie proste własne.
Jej kwadrat to −I. Odbicie działa na rzeczywistym potencjale jako
negacja i zachowuje energię, choć zmienia zwrot strumienia.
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

open SeedCore.V5.B1Restrict (axis_self)
variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

def weylMatrix (u : SeedPair) : Mat2 := frame u * frame (0,1) * (frame u)ᴴ

theorem weyl_su2 (hu : normSq u = 1) : IsSU2Mat (weylMatrix u) :=
  su2_mul (su2_mul (frame_su2 hu) (frame_su2 (by simp [normSq] : normSq (0,1) = 1)))
    (su2_dagger (frame_su2 hu))

theorem weyl_square (hu : normSq u = 1) : weylMatrix u * weylMatrix u = -1 := by
  have he : frame (0,1) * frame (0,1) = -1 := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [frame,SeedCore.L0_SU2Characterization.U,Matrix.mul_apply,Fin.sum_univ_two]
  rw [weylMatrix,frame_conjugate_mul hu,he]
  simp [(frame_su2 hu).2.1]

theorem weyl_reverse (hu : normSq u = 1) :
    weylMatrix u * blochHiggs u * (weylMatrix u)ᴴ = -blochHiggs u := by
  have hd : frame (0,1) * diag₂ 1 (-1) * (frame (0,1))ᴴ = -diag₂ 1 (-1) := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [frame,SeedCore.L0_SU2Characterization.U,diag₂,Matrix.mul_apply,Fin.sum_univ_two]
  have he : frame u * diag₂ 1 (-1) * (frame u)ᴴ = blochHiggs u := by
    rw [← higgs_in_frame hu,Matrix.mul_assoc,(frame_su2 hu).2.1,Matrix.mul_one]
  have ht : (weylMatrix u)ᴴ = frame u * (frame (0,1))ᴴ * (frame u)ᴴ := by
    rw [weylMatrix,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [ht,weylMatrix,← he,frame_conjugate_mul hu,frame_conjugate_mul hu,hd,
    Matrix.mul_neg,Matrix.neg_mul]

def weylGauge (hu : normSq u = 1) : Gauge n :=
  ⟨fun _ => weylMatrix u,fun _ => weyl_su2 hu⟩

theorem weyl_sign (hu : normSq u = 1) :
    AxisSign u (weylGauge (n := n) hu) (-1) := by
  intro x
  rw [neg_one_smul ℝ (fromSeed u)]
  exact Subtype.ext (weyl_reverse hu)

theorem weyl_not_plus (hu : normSq u = 1) [∀ i, NeZero (n i)] :
    ¬ AxisSign u (weylGauge (n := n) hu) 1 := by
  intro h
  have he := (weyl_sign hu (0 : Sites n)).symm.trans (h 0)
  have hp := congrArg (fun X : Color => trPair X.val (fromSeed u).val) he
  have ht : trPair (fromSeed u).val (fromSeed u).val = 1 := axis_self hu
  simp only [Submodule.coe_smul,trPair_smul_left,ht] at hp
  norm_num at hp

variable [∀ i, NeZero (n i)]

theorem weyl_lift (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    Lifts q (weylGauge hu) (axialField u A) (axialField u (-A)) ∧
      flux (-A) = -flux A ∧ energy (axialField u (-A)) = energy (axialField u A) := by
  rw [show -A = (-1 : ℝ) • A from (neg_one_smul ℝ A).symm]
  refine ⟨global_signed (weyl_sign hu) q A,?_,?_⟩
  · funext i j x
    rw [SeedCore.V5.B1Restrict.flux_scale]
    simp
  · rw [energy_axis hu,energy_axis hu,SeedCore.V5.B1Restrict.magnetic_energy_scale]
    ring

theorem weyl_changes_flux (hu : normSq u = 1) (hq : q ≠ 0) {b : Fin 3} (hb : 1 < n b) :
    ¬ ∀ A : LinkArray n, ∃ B, Lifts q (weylGauge hu) (axialField u A) (axialField u B) ∧
      flux B = flux A := by
  rw [oriented_iff hu hq hb,← axis_plus_iff hu hq]
  exact weyl_not_plus hu

end SeedCore.V5.BchA
