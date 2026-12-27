import SeedCore.V5.LiePotential.BchAExp
import SeedCore.V5.YangMills.B1RestrictRigidity

/-!
# Oś Hopfa i obroty wokół dwóch różnych osi

Identyfikacja z eksponentą Mathlib odbywa się w bazie własnej Hᵤ.
Dwie jawne osie mają współrzędne wymierne, bez przybliżeń numerycznych.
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

open SeedCore.L5_JRCurrent (turn turn_hopf)
open SeedCore.V5.B1Restrict (algebra_centralizer axis)
variable {u : SeedPair}

theorem diagonal_exp (t : ℝ) :
    NormedSpace.exp (((t : ℂ) * Complex.I) • diag₂ 1 (-1)) =
      diag₂ (fourierPhase t) (star (fourierPhase t)) := by
  let v : Fin 2 → ℂ := ![(t : ℂ) * Complex.I, -(t : ℂ) * Complex.I]
  have he : ((t : ℂ) * Complex.I) • diag₂ 1 (-1) = diagonal v := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [v, diag₂]
  rw [he, Matrix.exp_diagonal, Pi.exp_def, ← phase_neg]
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [v, diag₂, fourierPhase, Complex.exp_eq_exp_ℂ]

theorem exp_hopf (hu : normSq u = 1) (t : ℝ) :
    NormedSpace.exp (((t : ℂ) * Complex.I) • blochHiggs u) = hopfRot t u := by
  let g : Mat2ˣ := ⟨frame u, (frame u)ᴴ, (frame_su2 hu).2.1, (frame_su2 hu).1⟩
  have he : (g : Mat2) * (((t : ℂ) * Complex.I) • diag₂ 1 (-1)) * (↑g⁻¹ : Mat2) =
      ((t : ℂ) * Complex.I) • blochHiggs u := by
    change frame u * _ * (frame u)ᴴ = _
    rw [Matrix.mul_smul, ← higgs_in_frame hu, Matrix.smul_mul, Matrix.mul_assoc,
      (frame_su2 hu).2.1, Matrix.mul_one]
  rw [← he, Matrix.exp_units_conj, diagonal_exp, hopf_conjugate hu]
  rfl

theorem link_axis (hu : normSq u = 1) (q t : ℝ) :
    link q (t • fromSeed u) = hopfRot (q * t) u := by
  rw [link, Submodule.coe_smul, real_scale, smul_smul, mul_right_comm,
    ← Complex.ofReal_mul]
  exact exp_hopf hu _

theorem commute_hopf_iff (hu : normSq u = 1) {t : ℝ} (ht : Real.sin t ≠ 0)
    (M : Mat2) : Commute M (hopfRot t u) ↔ Commute M (blochHiggs u) := by
  have hc := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  rw [← turn_hopf hu, turn]
  change M * _ = _ * M ↔ M * blochHiggs u = blochHiggs u * M
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    add_right_inj, smul_right_inj hc]

/-- Całe włókno logarytmów poza centrum leży na jednej prostej. -/
theorem logarithm_on_axis (hu : normSq u = 1) {q t : ℝ} (ht : Real.sin t ≠ 0)
    {A : Color} (he : link q A = hopfRot t u) :
    A = (axis u A.val) • fromSeed u := by
  have h := self_commutes_link q A
  rw [he, commute_hopf_iff hu ht] at h
  apply Subtype.ext
  rw [Submodule.coe_smul, real_scale]
  exact (algebra_centralizer hu A.property).mp h

def north : SeedPair := (1, 0)
def tilt : SeedPair := (3 / 5, 4 / 5)

theorem north_unit : normSq north = 1 := by norm_num [normSq, north]

theorem tilt_unit : normSq tilt = 1 := by
  norm_num [normSq, tilt, norm_div]

theorem axes_noncommute : ¬ Commute (blochHiggs north) (blochHiggs tilt) := by
  intro hc
  have he := congrFun (congrFun hc.eq 0) 1
  norm_num [blochHiggs_explicit, north, tilt, Matrix.mul_apply, Fin.sum_univ_two] at he

theorem rotations_noncommute {s t : ℝ} (hs : Real.sin s ≠ 0) (ht : Real.sin t ≠ 0) :
    ¬ Commute (hopfRot s north) (hopfRot t tilt) := by
  intro h
  exact axes_noncommute ((commute_hopf_iff north_unit hs _).mp
    ((commute_hopf_iff tilt_unit ht _).mp h).symm).symm

theorem common_axis_zero {A : Color}
    (hn : Commute A.val (blochHiggs north)) (ht : Commute A.val (blochHiggs tilt)) :
    A = 0 := by
  have he := (algebra_centralizer north_unit A.property).mp hn
  by_cases hz : (axis north A.val : ℂ) = 0
  · apply Subtype.ext
    rw [he, hz, zero_smul]
    rfl
  · have hc := ht.eq
    rw [he, Matrix.smul_mul, Matrix.mul_smul, smul_right_inj hz] at hc
    exact (axes_noncommute hc).elim

end SeedCore.V5.BchA
