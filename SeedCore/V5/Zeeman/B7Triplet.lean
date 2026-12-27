import SeedCore.L5_SpinorLLLAndChiralHF
import SeedCore.L0_SU2Characterization

/-!
One periodic cell with three noncommuting SU(2) holonomies. In the first
two directions the sine is 1/2. The third holonomy passes through iσ₃.
The symmetric spin-isospin state in the middle two coordinates is a
simple chiral state. A color perturbation detects the Wilson term even
though the scalar phase perturbation of this same level has zero slope.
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


abbrev cell : Fin 3 → ℕ := fun _ => 1
abbrev W := Fin 2 → SeedPair
abbrev D := DoubletField cell

def cos0 : ℝ := Real.sqrt 3 / 2

def links (t : ℝ) : NonAbelianLinks cell 2 :=
  ![fun _ => U cos0 (Complex.I/2), fun _ => U cos0 (-1/2),
    fun _ => U (-(sin t : ℂ) + Complex.I * cos t) 0]

theorem real_square : (cos0:ℂ)^2 = 3/4 := by
  have he : cos0^2 = 3/4 := by
    rw [cos0,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [← Complex.ofReal_pow,he]
  norm_num

theorem admissible (t : ℝ) (a : Fin 3) (x : Sites cell) : IsSU2Mat (links t a x) := by
  fin_cases a <;> apply matrix_ok <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring_nf <;>
    simp [Complex.I_sq,real_square] <;> ring1

theorem noncommutative (t : ℝ) (x : Sites cell) :
    links t 0 x * links t 1 x ≠ links t 1 x * links t 0 x := by
  intro h
  have hh := congrArg (fun M : Mat2 => M 0 0) h
  simp [links,U,Matrix.mul_apply,Fin.sum_univ_two] at hh
  exact Complex.I_ne_zero (by linear_combination 2 * hh)

theorem one_site (x y : Sites cell) : x = y := Subsingleton.elim _ _

def K (t : ℝ) (v : W) : W := ![
  ((cos t:ℂ) * (v 0).1, (v 1).1 - (cos t:ℂ) * (v 0).2),
  ((v 0).2 - (cos t:ℂ) * (v 1).1, (cos t:ℂ) * (v 1).2)]

set_option maxHeartbeats 1300000 in
theorem kin (t s : ℝ) (v : Sites cell → W) (x : Sites cell) :
    jrWeylKin s (links t) v x = (s:ℂ) • K t (v x) := by
  have hf (a : Fin 3) : after a x = x := one_site _ _
  have hb (a : Fin 3) : before a x = x := one_site _ _
  funext i
  fin_cases i <;> apply Prod.ext <;>
    simp [jrWeylKin,jrCovDiff,Fin.sum_univ_three,Fin.sum_univ_two,isoActPair,pauli,linearStep,
      K,links,U,hf,hb,Matrix.conjTranspose_apply,-Complex.ofReal_cos,
      -Complex.ofReal_sin,show (starRingEnd ℂ) 2 = 2 by
        rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

set_option maxHeartbeats 850000 in
theorem wilson (t : ℝ) (v : Sites cell → W) (x : Sites cell) :
    jrWilsonLap (links t) v x = ((2*(3 - 2*cos0 + sin t):ℝ):ℂ) • v x := by
  have hf (a : Fin 3) : after a x = x := one_site _ _
  have hb (a : Fin 3) : before a x = x := one_site _ _
  funext i
  fin_cases i <;> apply Prod.ext <;>
    simp [jrWilsonLap,Fin.sum_univ_three,Fin.sum_univ_two,isoActPair,
      links,U,hf,hb,Matrix.conjTranspose_apply,-Complex.ofReal_cos,
      -Complex.ofReal_sin,show (starRingEnd ℂ) 2 = 2 by
        rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]] <;> ring

def L (ψ : D) (x : Sites cell) : W := fun i => (ψ x i).1
def R (ψ : D) (x : Sites cell) : W := fun i => (ψ x i).2

def mass (r : ℝ) : ℝ := 1 - r * (3 - 2*cos0)
def M (r t : ℝ) : ℂ := 1 + (r:ℂ)*sin t

def op (r t : ℝ) := jrDiracH (mass r) r 0 (links t) 0

theorem mass_term (r t : ℝ) (v : Sites cell → W) (x : Sites cell) (i : Fin 2) :
    (mass r : ℂ) • v x i + ((r/2:ℝ):ℂ) • jrWilsonLap (links t) v x i = M r t • v x i := by
  rw [wilson,Pi.smul_apply,← mul_smul,← add_smul]
  congr 1
  simp [mass,M]
  ring

theorem op_L (r t : ℝ) (ψ : D) (x : Sites cell) :
    L (op r t ψ) x = K t (L ψ x) + M r t • R ψ x := by
  funext i
  change jrWeylKin 1 (links t) (L ψ) x i + (mass r : ℂ) • R ψ x i +
      ((r/2:ℝ):ℂ) • jrWilsonLap (links t) (R ψ) x i +
      (-((0:ℝ):ℂ)*Complex.I) • isoActPair 0 (R ψ x) i = _
  rw [kin,Complex.ofReal_one,one_smul,add_assoc _ ((mass r:ℂ) • _),mass_term,
    Complex.ofReal_zero,neg_zero,zero_mul,zero_smul,add_zero]
  rfl

theorem op_R (r t : ℝ) (ψ : D) (x : Sites cell) :
    R (op r t ψ) x = -K t (R ψ x) + M r t • L ψ x := by
  funext i
  change jrWeylKin (-1) (links t) (R ψ) x i + (mass r : ℂ) • L ψ x i +
      ((r/2:ℝ):ℂ) • jrWilsonLap (links t) (L ψ) x i +
      (((0:ℝ):ℂ)*Complex.I) • isoActPair 0 (L ψ x) i = _
  rw [kin,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,
    add_assoc _ ((mass r:ℂ) • _),mass_term,Complex.ofReal_zero,zero_mul,zero_smul,add_zero]
  rfl

end SeedCore.V5.B7Triplet
