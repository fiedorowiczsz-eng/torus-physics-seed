import SeedCore.V5.LiePotential.BchARadial
import SeedCore.V5.LiePotential.BchAAxial

/-!
# Wymierne kierunki w bazie Pauliego

Współrzędne są jawne. Wybór ziarna nad jednostkowym wektorem nie wpływa
na żadną macierz i nie wymaga przybliżania pierwiastków.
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

namespace Mirror

def pauli (x y z : ℝ) : Mat2 :=
  !![(z : ℂ), (x : ℂ) - (y : ℂ) * Complex.I;
    (x : ℂ) + (y : ℂ) * Complex.I, -(z : ℂ)]

def generator (x y z : ℝ) : Color :=
  ⟨pauli x y z, by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [pauli,sub_eq_add_neg],
    by simp [pauli,Matrix.trace_fin_two]⟩

theorem length_coordinates (x y z : ℝ) :
    trPair (pauli x y z) (pauli x y z) = x^2 + y^2 + z^2 := by
  simp [trPair,pauli,Matrix.trace_fin_two]
  ring

theorem antipode {u : SeedPair} (hu : normSq u = 1) :
    ∃ v, normSq v = 1 ∧ fromSeed v = -fromSeed u := by
  refine ⟨(-star u.2,star u.1),?_,?_⟩
  · simpa [normSq,add_comm] using hu
  · apply Subtype.ext
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [fromSeed,blochHiggs_explicit] <;> ring

theorem direction (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    ∃ u, normSq u = 1 ∧ blochHiggs u = pauli x y z := by
  obtain ⟨u,hu,t,he⟩ := axis_of_color (generator x y z)
  have ht : trPair (generator x y z).val (generator x y z).val = 1 :=
    (length_coordinates x y z).trans h
  rw [he,axial_length hu] at ht
  rcases sq_eq_one_iff.mp ht with hp | hm
  · rw [hp,one_smul] at he
    exact ⟨u,hu,congrArg Subtype.val he.symm⟩
  · obtain ⟨v,hv,hv'⟩ := antipode hu
    rw [hm,neg_smul (1 : ℝ) (fromSeed u),one_smul,← hv'] at he
    exact ⟨v,hv,congrArg Subtype.val he.symm⟩

def X := (direction 1 0 0 (by norm_num)).choose
def Y := (direction 0 1 0 (by norm_num)).choose
def C := (direction (2/3) (2/3) (-1/3) (by norm_num)).choose
def D := (direction (2/3) (-1/3) (2/3) (by norm_num)).choose

theorem X_spec : normSq X = 1 ∧ blochHiggs X = pauli 1 0 0 :=
  (direction 1 0 0 (by norm_num)).choose_spec

theorem Y_spec : normSq Y = 1 ∧ blochHiggs Y = pauli 0 1 0 :=
  (direction 0 1 0 (by norm_num)).choose_spec

theorem C_spec : normSq C = 1 ∧ blochHiggs C = pauli (2/3) (2/3) (-1/3) :=
  (direction (2/3) (2/3) (-1/3) (by norm_num)).choose_spec

theorem D_spec : normSq D = 1 ∧ blochHiggs D = pauli (2/3) (-1/3) (2/3) :=
  (direction (2/3) (-1/3) (2/3) (by norm_num)).choose_spec

end Mirror

end SeedCore.V5.BchA
