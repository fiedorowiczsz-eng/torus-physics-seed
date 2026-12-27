import SeedCore.V5.Charge.ChargeCClifford
import SeedCore.V5.Charge.ChargeCPolar

/-!
# Jawny hermitowski świadek przy dwóch brakujących macierzach

Macierze gamma są hermitowskie dla iloczynu Diraca z SEED. Iloczyn
dwóch różnych, pomnożony przez i, ma kwadrat I, komutuje z trzema
pozostałymi i antykomutuje z pierwszą. Nie może być skalarem.
Przeniesienie na torus zachowuje hermitowskość.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix

def SpinHermitian (F : SpinEnd) : Prop :=
  ∀ p v, diracInner (F p) v = diracInner p (F v)

def SpinScalar (F : SpinEnd) : Prop := ∃ c : ℂ, ∀ p, F p = c • p

theorem spin_conjugate (p v : DiracSpinor) : star (diracInner p v) = diracInner v p := by
  simp only [diracInner,star_add,pairInner_conj]

theorem alpha_self (a : Fin 3) : SpinHermitian (alphaEnd a) := by
  intro p v
  change diracInner (alphaSpin a p) v = diracInner p (alphaSpin a v)
  simp only [diracInner,alphaSpin,← neg_one_smul ℂ (pauli a _),pairInner_smul_left,
    pairInner_smul_right,pauli_hermitian,star_neg,star_one]

theorem gamma_self (i : Fin 5) : SpinHermitian (gamma i) := by
  fin_cases i
  · exact alpha_self 0
  · exact alpha_self 1
  · exact alpha_self 2
  · intro p v
    exact (spin_conjugate v (betaSpin p)).symm.trans (betaSpin_hermitian v p)
  · intro p v
    exact (spin_conjugate v (axial p)).symm.trans (axial_hermitian v p)

theorem SpinHermitian.flipped {F : SpinEnd} (h : SpinHermitian F) (a : Fin 3) :
    SpinHermitian (spinFlip a F) := by
  intro p v
  change diracInner (alphaEnd a (F (alphaEnd a p))) v =
    diracInner p (alphaEnd a (F (alphaEnd a v)))
  rw [alpha_self a,h,alpha_self a]

theorem SpinHermitian.iterated {F : SpinEnd} (h : SpinHermitian F) (a : Fin 3)
    (k : ℕ) : SpinHermitian ((spinFlip a)^[k] F) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.flipped a

theorem SpinHermitian.extension {F : SpinEnd} (h : SpinHermitian F)
    {n : Fin 3 → ℕ} (x : Sites n) : HermitianCharge (spinExtension F x) := by
  let L := latticeSpin x F
  have he : SpinHermitian L := ((h.iterated _ _).iterated _ _).iterated _ _
  unfold SpinHermitian at he
  intro X Z
  change star (jrInner X (onSpin L Z)) = jrInner Z (onSpin L X)
  simp only [jrInner,onSpin,star_sum,spin_conjugate,he]

def missingPair (i j : Fin 5) : SpinEnd := Complex.I • (gamma i).comp (gamma j)

theorem missing_apply (i j : Fin 5) (p : DiracSpinor) :
    missingPair i j p = Complex.I • gamma i (gamma j p) := rfl

variable {i j k : Fin 5}

theorem missing_hermitian (h : i ≠ j) : SpinHermitian (missingPair i j) := by
  intro p v
  rw [missing_apply,missing_apply,spin_scale_left,spin_scale_right,
    gamma_self,gamma_self,gamma_anti h v,← neg_one_smul ℂ (gamma j _),spin_scale_right,
    Complex.star_def,Complex.conj_I]
  ring

theorem missing_twice (h : i ≠ j) (p : DiracSpinor) : missingPair i j (missingPair i j p) = p := by
  rw [missing_apply,missing_apply,map_smul,map_smul,gamma_anti h.symm (gamma j p),
    gamma_twice,map_neg,gamma_twice,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

theorem missing_commutes (hi : k ≠ i) (hj : k ≠ j) :
    SpinCommutes (gamma k) (missingPair i j) := by
  intro p
  rw [missing_apply,missing_apply,map_smul,gamma_anti hi (gamma j p),gamma_anti hj p,
    map_neg,neg_neg]

theorem missing_not_scalar (h : i ≠ j) : ¬ SpinScalar (missingPair i j) := by
  rintro ⟨c,hc⟩
  let p : DiracSpinor := ((1,0),0)
  have he : missingPair i j (gamma i p) = gamma i (missingPair i j p) := by
    rw [hc,hc,map_smul]
  rw [missing_apply,missing_apply,map_smul,gamma_anti h.symm p,map_neg,
    gamma_twice,smul_right_inj Complex.I_ne_zero] at he
  have hz : gamma j p = 0 := by
    apply (smul_eq_zero_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)).mp
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact he
  have hn := gamma_twice j p
  rw [hz,map_zero] at hn
  exact zero_ne_one (congrArg (fun v : DiracSpinor => v.1.1) hn)

end SeedCore.V5.ChargeC
