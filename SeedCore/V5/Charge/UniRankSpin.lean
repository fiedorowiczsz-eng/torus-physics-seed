import SeedCore.V5.Unification.UniFlavour
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

/-! A rank obstruction for pointwise, complex-linear, forward and
backward hopping intertwiners. No assertion about nonlinear or spatially
nonlocal reductions follows from this argument. -/

def poleUp : DiracSpinor := (pole,0)

def pauliV (a : Fin 3) (p : DiracSpinor) : DiracSpinor :=
  (pauli a p.1,-pauli a p.2)

theorem hop_antisymmetric (r : ℝ) (a : Fin 3) (p : DiracSpinor) :
    hop r 1 a p - hop r (-1) a p = (-2 * Complex.I) • pauliV a p := by
  apply Prod.ext <;> simp only [hop,pauliV,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,Complex.ofReal_one,Complex.ofReal_neg] <;> module

theorem intertwines_velocity (T : DiracSpinor →ₗ[ℂ] DiracSpinor) (r : ℝ)
    (ht : ∀ a s p, T (hop r s a p) = hop r s a (T p)) (a : Fin 3) (p : DiracSpinor) :
    T (pauliV a p) = pauliV a (T p) := by
  have he := congrArg T (hop_antisymmetric r a p)
  rw [map_sub,ht,ht,hop_antisymmetric,map_smul] at he
  exact smul_right_injective (DiracSpinor) (show -2 * Complex.I ≠ 0 by simp) he.symm

theorem velocity_pair (p : DiracSpinor) :
    pauliV 0 (pauliV 1 p) =
      ((Complex.I * p.1.1,-Complex.I * p.1.2),(Complex.I * p.2.1,-Complex.I * p.2.2)) := by
  simp [pauliV,pauli,linearStep]

theorem pole_velocity (T : DiracSpinor →ₗ[ℂ] DiracSpinor) (r : ℝ)
    (ht : ∀ a s p, T (hop r s a p) = hop r s a (T p)) :
    T poleUp = (((T poleUp).1.1,0),(0,0)) := by
  have ha : pauliV 2 poleUp = poleUp := by simp [pauliV,poleUp,pole,pauli,linearStep]
  have hb : pauliV 0 (pauliV 1 poleUp) = Complex.I • poleUp := by
    simp [velocity_pair,poleUp,pole]
  have h := intertwines_velocity T r ht
  have hx := congrArg T ha
  have hy := congrArg T hb
  rw [h] at hx
  rw [h,h,velocity_pair,map_smul] at hy
  have hp := congrArg (fun z : DiracSpinor => z.1.2) hx
  have hq := congrArg (fun z : DiracSpinor => z.2.1) hx
  have hr := congrArg (fun z : DiracSpinor => z.2.2) hy
  simp [pauliV,pauli,linearStep] at hp hq hr
  have u : (T poleUp).1.2 = 0 := by linear_combination -(1 / 2 : ℂ) * hp
  have v : (T poleUp).2.1 = 0 := by linear_combination -(1 / 2 : ℂ) * hq
  have w : (T poleUp).2.2 = 0 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [mul_zero]
    linear_combination -(1 / 2 : ℂ) * hr
  exact Prod.ext (Prod.ext rfl u) (Prod.ext v w)

def polarized (u : SeedPair) : IsoSpinor :=
  ![ ((u.1,0),(0,0)), ((u.2,0),(0,0)) ]

theorem polarized_eigen (u : SeedPair) :
    isoActSpinor (fromSeed u).val (polarized u) = (normSq u : ℂ) • polarized u := by
  have h := blochHiggs_eigen_seed u
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  simp only [spinorAct,linearStep,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at ha hb
  funext i
  fin_cases i <;> simp [isoActSpinor,isoActPair,Fin.sum_univ_two,fromSeed,polarized,ha,hb]

theorem polarized_density (u : SeedPair) : jrDensity (polarized u) = normSq u := by
  simp [polarized,jrDensity,diracDensity,normSq,Fin.sum_univ_two]

theorem polarized_charge (u : SeedPair) :
    trPair (charge (polarized u)).val (fromSeed u).val = -(normSq u ^ 2) := by
  rw [charge_pair,polarized_eigen,jrInner_smul,jrInner_self,polarized_density]
  simp [sq]

theorem polarized_rigidity (u : SeedPair) (h : charge (polarized u) = 0) : polarized u = 0 := by
  have he := polarized_charge u
  rw [h] at he
  have hh : normSq u = 0 := by
    simp [trPair] at he
    exact he
  have hc : u.1 = 0 ∧ u.2 = 0 := by
    simpa [normSq, add_eq_zero_iff_of_nonneg (sq_nonneg ‖u.1‖) (sq_nonneg ‖u.2‖)] using hh
  funext i
  fin_cases i <;> simp [polarized,hc]

end SeedCore.V5.Product
