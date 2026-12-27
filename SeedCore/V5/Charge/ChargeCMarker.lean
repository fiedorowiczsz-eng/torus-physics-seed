import SeedCore.V5.Charge.ChargeCOrbitBase

/-!
# Jawne przechowanie spinora i fazy na jednym dublecie bez koloru

Pierwszy kolor to z p, drugi to z razy partner p pomnożony przez
fazę pierwszej niezerowej współrzędnej p. Obydwa kolory mają tę
samą długość i są prostopadłe. Dla p ≠ 0 z ich pary można odczytać
zarówno p, jak i z. Ten zabieg służy wyłącznie włożeniu danych.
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
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.L5_DiracMaxwellTwoSpecies

theorem unit_norm {z : ℂ} (h : star z * z = 1) : ‖z‖ = 1 := by
  have he := congrArg (fun c : ℂ => ‖c‖) h
  simp only [norm_mul,norm_star,norm_one] at he
  nlinarith [norm_nonneg z]

def leadingPhase (p : DiracSpinor) : ℂ :=
  if p = 0 then 1 else leading p / (‖leading p‖ : ℂ)

theorem leadingPhase_unit (p : DiracSpinor) : star (leadingPhase p) * leadingPhase p = 1 := by
  by_cases hp : p = 0
  · simp [leadingPhase,hp]
  have hn := mt (leading_zero p).mp hp
  have he : ‖leadingPhase p‖ = 1 := by
    rw [leadingPhase,ite_eq_right hp,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hn)]
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,he]
  simp

theorem leadingPhase_smul {z : ℂ} (hz : star z * z = 1) {p : DiracSpinor} (hp : p ≠ 0) :
    leadingPhase (z • p) = z * leadingPhase p := by
  have hn : z • p ≠ 0 := smul_ne_zero (right_ne_zero_of_mul_eq_one hz) hp
  rw [leadingPhase,ite_eq_right hn,leadingPhase,ite_eq_right hp,leading_smul,norm_mul,
    unit_norm hz,one_mul,mul_div_assoc]

def tagged (p : DiracSpinor) : IsoSpinor := ![p,leadingPhase p • partner p]

theorem tagged_zero : tagged 0 = 0 := by
  have he : partner 0 = 0 := congrFun packed_zero 1
  funext j
  fin_cases j <;> simp [tagged,he]

theorem tagged_second (p : DiracSpinor) :
    diracDensity (tagged p 1) = diracDensity p ∧ diracInner (tagged p 0) (tagged p 1) = 0 := by
  refine ⟨(unit_spin_density (leadingPhase_unit p) _).trans (partner_density p),?_⟩
  simp [tagged,spin_scale_right,partner_orthogonal]

theorem equal_pair_charge (X : IsoSpinor) (h : diracDensity (X 1) = diracDensity (X 0))
    (ho : diracInner (X 0) (X 1) = 0) : charge X = 0 := by
  apply color_ext
  intro K
  have hz : diracInner (X 1) (X 0) = 0 := by
    have hc : star (diracInner (X 0) (X 1)) = diracInner (X 1) (X 0) := by
      simp only [diracInner,pairInner,star_add,star_mul,star_star]
    rw [← hc,ho,star_zero]
  have ht := traceless K
  rw [trace_fin_two] at ht
  have he : jrInner X (isoActSpinor K.val X) = 0 := by
    simp only [jrInner,Fin.sum_univ_two,actSpinor_apply,
      spin_sum_right,spin_scale_right,ho,hz,mul_zero,zero_add,add_zero,
      diracInner_self,h,← add_mul,ht,zero_mul]
  rw [charge_pair,he]
  simp [trPair]

theorem tagged_charge {z : ℂ} (hz : star z * z = 1) (p : DiracSpinor) :
    charge (z • tagged p) = 0 := by
  apply equal_pair_charge
  · simp only [Pi.smul_apply,unit_spin_density hz,(tagged_second p).1]
    rfl
  · simp only [Pi.smul_apply,spin_scale_left,spin_scale_right,(tagged_second p).2,mul_zero]

theorem tagged_density {z : ℂ} (hz : star z * z = 1) (p : DiracSpinor) :
    jrDensity (z • tagged p) = 2 * diracDensity p := by
  rw [jrDensity,Fin.sum_univ_two]
  simp only [Pi.smul_apply,unit_spin_density hz,(tagged_second p).1,two_mul]
  rfl

theorem tagged_injective {z w : ℂ} (hz : star z * z = 1) (hw : star w * w = 1)
    {p v : DiracSpinor} (he : z • tagged p = w • tagged v) :
    p = v ∧ (p ≠ 0 → z = w) := by
  have h₀ : z • p = w • v := congrFun he 0
  have h₁ : z • (leadingPhase p • partner p) = w • (leadingPhase v • partner v) :=
    congrFun he 1
  have hnz := right_ne_zero_of_mul_eq_one hz
  have hnw := right_ne_zero_of_mul_eq_one hw
  by_cases hp : p = 0
  · rw [hp,smul_zero] at h₀
    exact ⟨hp.trans ((smul_eq_zero_iff_right hnw).mp h₀.symm).symm,fun h => (h hp).elim⟩
  have hv : v ≠ 0 := fun h => (smul_ne_zero hnz hp) (h₀.trans (by rw [h,smul_zero]))
  have hnv : partner v ≠ 0 := fun h => hv ((spin_zero_iff _).mp
    ((partner_density v).symm.trans ((spin_zero_iff _).mpr h)))
  rw [smul_comm z,smul_comm w,← partner_smul,← partner_smul,h₀,partner_smul] at h₁
  rw [partner_smul] at h₁
  have hf := (smul_left_inj (smul_ne_zero hnw hnv)).mp h₁
  have hl := congrArg leadingPhase h₀
  rw [leadingPhase_smul hz hp,leadingPhase_smul hw hv,hf] at hl
  have heq := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (leadingPhase_unit v)) hl
  rw [heq] at h₀
  exact ⟨(smul_right_inj hnw).mp h₀,fun _ => heq⟩

end SeedCore.V5.ChargeC
