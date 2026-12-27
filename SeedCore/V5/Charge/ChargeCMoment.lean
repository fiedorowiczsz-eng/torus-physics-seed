import SeedCore.V5.Charge.ChargeCGauss

/-!
# Dlaczego w więzie występuje właśnie ta gęstość

W konwencji SEED forma na włóknie jest 2 Im ⟨V,W⟩. Obserwacja
generująca W = iQX ma zatem różniczkę 2 Im ⟨V,iQX⟩. Dowodzimy
tej własności i jednoznaczności z dokładnością do stałej. Warunek
zerowego tła ustala stałą przez wartość w pustym stanie.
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
open SeedCore.L5_EmbeddedJRMaxwell

def MatterMoment (Q : Internal) (ρ : IsoSpinor → ℝ) : Prop :=
  ∀ {p : ℝ → IsoSpinor} {v : IsoSpinor} {t : ℝ}, HasDerivAt p v t →
    HasDerivAt (fun s => ρ (p s)) (2 * (jrInner v (Complex.I • Q (p t))).im) t

theorem iso_rate {p : ℝ → IsoSpinor} {v : IsoSpinor} {t : ℝ} (h : HasDerivAt p v t) :
    IsoDeriv p v t :=
  fun i => SpinDeriv.iff_vector.mpr (hasDerivAt_pi.mp h i)

theorem charge_moment {Q : Internal} (hh : HermitianCharge Q) :
    MatterMoment Q (chargeDensity Q) := by
  intro p v t hp
  have hq : HasDerivAt (fun s => Q (p s)) (Q v) t :=
    (Q.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp
  have hd := (iso_rate hp).inner (iso_rate hq)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
  change (jrInner v (Q (p t)) + jrInner (p t) (Q v)).re = _
  rw [← hh v (p t), Complex.add_re, Complex.star_def, Complex.conj_re, jrInner_smul,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, two_mul]

theorem charge_at_zero (Q : Internal) : chargeDensity Q 0 = 0 := by
  simp [chargeDensity,jrInner,diracInner,pairInner]

/-- Żadne przesunięcie zależne od stanu nie ma tej samej różniczki. -/
theorem MatterMoment.unique_up_to_constant {Q : Internal} {ρ : IsoSpinor → ℝ}
    (h : MatterMoment Q ρ) (hh : HermitianCharge Q) (X : IsoSpinor) :
    ρ X = chargeDensity Q X + ρ 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => ρ (s • X) - chargeDensity Q (s • X)) 0 t := by
    have hp := (hasDerivAt_id' t).smul_const X
    exact ((h hp).sub (charge_moment hh hp)).congr_deriv (sub_self _)
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simp only [one_smul,zero_smul,charge_at_zero,sub_zero] at he
  linear_combination he

theorem MatterMoment.unique {Q : Internal} {ρ : IsoSpinor → ℝ}
    (h : MatterMoment Q ρ) (hh : HermitianCharge Q) (hz : ρ 0 = 0) : ρ = chargeDensity Q := by
  funext X
  rw [h.unique_up_to_constant hh X, hz, add_zero]

/-- Nawet przy dowolnym doborze funkcji momentu całkowita poprawka do
ładunku jest dokładnie sumą wartości w pustym stanie w każdym węźle. -/
theorem gauss_with_constants {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {Q : Internal}
    {ρ : Sites n → IsoSpinor → ℝ} (h : ∀ x, MatterMoment Q (ρ x)) (hh : HermitianCharge Q)
    {Ψ : DoubletField n} {E : LinkArray n} (hg : ∀ x, divergence E x = ρ x (Ψ x)) :
    (∑ x, chargeDensity Q (Ψ x)) + ∑ x, ρ x 0 = 0 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ x, divergence E x := Finset.sum_congr rfl fun x _ =>
      (MatterMoment.unique_up_to_constant (h x) hh (Ψ x)).symm.trans (hg x).symm
    _ = 0 := divergence_sum E

end SeedCore.V5.ChargeC
