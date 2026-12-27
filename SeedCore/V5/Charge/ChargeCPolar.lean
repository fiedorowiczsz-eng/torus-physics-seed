import SeedCore.V5.Charge.ChargeCCanonical
import SeedCore.V5.YangMills.B1YMCoupling

/-!
# Jeden czysty dublet nie pomieści całego liniowego sektora bez koloru

Znikanie ładunku koloru oznacza równość długości dwóch spinorów
i ich ortogonalność. Dla obrazu liniowego całej przestrzeni Diraca
polaryzacja zespolona wymusza ortogonalność także między obrazami
różnych wektorów. Stąd niemożliwość injekcji przy zerowym kolorze.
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
open SeedCore.L5_EmbeddedJRMaxwell (jrInner_conj)

theorem spin_zero_iff (p : DiracSpinor) : diracDensity p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have e : jrDensity ![p,0] = 0 := by
      rw [jrDensity,Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,h,zero_add]
      simp [diracDensity,normSq]
    exact congrFun ((density_zero_iff _).mp e) 0
  · rintro rfl
    simp [diracDensity,normSq]

theorem spin_sum_left (p v w : DiracSpinor) :
    diracInner (p+v) w = diracInner p w + diracInner v w := by
  simp only [diracInner,pairInner,Prod.fst_add,Prod.snd_add,star_add]
  ring

theorem spin_sum_right (p v w : DiracSpinor) :
    diracInner p (v+w) = diracInner p v + diracInner p w := by
  simp only [diracInner,pairInner,Prod.fst_add,Prod.snd_add]
  ring

theorem spin_scale_left (c : ℂ) (p v : DiracSpinor) :
    diracInner (c • p) v = star c * diracInner p v := by
  simp only [diracInner,Prod.smul_fst,Prod.smul_snd,pairInner_smul_left,mul_add]

theorem spin_scale_right (c : ℂ) (p v : DiracSpinor) :
    diracInner p (c • v) = c * diracInner p v := by
  simp only [diracInner,Prod.smul_fst,Prod.smul_snd,pairInner_smul_right,mul_add]

theorem charge_zero_observable {X : IsoSpinor} (h : charge X = 0)
    {M : Mat2} (hm : IsSu2Alg M) : jrInner X (isoActSpinor M X) = 0 := by
  have hr := charge_pair X ⟨M,hm⟩
  rw [h] at hr
  have hz : (jrInner X (isoActSpinor M X)).re = 0 := by
    simpa [trPair] using hr.symm
  have hc : star (jrInner X (isoActSpinor M X)) = jrInner X (isoActSpinor M X) := by
    rw [jrInner_conj,jrInner_adj M X X,hm.1]
  rw [← star_fixed_real hc,hz,Complex.ofReal_zero]

theorem charge_zero_components {X : IsoSpinor} (h : charge X = 0) :
    diracDensity (X 0) = diracDensity (X 1) ∧ diracInner (X 0) (X 1) = 0 := by
  have hk : IsSu2Alg !![(0 : ℂ),1;1,0] := by
    constructor
    · ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · simp [Matrix.trace_fin_two]
  have hl : IsSu2Alg !![(0 : ℂ),-Complex.I;Complex.I,0] := by
    constructor
    · ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · simp [Matrix.trace_fin_two]
  have hd := charge_zero_observable h z_alg
  have he := charge_zero_observable h hk
  have hf := charge_zero_observable h hl
  simp only [jrInner,Fin.sum_univ_two,actSpinor_apply,diag₂,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,zero_smul,add_zero,zero_add,spin_scale_right,
    one_mul,neg_mul,diracInner_self] at hd he hf
  constructor
  · exact Complex.ofReal_injective (sub_eq_zero.mp (by rw [sub_eq_add_neg,hd]))
  · apply (mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero))
    linear_combination Complex.I * he - hf

/-- Polaryzacja formy seskwiliniowej, bez założenia hermitowskości. -/
theorem cross_spin_zero (L : DiracSpinor →ₗ[ℂ] IsoSpinor)
    (h : ∀ p, diracInner (L p 0) (L p 1) = 0) (p v : DiracSpinor) :
    diracInner (L p 0) (L v 1) = 0 := by
  have ha := h (p+v)
  have hb := h (p + Complex.I • v)
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,spin_sum_left,spin_sum_right,
    spin_scale_left,spin_scale_right,Complex.star_def,Complex.conj_I,h,mul_zero,
    add_zero,zero_add] at ha hb
  apply (mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero))
  linear_combination Complex.I * ha + hb

theorem no_colourless_injection (L : DiracSpinor →ₗ[ℂ] IsoSpinor)
    (h : ∀ p, charge (L p) = 0) : ¬ Function.Injective L := by
  intro hi
  let A : SpinEnd := (LinearMap.proj 0).comp L
  have ha : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    change L p 0 = 0 at hp
    have hd := (charge_zero_components (h p)).1
    rw [(spin_zero_iff _).mpr hp,eq_comm,spin_zero_iff] at hd
    apply hi
    rw [map_zero]
    funext i
    fin_cases i
    · exact hp
    · exact hd
  let p : DiracSpinor := ((1,0),0)
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective ha (L p 1)
  have he := cross_spin_zero L (fun w => (charge_zero_components (h w)).2) v p
  change L v 0 = L p 1 at hv
  rw [hv,diracInner_self,Complex.ofReal_eq_zero] at he
  have hz := (spin_zero_iff _).mp ((charge_zero_components (h p)).1.trans he)
  have h0 := ha (show A p = A 0 by rw [map_zero]; exact hz)
  simp [p] at h0

end SeedCore.V5.ChargeC
