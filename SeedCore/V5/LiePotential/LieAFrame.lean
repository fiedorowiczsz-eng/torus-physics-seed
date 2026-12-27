import SeedCore.V5.LiePotential.LieARank
import SeedCore.V5.YangMills.B1RestrictComponents

/-!
# Różniczka wykładnika w ramie Hopfa

Składowa podłużna ma mnożnik q. Dwie składowe poprzeczne, zapisane
jako jeden współczynnik zespolony, obracają się dodatkowo o qa
i otrzymują mnożnik sin(qa)/a. W punkcie a = 0 używamy osobnego wzoru
z różniczki w zerze, bez dzielenia przez zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (axis inFrame_higgs inFrame_offdiag)

variable {u : SeedPair} {q a : ℝ}

theorem frame_mul (hu : normSq u = 1) (X Y : Mat2) :
    inFrame u (X * Y) = inFrame u X * inFrame u Y := by
  simp only [inFrame, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (frame u) (frame u)ᴴ, (frame_su2 hu).2.1, Matrix.one_mul]

theorem frame_add (u : SeedPair) (X Y : Mat2) :
    inFrame u (X + Y) = inFrame u X + inFrame u Y := by
  rw [inFrame, Matrix.mul_add, Matrix.add_mul]
  rfl

theorem frame_smul (u : SeedPair) (z : ℂ) (X : Mat2) :
    inFrame u (z • X) = z • inFrame u X := by
  rw [inFrame, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem frame_potential (hu : normSq u = 1) (a : ℝ) :
    inFrame u (a • fromSeed u : Color).val = (a : ℂ) • diag₂ 1 (-1) := by
  change inFrame u (a • blochHiggs u) = _
  rw [← Complex.coe_smul, frame_smul, inFrame_higgs hu]

theorem frame_link (hu : normSq u = 1) (q a : ℝ) :
    inFrame u (transport q (a • fromSeed u)) =
      diag₂ (fourierPhase (q*a)) (star (fourierPhase (q*a))) := by
  rw [transport_scale, transport_seed hu, inFrame, Matrix.mul_assoc,
    hopf_in_frame hu, ← Matrix.mul_assoc, (frame_su2 hu).1, Matrix.one_mul]

theorem phase_difference (t : ℝ) :
    fourierPhase t - star (fourierPhase t) = 2 * Complex.I * (Real.sin t : ℂ) := by
  rw [← phase_neg, fourierPhase_eq, fourierPhase_eq]
  simp only [rot, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Równanie bez dzielenia, również przy a = 0 i w punktach osobliwych. -/
theorem dexp_transverse_scaled (hu : normSq u = 1) (q a : ℝ) (D : Color) :
    (a : ℂ) * inFrame u (dexp q (a • fromSeed u) D).val 0 1 =
      (Real.sin (q*a) : ℂ) * inFrame u D.val 0 1 * fourierPhase (q*a) := by
  have he := congrArg (fun M => inFrame u M 0 1)
    (transport_comm_rate q (a • fromSeed u) D)
  simp only [leftSpeed, frame_add, frame_mul hu, frame_smul, frame_potential hu,
    frame_link hu] at he
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_two, diag₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, zero_add, add_zero, mul_one, mul_neg] at he
  have hh : (a : ℂ) * inFrame u (dexp q (a • fromSeed u) D).val 0 1 *
      star (fourierPhase (q*a)) = (Real.sin (q*a) : ℂ) * inFrame u D.val 0 1 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) Complex.I_ne_zero)
    linear_combination he + inFrame u D.val 0 1 * phase_difference (q*a)
  rw [← hh, mul_assoc _ (star _), fourierPhase_eq, rot_star_mul_self, mul_one]

def transverseScale (q a : ℝ) : ℝ := if a = 0 then q else Real.sin (q*a) / a

theorem dexp_transverse (hu : normSq u = 1) (q a : ℝ) (D : Color) :
    inFrame u (dexp q (a • fromSeed u) D).val 0 1 =
      (transverseScale q a : ℂ) * inFrame u D.val 0 1 * fourierPhase (q*a) := by
  by_cases ha : a = 0
  · subst a
    rw [zero_smul, dexp_origin, Submodule.coe_smul, ← Complex.coe_smul, frame_smul]
    simp [transverseScale, fourierPhase_eq, rot]
  rw [transverseScale, ite_eq_right ha, Complex.ofReal_div]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha)
  rw [dexp_transverse_scaled hu, ← mul_assoc (a : ℂ), ← mul_assoc (a : ℂ),
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha)]

theorem transverseScale_bound (q a : ℝ) : |transverseScale q a| ≤ |q| := by
  by_cases ha : a = 0
  · rw [transverseScale, ite_eq_left ha]
  rw [transverseScale, ite_eq_right ha, abs_div, div_le_iff₀ (abs_pos.mpr ha), ← abs_mul]
  exact Real.abs_sin_le_abs

theorem dexp_bijective_iff (hu : normSq u = 1) (q a : ℝ) :
    Function.Bijective (dexp q (a • fromSeed u)) ↔
      q ≠ 0 ∧ (a = 0 ∨ Real.sin (q*a) ≠ 0) := by
  constructor
  · intro hb
    obtain ⟨K,hK,hw⟩ := inFrame_offdiag hu 1
    obtain ⟨D,hD⟩ := hb.surjective (⟨K,hK⟩ : Color)
    have h : inFrame u (dexp q (a • fromSeed u) D).val 0 1 = 1 := by
      rw [hD]
      exact hw
    rw [dexp_transverse hu] at h
    have hn : transverseScale q a ≠ 0 := by
      intro hz
      simp only [hz, Complex.ofReal_zero, zero_mul, zero_ne_one] at h
    constructor
    · rintro rfl
      simp [transverseScale] at hn
    · by_cases ha : a = 0
      · exact Or.inl ha
      right
      intro hs
      simp [transverseScale, ha, hs] at hn
  · rintro ⟨hq,hr⟩
    exact dexp_bijective hu hq hr

theorem dexp_singular_kernel (hu : normSq u = 1) (hq : q ≠ 0)
    (ha : a ≠ 0) (hs : Real.sin (q*a) = 0) (D : Color) :
    dexp q (a • fromSeed u) D = 0 ↔ axis u D.val = 0 := by
  constructor
  · intro h
    have he := dexp_axis hu q a D
    rw [h, Submodule.coe_zero] at he
    have hz : axis u 0 = 0 := by simp [axis, SeedCore.V5.B1Restrict.colourPair]
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hq
  · intro h
    rw [dexp_singular hu ha hs, h, mul_zero, zero_smul]

theorem dexp_singular_range (hu : normSq u = 1) (hq : q ≠ 0)
    (ha : a ≠ 0) (hs : Real.sin (q*a) = 0) (Y : Color) :
    Y ∈ Set.range (dexp q (a • fromSeed u)) ↔ ∃ z : ℝ, z • fromSeed u = Y := by
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨_,(dexp_singular hu ha hs D).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨(z/q) • fromSeed u,by rw [map_smul,dexp_radial,smul_smul,div_mul_cancel₀ _ hq]⟩

end SeedCore.V5.LieA
