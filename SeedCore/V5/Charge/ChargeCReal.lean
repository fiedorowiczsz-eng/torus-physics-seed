import SeedCore.V5.Charge.ChargeCCharacter
import SeedCore.V5.Charge.ChargeCColour

/-!
# Rzeczywiście liniowe mapy między naładowanymi włóknami

Takie przekształcenie może zawierać sprzężenie ładunkowe. Nie należy
wtedy automatycznie zakładać zespolonej liniowości. Dla tej samej
niezerowej wagi wynika ona z samego przeplatania obrotów. Dla wagi
przeciwnej zachodzi odpowiednio antyliniowość.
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

abbrev RealFibre := DiracSpinor →ₗ[ℝ] IsoSpinor

def IntertwinesPhase (s t : ℝ) (L : RealFibre) : Prop :=
  ∀ (a : ℝ) (p : DiracSpinor), L (phase s a • p) = phase t a • L p

variable {s t : ℝ} {L : RealFibre}

theorem IntertwinesPhase.rate (h : IntertwinesPhase s t L) (p : DiracSpinor) :
    s • L (Complex.I • p) = t • Complex.I • L p := by
  have hp := (phase_rate s 0).smul_const p
  have hv := (phase_rate t 0).smul_const (L p)
  have hand : HasDerivAt (fun a => L (phase s a • p))
      (L ((Complex.I * (s : ℂ) * phase s 0) • p)) 0 :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hp
  rw [show (fun a => L (phase s a • p)) = (fun a => phase t a • L p)
    from funext fun a => h a p] at hand
  have he := hand.unique hv
  rw [(phase_character s).start,(phase_character t).start,mul_one,mul_one,
    mul_comm Complex.I,mul_comm Complex.I,mul_smul,mul_smul,Complex.coe_smul,
    Complex.coe_smul,map_smul] at he
  exact he

/-- Niezerowy obraz może mieć tylko wagę pierwotną lub przeciwną. -/
theorem IntertwinesPhase.sign (h : IntertwinesPhase s t L) {p : DiracSpinor}
    (hn : L p ≠ 0) : t = s ∨ t = -s := by
  have he := congrArg (fun X => s • X) (IntertwinesPhase.rate h (Complex.I • p))
  change s • s • L (Complex.I • Complex.I • p) = s • t • Complex.I • L (Complex.I • p) at he
  rw [smul_smul Complex.I,Complex.I_mul_I,neg_one_smul,map_neg,smul_comm s t,
    smul_comm s Complex.I,IntertwinesPhase.rate h,smul_comm Complex.I t,
    smul_smul Complex.I,Complex.I_mul_I,neg_one_smul] at he
  have hsq := (smul_left_inj (neg_ne_zero.mpr hn)).mp
    (show (t*t) • -L p = (s*s) • -L p by rw [mul_smul,mul_smul]; exact he.symm)
  have hz : (t-s)*(t+s) = 0 := by linear_combination hsq
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

theorem IntertwinesPhase.complex (h : IntertwinesPhase s s L) (hs : s ≠ 0) :
    ∃ B : DiracSpinor →ₗ[ℂ] IsoSpinor, ∀ p, B p = L p := by
  have he (p : DiracSpinor) : L (Complex.I • p) = Complex.I • L p :=
    (smul_right_inj hs).mp (IntertwinesPhase.rate h p)
  refine ⟨{ toFun := L, map_add' := map_add L, map_smul' := ?_ },fun _ => rfl⟩
  intro z p
  change L (z • p) = z • L p
  rw [← Complex.re_add_im z,add_smul,add_smul,mul_smul,mul_smul,Complex.coe_smul,
    Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,map_add,map_smul,map_smul,he]

theorem IntertwinesPhase.opposite (h : IntertwinesPhase s (-s) L) (hs : s ≠ 0)
    (z : ℂ) (p : DiracSpinor) : L (z • p) = star z • L p := by
  have he (v : DiracSpinor) : L (Complex.I • v) = -(Complex.I • L v) := by
    apply (smul_right_inj hs).mp
    rw [IntertwinesPhase.rate h,_root_.neg_smul,smul_neg]
  rw [← Complex.re_add_im z,star_add,star_mul',Complex.star_def,
    Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,
    add_smul,add_smul,mul_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
    Complex.coe_smul,Complex.coe_smul,map_add,map_smul,map_smul,he,_root_.neg_smul]

end SeedCore.V5.ChargeC
