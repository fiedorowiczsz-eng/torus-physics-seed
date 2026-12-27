import SeedCore.V5.Green.B8UniformRate
import SeedCore.V5.Green.B8SpinEnergy
import SeedCore.V5.Green.B8FieldEnergy

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

/-!
Remainders for a single physical step on the spinor and on (E, p × A).
Uniform stability of the midpoint recurrence avoids paying a fourth
power of frequency in the Cayley estimate.
-/
theorem midpoint_remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E →L[ℂ] E) (x y : E) {t M g : ℝ} (hg : ‖G‖ ≤ g)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (he : y - (t/2) • G y = x + (t/2) • G x) :
    ‖y - quadratic G t x‖ ≤ g^3 * |t|^3 * M := by
  have hn := (norm_nonneg _).trans hg
  have hm := (norm_nonneg x).trans hx
  have hop (v : E) : ‖G v‖ ≤ g * ‖v‖ :=
    (G.le_opNorm v).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hs : y - x = (t/2) • (G x + G y) := by
    rw [smul_add]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (by abel))
  have hd : ‖y - x‖ ≤ |t| * g * M := by
    rw [hs,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_two' ℝ)]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add ((hop x).trans (mul_le_mul_of_nonneg_left hx hn))
        ((hop y).trans (mul_le_mul_of_nonneg_left hy hn)))) (by positivity)).trans_eq ?_
    ring
  have hr : y - quadratic G t x = (t^2/4) • G (G (y-x)) := by
    have hh : y - quadratic G t x = (t/2) • G (y-x - t • G x) := by
      rw [quadratic,map_sub,map_sub,G.map_smul_of_tower]
      conv_lhs => lhs; rw [sub_eq_iff_eq_add.mp he]
      module
    rw [hh,show y-x-t • G x = (t/2) • G (y-x) by rw [map_sub,hs]; module,G.map_smul_of_tower]
    module
  rw [hr,norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (mul_le_mul_of_nonneg_left ((hop _).trans
    (mul_le_mul_of_nonneg_left ((hop _).trans (mul_le_mul_of_nonneg_left hd hn)) hn))
      (by positivity)).trans ?_
  nlinarith only [show 0 ≤ g^3 * |t|^3 * M by positivity]

theorem em_remainder (p : Y) (t : ℝ) (u : EM) :
    transport p (mStep p t u) - quadratic (ebGen p) t (transport p u) =
      (0, (-(t^3/4)) • rotor p (rotor p (rotor p u.2))) := by
  apply Prod.ext <;>
    simp only [transport_apply,quadratic,ebGen_apply,mStep,mHalf,mE,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,← rotor_square,map_neg,
      map_sub,map_add,rotor_scale] <;> module

theorem eb_remainder (p : Y) (t : ℝ) (u : EM) {g M : ℝ} (hg : 0 ≤ g)
    (hb : ∀ v, ‖rotor p v‖ ≤ g * ‖v‖) (hu : ‖transport p u‖ ≤ M) :
    ‖transport p (mStep p t u) - quadratic (ebGen p) t (transport p u)‖ ≤
      g^3 * |t|^3 * M := by
  have hm := (norm_nonneg _).trans hu
  have he : ‖u.2‖ ≤ M := (norm_fst_le (transport p u)).trans hu
  rw [em_remainder,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,
    Real.norm_eq_abs,abs_neg,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have h₁ := (hb _).trans (mul_le_mul_of_nonneg_left he hg)
  have h₂ := (hb _).trans (mul_le_mul_of_nonneg_left h₁ hg)
  have h₃ := (hb _).trans (mul_le_mul_of_nonneg_left h₂ hg)
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ |t|^3/4)).trans ?_
  nlinarith only [show 0 ≤ g^3 * |t|^3 * M by positivity]

end SeedCore.V5.B8Energy
