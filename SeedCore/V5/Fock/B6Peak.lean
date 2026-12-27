import SeedCore.V5.Fock.B6Zone

/-!
A positive polynomial approximate identity on S³. Only invariance,
full support and finiteness of angular measure enter the proof.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin


def peak (u v : S) := 1 - dist u v ^ 2 / 4

theorem peak_inner (u v : S) : peak u v = (1 + ⟪u.val,v.val⟫) / 2 := by
  rw [peak,Subtype.dist_eq,dist_eq_norm,norm_sub_sq_real,B6Fock.norm_one,B6Fock.norm_one]
  ring

theorem peak_nn (u v : S) : 0 ≤ peak u v := by
  rw [peak_inner]
  have h := abs_real_inner_le_norm u.val v.val
  rw [B6Fock.norm_one,B6Fock.norm_one,one_mul] at h
  linarith [(abs_le.mp h).1]

theorem peak_turn (R : V ≃ₗᵢ[ℝ] V) (u v : S) :
    peak (turn R u) (turn R v) = peak u v := by
  rw [peak_inner,peak_inner,turn_val,turn_val,R.inner_map_map]

theorem peak_cont (u : S) : Continuous (peak u) := by unfold peak; fun_prop

theorem peak_int (u : S) (n : ℕ) : Integrable (fun v => peak u v ^ n) surface :=
  ((peak_cont u).pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def mass (n : ℕ) := ∫ v, peak base v ^ n ∂surface

theorem mass_at (n : ℕ) (u : S) : (∫ v, peak u v ^ n ∂surface) = mass n := by
  obtain ⟨R,rfl⟩ := exists_turn base u
  rw [← (turn_preserving R).integral_comp (turn R).measurableEmbedding
    (fun v => peak (turn R base) v ^ n)]
  simp_rw [peak_turn]
  rfl

theorem mass_lower {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * b^n ≤ mass n := by
  let U := {x : S | b < peak base x}
  have ho : IsOpen U := isOpen_lt continuous_const (peak_cont base)
  have he : base ∈ U := by simpa [U,peak] using hb'
  have hu : 0 < surface.real U :=
    ENNReal.toReal_pos (ho.measure_pos surface ⟨_,he⟩).ne' (measure_ne_top _ _)
  refine ⟨_,hu,fun n => ?_⟩
  have hi := peak_int base n
  calc
    _ = ∫ _ in U, b^n ∂surface := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ v in U, peak base v^n ∂surface :=
      setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn ho.measurableSet
        fun v hv => pow_le_pow_left₀ hb (show b < peak base v from hv).le _
    _ ≤ mass n := setIntegral_le_integral hi (ae_of_all _ fun v => pow_nonneg (peak_nn base v) n)

theorem mass_pos (n : ℕ) : 0 < mass n := by
  obtain ⟨c,hc,h⟩ := mass_lower (b := 1/2) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (by positivity) (h n)

theorem mass_tail {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    Tendsto (fun n : ℕ => a^n / mass n) atTop (𝓝 0) := by
  obtain ⟨b,hab,hb⟩ := exists_between ha'
  have hp := ha.trans_lt hab
  obtain ⟨c,hc,h⟩ := mass_lower hp.le hb
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hp.le)
    ((div_lt_one hp).mpr hab)).div_const c
  rw [zero_div] at hh
  refine squeeze_zero (fun n => div_nonneg (pow_nonneg ha _) (mass_pos n).le) ?_ hh
  intro n
  rw [div_pow,← div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (pow_nonneg ha n) (by positivity) (by rw [mul_comm]; exact h n)

end SeedCore.V5.B6Sphere
