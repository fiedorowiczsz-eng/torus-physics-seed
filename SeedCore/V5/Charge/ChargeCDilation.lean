import SeedCore.V5.Charge.ChargeCAdjoint

/-!
# Pełny zakres rzeczywistej reprezentacji dołączonej

Sama zgodność z SU(2) dopuszcza wykładnicze dylatacje. Dla tej
klasy wymagamy liniowości rzeczywistej i ciągłości w parametrze.
Neutralność przy zachowaniu długości lub energii udowodniono
osobno bez obu tych hipotez.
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
open scoped Matrix.Norms.Frobenius

/-- Bez założenia o energii istnieje cała rodzina zgodna
z działaniem SU(2). Jej parametr k jest rzeczywisty. -/
def dilation (k t : ℝ) (A : Color) : Color := Real.exp (k*t) • A

theorem dilation_start (k : ℝ) (A : Color) : dilation k 0 A = A := by
  rw [dilation,mul_zero,Real.exp_zero,one_smul]

theorem dilation_add (k t s : ℝ) (A : Color) :
    dilation k (t+s) A = dilation k t (dilation k s A) := by
  rw [dilation,dilation,dilation,mul_add,Real.exp_add,mul_smul]

theorem dilation_equivariant (k t : ℝ) : AdjointEquivariant (dilation k t) :=
  adjoint_rescale _

theorem dilation_rate (k : ℝ) (A : Color) :
    HasDerivAt (fun t => dilation k t A) (k • A) 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul k).exp.smul_const A
  simp only [mul_zero,Real.exp_zero,one_mul,mul_one] at hd
  exact hd

theorem dilation_fixed_iff {A : Color} (ha : A ≠ 0) (k t : ℝ) :
    dilation k t A = A ↔ k = 0 ∨ t = 0 := by
  have he : dilation k t A = A ↔ Real.exp (k*t) = 1 :=
    ⟨fun h => (smul_left_inj ha).mp (h.trans (one_smul ℝ A).symm),
      fun h => by rw [dilation,h,one_smul]⟩
  rw [he,Real.exp_eq_one_iff,mul_eq_zero]

/-- Dodatniość współczynnika wynika z dzielenia parametru przez
dwa i odwracalności. Logarytm jest ciągłym homomorfizmem addytywnym. -/
theorem continuous_scale {f : ℝ → ℝ} (h0 : f 0 = 1)
    (ha : ∀ s t, f (s+t) = f s * f t) (h : Continuous f) :
    ∃ k : ℝ, ∀ t, f t = Real.exp (k*t) := by
  have hp (s : ℝ) : 0 < f s := by
    have hn (t : ℝ) : f t ≠ 0 :=
      left_ne_zero_of_mul_eq_one ((ha t (-t)).symm.trans (by rw [add_neg_cancel,h0]))
    rw [← add_halves s,ha]
    exact mul_self_pos.mpr (hn _)
  let L : ℝ →+ ℝ :=
    { toFun := fun t => Real.log (f t)
      map_zero' := by rw [h0,Real.log_one]
      map_add' := fun s t => by rw [ha,Real.log_mul (hp _).ne' (hp _).ne'] }
  have hc : Continuous L := h.log (fun t => (hp t).ne')
  let B := L.toRealLinearMap hc
  refine ⟨B 1,fun t => ?_⟩
  have ht : Real.log (f t) = B 1*t := by
    change B t = _
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  rw [← ht,Real.exp_log (hp t)]

/-- Klasyfikacja wszystkich ciągłych w parametrze działań liniowych
na jednym tryplecie komutujących z pełnym SU(2). -/
theorem adjoint_action_scale {R : ℝ → Color →ₗ[ℝ] Color}
    (h0 : ∀ A, R 0 A = A) (ha : ∀ s t A, R (s+t) A = R s (R t A))
    (he : ∀ t, AdjointEquivariant (R t)) (hc : ∀ A, Continuous fun t => R t A) :
    ∃! k : ℝ, ∀ t A, R t A = dilation k t A := by
  choose f hf using fun t => ((adjoint_linear_iff (R t)).mp (he t)).exists
  let V := fromSeed pole
  have hv : V ≠ 0 := pole_color_ne
  have hz : f 0 = 1 := (smul_left_inj hv).mp (by rw [← hf,h0,one_smul])
  have hm (s t : ℝ) : f (s+t) = f s * f t := by
    apply (smul_left_inj hv).mp
    rw [← hf,ha,hf,hf,mul_smul]
  have hp (t : ℝ) : 0 ≤ f t := by
    rw [← add_halves t,hm]
    exact mul_self_nonneg _
  have hh : f = fun t => ‖R t V‖ / ‖V‖ := by
    funext t
    rw [hf,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp t),mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hv)]
  have h : Continuous f := by rw [hh]; exact (hc V).norm.div_const _
  obtain ⟨k,hk⟩ := continuous_scale hz hm h
  refine ⟨k,fun t A => by rw [hf,hk,dilation],fun c hh' => ?_⟩
  have hu : Real.exp (c*1) = Real.exp (k*1) :=
    (smul_left_inj hv).mp ((hh' 1 V).symm.trans (by rw [hf,hk]))
  simpa only [mul_one] using Real.exp_injective hu

end SeedCore.V5.ChargeC
