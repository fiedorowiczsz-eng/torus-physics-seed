import SeedCore.V5.LiePotential.BchAReflection
import SeedCore.V5.YangMills.B1RestrictVelocity

/-!
# Wszystkie ciągłe podniesienia zachowujące prostą osiową

Na przestrzeni rzeczywistych potencjałów część liniowa to wspólny
znak. Pozostaje jedna stała tablica przesunięć. Dla całej energii
wystarczy sprawdzić, czy jej rotacja znika w obrazie zera.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open SeedCore.V5.B1Restrict (continuous_lift_unique)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
variable {u : SeedPair} {g : Gauge n} {q s : ℝ} {F : LinkArray n → LinkArray n}

theorem signed_affine (hu : normSq u = 1) (hq : q ≠ 0) (hs : s^2 = 1)
    (hg : AxisSign u g s) (hc : Continuous F)
    (hl : ∀ A, Lifts q g (axialField u A) (axialField u (F A)))
    (A : LinkArray n) : F A = s • A + F 0 := by
  obtain ⟨h,hh⟩ := normalizer_lift hu hq hs hg
  have he (B : LinkArray n) : embed u q (F B) = embed u q (gaugeLinks h (s • B)) := by
    rw [← project_axis hu,← project_axis hu]
    have h₁ := hl B
    have h₂ := (hh B).1
    rw [Lifts] at h₁ h₂
    exact h₁.trans h₂.symm
  have he₀ := (embed_eq_iff_mod hu _ _ _).mp (he 0).symm
  have ha : Continuous (fun t : ℝ => t • A) := continuous_id.smul continuous_const
  have ht : (fun t : ℝ => F (t • A)) = fun t : ℝ => s • (t • A) + F 0 := by
    refine continuous_lift_unique hu hq (hc.comp ha)
      ((ha.const_smul s).add continuous_const) (by simp) ?_
    intro t
    rw [he]
    apply (embed_eq_iff_mod hu _ _ _).mpr
    intro i x
    obtain ⟨k,hk⟩ := he₀ i x
    refine ⟨k,?_⟩
    simp only [gaugeLinks,smul_zero,Pi.zero_apply,Pi.add_apply,zero_add] at hk ⊢
    rw [add_sub_add_left_eq_sub,hk]
  simpa only [one_smul] using congrFun ht 1

theorem axis_energy_zero (hu : normSq u = 1) (A : LinkArray n) :
    energy (axialField u A) = 0 ↔ flux A = 0 := by
  rw [energy_zero_iff]
  constructor
  · intro h
    funext a b x
    have he := h a b x
    rw [curl_axis] at he
    have hs := axial_length hu (flux A a b x)
    rw [he] at hs
    have hz : trPair (0 : Color).val (0 : Color).val = 0 := by simp [trPair]
    exact sq_eq_zero_iff.mp (hs.symm.trans hz)
  · intro hf a b x
    rw [curl_axis,hf]
    exact zero_smul ℝ _

theorem affine_flux (s : ℝ) (A D : LinkArray n) :
    flux (s • A + D) = s • flux A + flux D := by
  funext a b x
  simp only [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem continuous_normalizer (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous F)
    (hl : ∀ A, Lifts q g (axialField u A) (axialField u (F A))) :
    ∃ s : ℝ, s^2 = 1 ∧ AxisSign u g s ∧ (∀ A, F A = s • A + F 0) ∧
      (∀ A, flux (F A) = s • flux A + flux (F 0)) ∧
      ((∀ A, energy (axialField u (F A)) = energy (axialField u A)) ↔ flux (F 0) = 0) := by
  obtain ⟨s,hs,hg⟩ := normalizer_necessary hu hq (g := g) (fun A _ => ⟨_,hl A⟩)
  have he := signed_affine hu hq hs hg hc hl
  have hf (A : LinkArray n) : flux (F A) = s • flux A + flux (F 0) :=
    (congrArg (fun D => flux D) (he A)).trans (affine_flux _ _ _)
  refine ⟨s,hs,hg,he,hf,?_⟩
  constructor
  · intro ha
    apply (axis_energy_zero hu _).mp
    rw [ha,axis_energy_zero hu]
    funext i j x
    simp [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux]
  · intro hz A
    have hx : flux (F A) = s • flux A := by rw [hf,hz,add_zero]
    simp only [energy,curl_axis,axial_length hu,hx,Pi.smul_apply,smul_eq_mul,mul_pow,hs,one_mul]

end SeedCore.V5.BchA
