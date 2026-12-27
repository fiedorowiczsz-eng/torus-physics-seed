import SeedCore.V5.Monopole.B3HomDeterminant
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# B3.1. Zamkniętość ściągnięcia formy sferycznej

Pracujemy na dowolnej przestrzeni parametrów. Pochodne w stałych
kierunkach pozwalają otrzymać wszystkie trzy składniki tożsamości
z jednej reguły łańcuchowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open SeedCore.L5_BPSHedgehog
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Wartość ściągniętej formy pola powierzchni na parze stałych wektorów. -/
def component (F : E → Space) (u v x : E) : ℝ :=
  det3 (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)

/-- Trzy składniki pochodnej w kierunku `w`, w kolejności argumentów wyznacznika. -/
def variation (F : E → Space) (w u v x : E) : ℝ :=
  det3 (fderiv ℝ F x w) (fderiv ℝ F x u) (fderiv ℝ F x v) +
  det3 (F x) (fderiv ℝ (fderiv ℝ F) x w u) (fderiv ℝ F x v) +
  det3 (F x) (fderiv ℝ F x u) (fderiv ℝ (fderiv ℝ F) x w v)

variable {F : E → Space}

theorem continuous_component (hF : ContDiff ℝ 2 F) (u v : E) :
    Continuous (component F u v) :=
  continuous_det3 hF.continuous
    ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const)

theorem continuous_variation (hF : ContDiff ℝ 2 F) (w u v : E) :
    Continuous (variation F w u v) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have h₁ (p : E) : Continuous (fun x => fderiv ℝ F x p) :=
    hd.continuous.clm_apply continuous_const
  have h₂ (p q : E) : Continuous (fun x => fderiv ℝ (fderiv ℝ F) x p q) :=
    ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  exact ((continuous_det3 (h₁ w) (h₁ u) (h₁ v)).add
    (continuous_det3 hF.continuous (h₂ w u) (h₁ v))).add
      (continuous_det3 hF.continuous (h₁ u) (h₂ w v))

/-- Pochodna składowej formy wzdłuż krzywej o prędkości `w`. -/
theorem component_hasDerivAt (hF : ContDiff ℝ 2 F) {γ : ℝ → E} {t : ℝ} {w : E}
    (hγ : HasDerivAt γ w t) (u v : E) :
    HasDerivAt (fun r => component F u v (γ r)) (variation F w u v (γ t)) t := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have h₀ := (hF.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have h₁ := (hd.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have h₂ (p : E) : HasDerivAt (fun r => fderiv ℝ F (γ r) p)
      (fderiv ℝ (fderiv ℝ F) (γ t) w p) t := by
    simpa only [map_zero, add_zero, Function.comp_apply] using
      h₁.clm_apply (hasDerivAt_const t p)
  exact det3_hasDerivAt h₀ (h₂ u) (h₂ v)

/-- Różniczka mapy sferycznej przyjmuje wartości w płaszczyźnie stycznej. -/
theorem fderiv_tangent (hF : Differentiable ℝ F) (hunit : ∀ x, ‖F x‖ = 1) (x v : E) :
    ⟪F x, fderiv ℝ F x v⟫ = 0 := by
  let γ : ℝ → E := fun t => x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hf := (hF (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  simpa [γ] using tangent_of_unit_curve hf (fun t => hunit (γ t))

/-- Lokalna tożsamość zamknięcia. Wyrazy trójliniowe z pierwszymi
pochodnymi znikają przez styczność, a drugie pochodne przez symetrię. -/
theorem variation_closed (hF : ContDiff ℝ 2 F) (hunit : ∀ x, ‖F x‖ = 1) (w u v x : E) :
    variation F w u v x = variation F u w v x - variation F v w u x := by
  have ht := fderiv_tangent (hF.differentiable (by norm_num)) hunit x
  have hz (a b c : E) :
      det3 (fderiv ℝ F x a) (fderiv ℝ F x b) (fderiv ℝ F x c) = 0 :=
    det3_tangent (hunit x) (ht a) (ht b) (ht c)
  have hs : IsSymmSndFDerivAt ℝ F x := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  unfold variation
  rw [hz w u v, hz u w v, hz v w u, hs u w, hs v w, hs v u,
    det3_swap (F x) (fderiv ℝ (fderiv ℝ F) x w v) (fderiv ℝ F x u)]
  ring

end SeedCore.V5.B3Hom
end
