import SeedCore.V5.EYMH.B4EYParts
import SeedCore.V5.EYMH.B4EYStationary

/-! # Warunki brzegowe wariacji -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord

variable {a b αG lam : ℝ} {f v : Fields}

/-- Nawet przy samym C¹ pierwsza wariacja na rozwiązaniu redukuje się
do brzegu. Różniczkowalność pędów na wnętrzu wynika ze stacjonarności. -/
theorem Stationary.boundary_derivative (hs : Stationary αG lam a b f)
    (ha : 0 < a) (hab : a < b) (hf : Regular a b f) (hv : Regular a b v) :
    HasDerivAt (fun t => action αG lam a b (vary f v t))
      (boundary αG f v b - boundary αG f v a) 0 := by
  have he := (stationary_iff_euler αG lam ha hab hf).mp hs
  have hi : ∀ i, (∫ r in a..b, componentForm αG lam f v i r) =
      radialMomentum αG f i b * v i b - radialMomentum αG f i a * v i a := by
    intro i
    have hq := hf.cont_force ha αG lam i
    have hd : ∀ r ∈ Ioo a b, HasDerivAt (radialMomentum αG f i) (radialForce αG lam f i r) r :=
      fun r hr => (euler_component_iff αG lam f (radial_ne ha (mem_Icc_of_Ioo hr)) i).mp
        (he r hr i)
    simpa [componentForm] using
      parts_scalar hab.le (hf.cont_momentum ha αG i) hq hq hd (hv i)
  refine (first_variation_components αG lam ha hab.le hf hv).congr_deriv ?_
  simp only [sumFour, hi, boundary, pair, radialMomentum, jet]
  ring

/-- Ustalone końce dla μ, W, H. Logarytm A nie występuje w pędzie brzegowym. -/
def FixedEssential (a b : ℝ) (v : Fields) : Prop :=
  ∀ i, i ≠ logA → v i a = 0 ∧ v i b = 0

theorem stationary_iff_free_logA (αG lam : ℝ) (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    Stationary αG lam a b f ↔ ∀ v, Regular a b v → FixedEssential a b v →
      HasDerivAt (fun t => action αG lam a b (vary f v t)) 0 0 := by
  constructor
  · intro hs v hv he
    have hm := he mass (by decide)
    have hw := he yangMills (by decide)
    have hh := he higgs (by decide)
    refine (hs.boundary_derivative ha hab hf hv).congr_deriv ?_
    rw [boundary_explicit, boundary_explicit]
    simp [hm, hw, hh]
  · exact fun hs v hv he => hs v hv (fun i _ => he i)

/-- Prawy koniec μ nie może pozostać całkowicie swobodny, bo pęd A(b) jest dodatni. -/
theorem no_free_mass_endpoint (αG lam : ℝ) (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    ¬ (∀ v, Regular a b v → (∀ i, v i a = 0) → (∀ i, i ≠ mass → v i b = 0) →
      HasDerivAt (fun t => action αG lam a b (vary f v t)) 0 0) := by
  intro h
  have hs : Stationary αG lam a b f :=
    fun v hv he => h v hv (fun i => (he i).1) (fun i _ => (he i).2)
  let v := single mass (fun r => r - a)
  have hv : Regular a b v := regular_single ((C1.id a b).sub (C1.const a b a)) mass
  have h₁ : ∀ i, v i a = 0 := by intro i; cases i <;> simp [v, single]
  have h₂ : ∀ i, i ≠ mass → v i b = 0 := by intro i hi; simp [v, single, hi]
  have he := (hs.boundary_derivative ha hab hf hv).unique (h v hv h₁ h₂)
  rw [boundary_explicit, boundary_explicit] at he
  have hn : Real.exp (f logA b) * (b - a) ≠ 0 :=
    (mul_pos (Real.exp_pos _) (sub_pos.mpr hab)).ne'
  apply hn
  simpa [v, single] using he

end SeedCore.V5.B4EY
