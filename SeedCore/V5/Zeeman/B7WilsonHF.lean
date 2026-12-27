import SeedCore.V5.Zeeman.B7WilsonDeriv
import SeedCore.V5.Zeeman.B7WilsonMatrix
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# B7.2. Lokalny Hellmann–Feynman dla diracWilsonH

Zakładamy ciągłość stanu tylko w punkcie bazowym. Korzystamy z ilorazu
różnicowego operatora działającego na ustalony wektor z przestrzeni własnej.
Otrzymujemy jednocześnie warunek wyboru gałęzi w widmie wielokrotnym.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

open Filter

variable {n : Fin 3 → ℕ}

theorem innerD_sub_left (U V W : DiracField n) :
    innerD (U - V) W = innerD U W - innerD V W := by
  have hr : innerD W (U - V) = innerD W U - innerD W V := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ V, innerD_add, innerD_smul, neg_one_mul, sub_eq_add_neg]
  rw [← innerD_star, hr, star_sub, innerD_star, innerD_star]

theorem innerD_hasDerivAt (Φ : DiracField n) {Ψ : ℝ → DiracField n} {V : DiracField n}
    {t : ℝ} (h : HasDerivAt Ψ V t) :
    HasDerivAt (fun B => innerD Φ (Ψ B)) (innerD Φ V) t := by
  let L : DiracField n →ₗ[ℂ] ℂ :=
    { toFun := innerD Φ
      map_add' := innerD_add Φ
      map_smul' := fun c Ψ => innerD_smul c Φ Ψ }
  exact (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem innerD_tendsto {f g : ℝ → DiracField n} {u v : DiracField n} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun b => innerD (f b) (g b)) l (𝓝 (innerD u v)) := by
  unfold innerD
  refine tendsto_finsetSum _ fun x _ => ?_
  have h₁ := tendsto_pi_nhds.mp hf x
  have h₂ := tendsto_pi_nhds.mp hg x
  have hp {U V : ℝ → SeedPair} {U₀ V₀ : SeedPair}
      (hu : Tendsto U l (𝓝 U₀)) (hv : Tendsto V l (𝓝 V₀)) :
      Tendsto (fun b => pairInner (U b) (V b)) l (𝓝 (pairInner U₀ V₀)) :=
    (hu.fst_nhds.star.mul hv.fst_nhds).add (hu.snd_nhds.star.mul hv.snd_nhds)
  exact (hp h₁.fst_nhds h₂.fst_nhds).add (hp h₁.snd_nhds h₂.snd_nhds)

variable [∀ a, NeZero (n a)]

theorem dH_hermitian (r q : ℝ) (A D : LinkArray n) (Φ Ψ : DiracField n) :
    innerD Φ (dH r q A D Ψ) = innerD (dH r q A D Φ) Ψ := by
  have hr := innerD_hasDerivAt Φ (diracWilsonH_path_hasDerivAt 0 r q A D Ψ)
  have hl := (innerD_hasDerivAt Ψ (diracWilsonH_path_hasDerivAt 0 r q A D Φ)).star
  rw [innerD_star] at hl
  refine hr.unique (hl.congr_of_eventuallyEq (Eventually.of_forall fun B => ?_))
  change innerD Φ (diracWilsonH 0 r q (path A D B) Ψ) =
    star (innerD Ψ (diracWilsonH 0 r q (path A D B) Φ))
  rw [innerD_star, hermitian]

variable {m r q t : ℝ} {A : ℝ → LinkArray n} {D : LinkArray n}
  {E : ℝ → ℝ} {Ψ : ℝ → DiracField n}

/-- Tożsamość dla ilorazu różnicowego i wektora odniesienia. -/
theorem eigen_slope_pair (Φ : DiracField n) (he₀ : Eigen m r q (A t) (E t) Φ)
    (b : ℝ) (heb : Eigen m r q (A b) (E b) (Ψ b)) :
    innerD (slope (fun B => diracWilsonH m r q (A B) Φ) t b) (Ψ b) =
      (slope E t b : ℂ) * innerD Φ (Ψ b) := by
  unfold Eigen at he₀ heb
  rw [slope_def_module, RCLike.real_smul_eq_coe_smul (K := ℂ),
    innerD_smul_left, innerD_sub_left, ← hermitian, heb, he₀, innerD_smul, innerD_smul_left,
    slope_def_field]
  change star (((b - t)⁻¹ : ℝ) : ℂ) * ((E b : ℂ) * innerD Φ (Ψ b) -
    star (E t : ℂ) * innerD Φ (Ψ b)) = (((E b - E t) / (b - t) : ℝ) : ℂ) * innerD Φ (Ψ b)
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_inv]
  ring

/-- Warunek konieczny dla gałęzi w każdym kierunku przestrzeni własnej.
Działa też przy degeneracji, bez różniczkowania samego stanu. -/
theorem projected_hf (hA : HasDerivAt A D t) (hΨ : ContinuousAt Ψ t)
    {e : ℝ} (hE : HasDerivAt E e t)
    (he : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B))
    (Φ : DiracField n) (hΦ : Eigen m r q (A t) (E t) Φ) :
    innerD Φ (dH r q (A t) D (Ψ t)) = (e : ℂ) * innerD Φ (Ψ t) := by
  have hv : Tendsto Ψ (𝓝[≠] t) (𝓝 (Ψ t)) := hΨ.continuousWithinAt
  have hl := innerD_tendsto (diracWilsonH_hasDerivAt m r q hA Φ).tendsto_slope hv
  have hr := hE.tendsto_slope.ofReal.mul (innerD_tendsto (tendsto_const_nhds (x := Φ)) hv)
  rw [dH_hermitian]
  refine tendsto_nhds_unique_of_eventuallyEq hl hr ?_
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun b hb => eigen_slope_pair Φ hΦ b hb

/-- Istnienie pochodnej energii wynika już z ciągłości niezerowego stanu
i różniczkowalności drogi łączy. Wartość jest niezależna od normalizacji. -/
theorem hellmann_feynman (hA : HasDerivAt A D t) (hΨ : ContinuousAt Ψ t)
    (hn : Ψ t ≠ 0) (he : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B)) :
    HasDerivAt E ((innerD (Ψ t) (dH r q (A t) D (Ψ t))).re / normD2 (Ψ t)) t := by
  have hv : Tendsto Ψ (𝓝[≠] t) (𝓝 (Ψ t)) := hΨ.continuousWithinAt
  have hnum := innerD_tendsto (diracWilsonH_hasDerivAt m r q hA (Ψ t)).tendsto_slope hv
  have hden := innerD_tendsto (tendsto_const_nhds (x := Ψ t)) hv
  have hden' : Tendsto (fun b => (innerD (Ψ t) (Ψ b)).re) (𝓝[≠] t) (𝓝 (normD2 (Ψ t))) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp hden
    rw [innerD_self, Complex.ofReal_re] at hh
    exact hh
  have hnum' := Complex.continuous_re.continuousAt.tendsto.comp hnum
  rw [← dH_hermitian] at hnum'
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hnum'.div hden' (normD2_pos hn).ne').congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hden'.eventually_ne (normD2_pos hn).ne']
    with b hb hne
  change (innerD (slope (fun B => diracWilsonH m r q (A B) (Ψ t)) t b) (Ψ b)).re /
    (innerD (Ψ t) (Ψ b)).re = slope E t b
  rw [eigen_slope_pair (Ψ t) he.self_of_nhds b hb, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_div_cancel_right₀ _ hne]

/-- Twierdzenie dla obu chiralności. Warunek β nakładamy tylko w punkcie t. -/
theorem hellmann_feynman_chiral (hA : HasDerivAt A D t) (hΨ : ContinuousAt Ψ t)
    (hn : Ψ t ≠ 0) (he : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B))
    {s : ℝ} (hs : s ^ 2 = 1) (hc : Chiral s (Ψ t)) :
    HasDerivAt E (shift s r q (A t) D (Ψ t) / normD2 (Ψ t)) t := by
  have hh := hellmann_feynman hA hΨ hn he
  rw [chiral_dH r q (A t) D hs hc, Complex.ofReal_re] at hh
  exact hh

theorem hf_chiral_zero_iff (hA : HasDerivAt A D t) (hΨ : ContinuousAt Ψ t)
    (hn : Ψ t ≠ 0) (he : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B))
    {s : ℝ} (hs : s ^ 2 = 1) (hc : Chiral s (Ψ t)) :
    deriv E t = 0 ↔ r = 0 ∨ q = 0 ∨ linkSum D (orbital q (A t) (Ψ t)) = 0 := by
  rw [(hellmann_feynman_chiral hA hΨ hn he hs hc).deriv, div_eq_zero_iff]
  simp only [shift, mul_eq_zero, neg_eq_zero, sign_ne hs, false_or, or_assoc,
    (normD2_pos hn).ne', or_false]

/-- Wersja znormalizowana dla lokalnej gałęzi Rellicha. -/
theorem hf_chiral_normalized (hA : HasDerivAt A D t) (hΨ : ContinuousAt Ψ t)
    (hn : normD2 (Ψ t) = 1) (he : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B))
    {s : ℝ} (hs : s ^ 2 = 1) (hc : Chiral s (Ψ t)) :
    HasDerivAt E (-(s * r * q) * linkSum D (orbital q (A t) (Ψ t))) t := by
  have hp : Ψ t ≠ 0 := by
    intro hz
    simp [hz, normD2, diracDensity, normSq] at hn
  have hh := hellmann_feynman_chiral hA hΨ hp he hs hc
  rw [hn, div_one] at hh
  exact hh

end SeedCore.V5.B7Wilson
