import SeedCore.V5.Zeeman.B7WilsonHF
import SeedCore.L3_LatticeHodge

/-!
# B7.2. Spójność z prądem wariacyjnym v4 i swoboda cechowania

Niezależna kontrola znaku przez rozkład energii materii z v4. Dla wektora
własnego poprawka nie widzi gradientu dodanego do kierunku zaburzenia.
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

open SeedCore.L3_LatticeHodge
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem matterEnergy_field_deriv (m r q : ℝ) {A : ℝ → LinkArray n} {D : LinkArray n}
    {t : ℝ} (hA : HasDerivAt A D t) (Ψ : DiracField n) :
    HasDerivAt (fun B => matterEnergy m r q (A B) Ψ)
      (-q * linkSum D (diracWilsonCurrent r q (A t) Ψ)) t := by
  have hd (a : Fin 3) (x : Sites n) :
      HasDerivAt (fun B => (star (gridLink q (A B) a x) * linkCoeff r Ψ a x).re)
        (-q * (D a x * diracWilsonCurrent r q (A t) Ψ a x)) t := by
    have hu := hasDerivAt_star_gridLink q a x (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA a) x)
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu.mul_const (linkCoeff r Ψ a x))
    refine hh.congr_deriv ?_
    have he (v : ℝ) (z w : ℂ) :
        -((v : ℂ) * Complex.I * z) * w = (v : ℂ) * (-Complex.I * z * w) := by ring
    rw [Complex.reCLM_apply, he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, linkCoeff_current_identity]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hd a x
  simp_rw [matterEnergy_eq_linkDecomp]
  refine (hsum.const_add (localMassEnergy m r Ψ)).congr_deriv ?_
  simp only [linkSum, Finset.mul_sum]

/-- Pełna zespolona tożsamość z prądem v4. -/
theorem dH_current (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    innerD Ψ (dH r q A D Ψ) = ((-q * linkSum D (diracWilsonCurrent r q A Ψ) : ℝ) : ℂ) := by
  have hc := matterEnergy_field_deriv 0 r q (path_hasDerivAt A D 0) Ψ
  rw [path_zero] at hc
  have h := innerD_hasDerivAt Ψ (diracWilsonH_path_hasDerivAt 0 r q A D Ψ)
  have hr : HasDerivAt (fun B => matterEnergy 0 r q (path A D B) Ψ)
      (innerD Ψ (dH r q A D Ψ)).re 0 := by
    have he : (fun B => matterEnergy 0 r q (path A D B) Ψ) =
        fun B => (innerD Ψ (diracWilsonH 0 r q (path A D B) Ψ)).re := by
      funext B
      simp only [matterEnergy, innerD, Complex.re_sum]
    rw [he]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact hr.unique hc
  · rw [Complex.ofReal_im, ← Complex.conj_eq_iff_im]
    change star (innerD Ψ (dH r q A D Ψ)) = _
    rw [innerD_star, ← dH_hermitian]

theorem dH_gauge_invariant (r q : ℝ) (A D : LinkArray n) (h : Sites n → ℝ)
    (Ψ : DiracField n) :
    innerD (gaugeSpinor q h Ψ) (dH r q (gaugeLinks h A) D (gaugeSpinor q h Ψ)) =
      innerD Ψ (dH r q A D Ψ) := by
  rw [dH_current, dH_current, diracWilsonCurrent_gauge_invariant]

theorem Eigen.current_div {m r q E : ℝ} {A : LinkArray n} {Ψ : DiracField n}
    (he : Eigen m r q A E Ψ) (x : Sites n) :
    divergence (diracWilsonCurrent r q A Ψ) x = 0 := by
  have hh := diracWilson_local_continuity m r q A Ψ x
  have hi : diracInner (Ψ x) (diracWilsonH m r q A Ψ x) =
      (E : ℂ) * (diracDensity (Ψ x) : ℂ) := by
    rw [congrFun he x, Pi.smul_apply, ← diracInner_self]
    simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]
  simpa only [hi, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_mul, zero_add] using hh

theorem Eigen.gradient_no_go {m r q E : ℝ} {A : LinkArray n} {Ψ : DiracField n}
    (he : Eigen m r q A E Ψ) (p : Sites n → ℝ) :
    innerD Ψ (dH r q A (gradient p) Ψ) = 0 := by
  have eg : gradient p = -electro p := by
    funext a x
    simp [gradient, electro]
  have hz : linkSum (gradient p) (diracWilsonCurrent r q A Ψ) = 0 := by
    have hs := integration_by_parts p (diracWilsonCurrent r q A Ψ)
    have h0 : dotLinks (electro p) (diracWilsonCurrent r q A Ψ) = 0 := by
      rw [hs]
      exact Finset.sum_eq_zero fun x _ => by rw [he.current_div, mul_zero]
    rw [eg]
    simp only [linkSum, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr h0
  rw [dH_current, hz, mul_zero, Complex.ofReal_zero]

theorem chiral_diracCurrent (q : ℝ) (A : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    {Ψ : DiracField n} (hc : Chiral s Ψ) :
    diracCurrent q A Ψ = 0 := by
  rw [hc.eq_pack]
  funext a x
  simp only [diracCurrent, chiralLinkCurrent, pack, Pi.zero_apply, pauli_smul,
    pairInner_smul_left, pairInner_smul_right, show star (s : ℂ) = s by simp]
  rw [← mul_assoc (s : ℂ) (s : ℂ), sign_sq hs, one_mul]
  ring_nf

theorem chiral_current (r q : ℝ) (A : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    {Ψ : DiracField n} (hc : Chiral s Ψ) :
    diracWilsonCurrent r q A Ψ = (s*r) • orbital q A Ψ := by
  funext a x
  rw [diracWilsonCurrent, chiral_diracCurrent q A hs hc, Pi.zero_apply, Pi.zero_apply,
    zero_add, wilsonLink_chiral r q A hc]
  rfl

theorem all_directions_zero_iff (r q : ℝ) (A : LinkArray n)
    {s : ℝ} (hs : s ^ 2 = 1) {Ψ : DiracField n} (hc : Chiral s Ψ) :
    (∀ D, innerD Ψ (dH r q A D Ψ) = 0) ↔ r = 0 ∨ q = 0 ∨ orbital q A Ψ = 0 := by
  constructor
  · intro h
    rcases (chiral_dH_zero_iff r q A _ hs hc).mp (h (orbital q A Ψ)) with hr | hq | h0
    · exact Or.inl hr
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr ((linkPower_eq_zero_iff _).mp h0))
  · intro h D
    apply (chiral_dH_zero_iff r q A D hs hc).mpr
    rcases h with hr | hq | ho
    · exact Or.inl hr
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (by simp [ho, linkSum]))

end SeedCore.V5.B7Wilson
