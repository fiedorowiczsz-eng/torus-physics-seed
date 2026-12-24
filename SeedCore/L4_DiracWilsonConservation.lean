import SeedCore.L4_DiracWilsonMaxwell

/-!
# SeedCore.L4_DiracWilsonConservation — Świadkowie nietrywialni, zachowanie energii i kowariancja dynamiki

Domyka uwagi audytowe z Fali 1 (`02_RAPORT_FALA1_KOMPILACJA.txt`) dla sprzężonego układu
Diraca–Wilsona–Maxwella (`DiracMaxwellDynamics`) na kanonicznej kracie `Sites n`:
1. **Nietrywialni, jawni świadkowie rozwiązania `DiracMaxwellDynamics`:**
   - `vacuum_witness` (`Ψ = 0, A = 0, E = 0`),
   - `restFrame_positive_witness`: niezerowy fermion spoczynkowy o dodatniej energii
     `Ψ(t, x) = (rot (-m * t) • u, rot (-m * t) • u)`, `A = 0`, `E = 0`
     z niezerową gęstością `2 * normSq u`, zerowym prądem `diracWilsonCurrent = 0`,
     spełnionym więzem Gaussa `gaussDW = 0` i energią `2 * m * |Sites n| * normSq u`,
   - `restFrame_negative_witness`: gałąź antycząstkowa o ujemnej energii
     `Ψ(t, x) = (rot (m * t) • u, -(rot (m * t) • u))` z energią `-2 * m * |Sites n| * normSq u`.
2. **Zachowanie całkowitej normy fermionowej (`totalNorm_conserved`):**
   `∂_t (∑ x, diracDensity (Ψ t x)) = 0`.
3. **Dokładny rozkład energii materii na łącza i prawo wariacyjne prądu (`matterEnergy_eq_linkDecomp`, `matterEnergy_work`):**
   `∂_A matterEnergy = -q J^{DW}`, a wzdłuż `DiracMaxwellDynamics`
   `∂_t matterEnergy = +q ⟨E, J^{DW}⟩`.
4. **Ścisłe zachowanie całkowitej energii sprzężonej (`totalEnergy_conserved`):**
   `∂_t (emEnergy + matterEnergy) = 0` — formalnie potwierdza zgodność znaków
   w równaniach Maxwella–Ampère'a, Faradaya i prądzie Diraca–Wilsona `J^{DW} = J^D + J^W`.
5. **Pełna kowariancja cechowania `U(1)` całej dynamiki (`dynamics_gauge_covariant`):**
   transformacja `(Ψ, A, E) ↦ (gaugeSpinor q h Ψ, gaugeLinks h A, E)` przeprowadza
   rozwiązania `DiracMaxwellDynamics` w rozwiązania o niezmienniczym prądzie, energii i więzie Gaussa.

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L4_DiracWilsonConservation

open SeedCore L0_Seed SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedAlternatives hiding pauli
open scoped BigOperators

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Pochodne fazy `rot` i łączy `gridLink` -/

theorem rot_eq_cos_sin (θ : ℝ) :
    rot θ = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  unfold rot
  ring

theorem hasDerivAt_rot (θ : ℝ) :
    HasDerivAt rot (Complex.I * rot θ) θ := by
  have hfun : rot = fun t : ℝ => (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) :=
    funext rot_eq_cos_sin
  rw [hfun]
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) ((-Real.sin θ : ℝ) : ℂ) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) ((Real.cos θ : ℝ) : ℂ) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)
  refine (hc.add (hs.const_mul Complex.I)).congr_deriv ?_
  simp only [Complex.ofReal_neg]
  linear_combination -(Real.sin θ : ℂ) * Complex.I_sq

omit [∀ a, NeZero (n a)] in
theorem hasDerivAt_gridLink (q : ℝ) {A : ℝ → LinkArray n} {dA : ℝ} {t : ℝ}
    (a : Fin 3) (x : Sites n) (hA : HasDerivAt (fun s => A s a x) dA t) :
    HasDerivAt (fun s => gridLink q (A s) a x)
      (((q * dA : ℝ) : ℂ) * Complex.I * gridLink q (A t) a x) t := by
  have hfun : (fun s => gridLink q (A s) a x) = fun s => rot (q * A s a x) := by
    funext s
    unfold gridLink
    exact fourierPhase_eq _
  rw [hfun]
  have hcomp := (hasDerivAt_rot (q * A t a x)).scomp t (hA.const_mul q)
  refine hcomp.congr_deriv ?_
  rw [Complex.real_smul]
  unfold gridLink
  rw [fourierPhase_eq]
  ring

omit [∀ a, NeZero (n a)] in
theorem hasDerivAt_star_gridLink (q : ℝ) {A : ℝ → LinkArray n} {dA : ℝ} {t : ℝ}
    (a : Fin 3) (x : Sites n) (hA : HasDerivAt (fun s => A s a x) dA t) :
    HasDerivAt (fun s => star (gridLink q (A s) a x))
      (-(((q * dA : ℝ) : ℂ) * Complex.I * star (gridLink q (A t) a x))) t := by
  have hcomp := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gridLink q a x hA)
  have hfun : (fun s => star (gridLink q (A s) a x)) =
      fun s => Complex.conjCLE (gridLink q (A s) a x) := rfl
  rw [hfun]
  refine hcomp.congr_deriv ?_
  change star (((q * dA : ℝ) : ℂ) * Complex.I * gridLink q (A t) a x) = _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem normSq_rot_smul (θ : ℝ) (u : SeedPair) :
    normSq (rot θ • u) = normSq u := by
  apply Complex.ofReal_injective
  rw [← pairInner_self, ← pairInner_self, pairInner_smul_left, pairInner_smul_right,
      ← mul_assoc, rot_star_mul_self, one_mul]

/-! ### 2. Nietrywialni świadkowie rozwiązania `DiracMaxwellDynamics` -/

omit [∀ a, NeZero (n a)] in
theorem gridLink_zero (q : ℝ) (a : Fin 3) (x : Sites n) :
    gridLink q (0 : LinkArray n) a x = 1 := by
  unfold gridLink
  simp only [Pi.zero_apply, mul_zero, arc_zero]

theorem flux_zero (a b : Fin 3) (x : Sites n) :
    flux (0 : LinkArray n) a b x = 0 := by
  unfold flux
  simp

theorem magnetic_zero (a : Fin 3) (x : Sites n) :
    magnetic (0 : LinkArray n) a x = 0 := by
  unfold magnetic coDiv diff flux
  simp

private theorem weylKin_const_zero (s q : ℝ) (v : SeedPair) (x : Sites n) :
    weylKin s q 0 (fun _ => v) x = 0 := by
  unfold weylKin
  refine Finset.sum_eq_zero fun a _ => ?_
  have hcov : covDiff q 0 a (fun _ => v) x = 0 := by
    unfold covDiff
    simp [gridLink_zero]
  rw [hcov]
  have hp0 : pauli a 0 = 0 := by
    have h := pauli_sub a v v
    rw [sub_self, sub_self] at h
    exact h
  rw [hp0, smul_zero]

private theorem wilsonLap_const_zero (q : ℝ) (v : SeedPair) (x : Sites n) :
    wilsonLap q 0 (fun _ => v) x = 0 := by
  unfold wilsonLap
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [gridLink_zero, star_one, one_smul, two_smul]
  abel

private theorem diracWilsonH_const_zero (m r q : ℝ) (u v : SeedPair) (x : Sites n) :
    diracWilsonH m r q 0 (fun _ => (u, v)) x = ((m : ℂ) • v, (m : ℂ) • u) := by
  apply Prod.ext
  · simp only [diracWilsonH, massWilsonOp, weylKin_const_zero, wilsonLap_const_zero,
      smul_zero, zero_add, add_zero]
  · simp only [diracWilsonH, massWilsonOp, weylKin_const_zero, wilsonLap_const_zero,
      smul_zero, zero_add, add_zero]

/-- Świadek próżniowy: `Ψ = 0, A = 0, E = 0` spełnia `DiracMaxwellDynamics` i `gaussDW = 0`. -/
theorem vacuum_witness (m r q : ℝ) :
    DiracMaxwellDynamics (n := n) m r q (fun _ _ => (0, 0)) (fun _ => 0) (fun _ => 0) ∧
    (∀ _t : ℝ, gaussDW q (fun _ => 0) (fun _ => (0, 0)) (0 : LinkArray n) = 0) ∧
    (∀ _t : ℝ, totalEnergy m r q (fun _ => (0, 0)) (0 : LinkArray n) (0 : LinkArray n) = 0) := by
  have hH (x : Sites n) : diracWilsonH m r q 0 (fun _ => (0, 0)) x = (0, 0) := by
    rw [diracWilsonH_const_zero, smul_zero]
  have hJ (a : Fin 3) (x : Sites n) : diracWilsonCurrent r q 0 (fun _ => (0, 0)) a x = 0 := by
    simp [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
      pairInner, pauli]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t x
    rw [hH x]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero]
    exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0, hasDerivAt_const t 0, hasDerivAt_const t 0⟩
  · intro t a x
    simp only [Pi.zero_apply, neg_zero]
    exact hasDerivAt_const t 0
  · intro t a x
    rw [magnetic_zero, hJ, mul_zero, sub_zero]
    exact hasDerivAt_const t 0
  · intro _
    funext x
    simp [gaussDW, divergence, diff, diracDensity, normSq]
  · intro _
    simp [totalEnergy, emEnergy, matterEnergy, hH, flux_zero, diracInner, pairInner]

/-- Niezerowe pole spoczynkowe o dodatniej energii: `Ψ(t, x) = (e^{-i m t} u, e^{-i m t} u)`. -/
def restPosPsi (m : ℝ) (u : SeedPair) (t : ℝ) : DiracField n :=
  fun _ => (rot (-m * t) • u, rot (-m * t) • u)

/-- Niezerowe pole spoczynkowe o ujemnej energii (antycząstka): `Ψ(t, x) = (e^{i m t} u, -e^{i m t} u)`. -/
def restNegPsi (m : ℝ) (u : SeedPair) (t : ℝ) : DiracField n :=
  fun _ => (rot (m * t) • u, -(rot (m * t) • u))

private theorem hasDerivAt_rot_mul (ω : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s => rot (ω * s) * z) (Complex.I * (ω : ℂ) * (rot (ω * t) * z)) t := by
  have h1 := ((hasDerivAt_rot (ω * t)).scomp t ((hasDerivAt_id t).const_mul ω)).mul_const z
  refine h1.congr_deriv ?_
  rw [Complex.real_smul]
  ring_nf

/-- **Świadek nietrywialny 1 (masywny fermion w spoczynku, dodatnia energia):**
dla dowolnych `m, r, q : ℝ` i `u : SeedPair` pole `restPosPsi m u` z `A = 0, E = 0`
jest dokładnym rozwiązaniem pełnego układu `DiracMaxwellDynamics` z zerowym prądem,
spełnionym więzem Gaussa i energią `2 * m * |Sites n| * normSq u`. -/
theorem restFrame_positive_witness (m r q : ℝ) (u : SeedPair) :
    DiracMaxwellDynamics (n := n) m r q (restPosPsi m u) (fun _ => 0) (fun _ => 0) ∧
    (∀ t, diracWilsonCurrent r q 0 (restPosPsi (n := n) m u t) = 0) ∧
    (∀ t, gaussDW q (fun _ => 2 * normSq u) (restPosPsi (n := n) m u t) 0 = 0) ∧
    (∀ t, totalEnergy m r q (restPosPsi (n := n) m u t) 0 0 =
      2 * m * (Fintype.card (Sites n) : ℝ) * normSq u) := by
  have hH (t : ℝ) (x : Sites n) :
      diracWilsonH m r q 0 (restPosPsi m u t) x =
        ((m : ℂ) • (rot (-m * t) • u), (m : ℂ) • (rot (-m * t) • u)) :=
    diracWilsonH_const_zero m r q _ _ x
  have hJ (t : ℝ) : diracWilsonCurrent r q 0 (restPosPsi (n := n) m u t) = 0 := by
    funext a x
    simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent, restPosPsi,
      gridLink_zero, star_one, one_smul, Pi.zero_apply, pairInner_self]
    rw [← Complex.ofReal_add, Complex.ofReal_im]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, hJ, ?_, ?_⟩
  · intro t x
    rw [hH t x]
    have h1 := hasDerivAt_rot_mul (-m) u.1 t
    have h2 := hasDerivAt_rot_mul (-m) u.2 t
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine h1.congr_deriv ?_
      simp only [Prod.smul_fst, smul_eq_mul, Complex.ofReal_neg]
      ring
    · refine h2.congr_deriv ?_
      simp only [Prod.smul_snd, smul_eq_mul, Complex.ofReal_neg]
      ring
    · refine h1.congr_deriv ?_
      simp only [Prod.smul_fst, smul_eq_mul, Complex.ofReal_neg]
      ring
    · refine h2.congr_deriv ?_
      simp only [Prod.smul_snd, smul_eq_mul, Complex.ofReal_neg]
      ring
  · intro t a x
    simp only [Pi.zero_apply, neg_zero]
    exact hasDerivAt_const t 0
  · intro t a x
    rw [magnetic_zero, hJ t]
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    exact hasDerivAt_const t 0
  · intro t
    funext x
    have hdiv : divergence (0 : LinkArray n) x = 0 := by simp [divergence, diff]
    simp only [gaussDW, diracDensity, restPosPsi, normSq_rot_smul, hdiv, Pi.zero_apply]
    ring
  · intro t
    unfold totalEnergy emEnergy matterEnergy
    simp only [Pi.zero_apply, flux_zero, hH t, diracInner, restPosPsi,
      pairInner_smul_right, pairInner_self, normSq_rot_smul]
    have hre : ((m : ℂ) * (normSq u : ℂ) + (m : ℂ) * (normSq u : ℂ)).re = 2 * m * normSq u := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [hre, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_pow two_ne_zero,
      add_zero]
    ring

/-- **Świadek nietrywialny 2 (gałąź antycząstkowa w spoczynku, ujemna energia):**
`restNegPsi m u` z `A = 0, E = 0` jest dokładnym rozwiązaniem `DiracMaxwellDynamics`
z energią `-2 * m * |Sites n| * normSq u`. -/
theorem restFrame_negative_witness (m r q : ℝ) (u : SeedPair) :
    DiracMaxwellDynamics (n := n) m r q (restNegPsi m u) (fun _ => 0) (fun _ => 0) ∧
    (∀ t, diracWilsonCurrent r q 0 (restNegPsi (n := n) m u t) = 0) ∧
    (∀ t, totalEnergy m r q (restNegPsi (n := n) m u t) 0 0 =
      -(2 * m * (Fintype.card (Sites n) : ℝ) * normSq u)) := by
  have hH (t : ℝ) (x : Sites n) :
      diracWilsonH m r q 0 (restNegPsi m u t) x =
        (-((m : ℂ) • (rot (m * t) • u)), (m : ℂ) • (rot (m * t) • u)) := by
    show diracWilsonH m r q 0 (fun _ => (rot (m * t) • u, -(rot (m * t) • u))) x = _
    rw [diracWilsonH_const_zero, smul_neg]
  have hJ (t : ℝ) : diracWilsonCurrent r q 0 (restNegPsi (n := n) m u t) = 0 := by
    funext a x
    have hnegP (v w : SeedPair) : pairInner (-v) (-w) = pairInner v w := by
      simp only [pairInner, Prod.fst_neg, Prod.snd_neg, star_neg]
      ring
    have hnegR (v w : SeedPair) : pairInner v (-w) = -pairInner v w := by
      simp only [pairInner, Prod.fst_neg, Prod.snd_neg]
      ring
    have hnegL (v w : SeedPair) : pairInner (-v) w = -pairInner v w := by
      simp only [pairInner, Prod.fst_neg, Prod.snd_neg, star_neg]
      ring
    simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent, restNegPsi,
      gridLink_zero, star_one, one_smul, Pi.zero_apply, pauli_neg]
    rw [hnegP, hnegR, hnegL, pairInner_self]
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, hJ, ?_⟩
  · intro t x
    rw [hH t x]
    have h1 := hasDerivAt_rot_mul m u.1 t
    have h2 := hasDerivAt_rot_mul m u.2 t
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine h1.congr_deriv ?_
      simp only [Prod.fst_neg, Prod.smul_fst, smul_eq_mul]
      ring
    · refine h2.congr_deriv ?_
      simp only [Prod.snd_neg, Prod.smul_snd, smul_eq_mul]
      ring
    · refine h1.neg.congr_deriv ?_
      simp only [Prod.smul_fst, smul_eq_mul]
      ring
    · refine h2.neg.congr_deriv ?_
      simp only [Prod.smul_snd, smul_eq_mul]
      ring
  · intro t a x
    simp only [Pi.zero_apply, neg_zero]
    exact hasDerivAt_const t 0
  · intro t a x
    rw [magnetic_zero, hJ t]
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    exact hasDerivAt_const t 0
  · intro t
    unfold totalEnergy emEnergy matterEnergy
    simp only [Pi.zero_apply, flux_zero, hH t, diracInner, restNegPsi]
    have hterm :
        (pairInner (rot (m * t) • u) (-((m : ℂ) • (rot (m * t) • u))) +
         pairInner (-(rot (m * t) • u)) ((m : ℂ) • (rot (m * t) • u))).re =
        -(2 * m * normSq u) := by
      have h1 : pairInner (rot (m * t) • u) (-((m : ℂ) • (rot (m * t) • u))) =
          -((m : ℂ) * (normSq u : ℂ)) := by
        simp only [pairInner, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have := pairInner_self (rot (m * t) • u)
        rw [normSq_rot_smul] at this
        simp only [pairInner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
        linear_combination -(m : ℂ) * this
      have h2 : pairInner (-(rot (m * t) • u)) ((m : ℂ) • (rot (m * t) • u)) =
          -((m : ℂ) * (normSq u : ℂ)) := by
        simp only [pairInner, Prod.fst_neg, Prod.snd_neg, star_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have := pairInner_self (rot (m * t) • u)
        rw [normSq_rot_smul] at this
        simp only [pairInner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
        linear_combination -(m : ℂ) * this
      rw [h1, h2]
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_pow two_ne_zero,
      add_zero]
    ring

/-! ### 3. Zachowanie całkowitej normy fermionowej -/

theorem totalNorm_conserved_rate (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (t : ℝ) :
    HasDerivAt (fun s => ∑ x : Sites n, diracDensity (Ψ s x)) 0 t := by
  have hsum : HasDerivAt (fun s => ∑ x : Sites n, diracDensity (Ψ s x))
      (∑ x : Sites n, 2 * (diracInner (Ψ t x) (diracWilsonH m r q (A t) (Ψ t) x)).im) t :=
    HasDerivAt.fun_sum fun x _ => diracDensity_rate m r q Ψ A E hDyn t x
  refine hsum.congr_deriv ?_
  have hneg :
      (∑ x : Sites n, 2 * (diracInner (Ψ t x) (diracWilsonH m r q (A t) (Ψ t) x)).im) =
      -(∑ x : Sites n, divergence (diracWilsonCurrent r q (A t) (Ψ t)) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    linarith [diracWilson_local_continuity m r q (A t) (Ψ t) x]
  rw [hneg, divergence_sum, neg_zero]

theorem totalNorm_conserved (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (u v : ℝ) :
    (∑ x : Sites n, diracDensity (Ψ u x)) = ∑ x : Sites n, diracDensity (Ψ v x) :=
  is_const_of_deriv_eq_zero
    (fun s => (totalNorm_conserved_rate m r q Ψ A E hDyn s).differentiableAt)
    (fun s => (totalNorm_conserved_rate m r q Ψ A E hDyn s).deriv) u v

/-! ### 4. Rozkład energii materii na łącza i zachowanie całkowitej energii -/

/-- Lokalna część masowo-Wilsonowska energii materii (niezależna od pola łączy `A`). -/
def localMassEnergy (m r : ℝ) (Ψ : DiracField n) : ℝ :=
  ∑ x : Sites n, (m + 3 * r) * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re

/-- Zespolony współczynnik łącza `(a, x)` w energii materii `H_{DW}`. -/
def linkCoeff (r : ℝ) (Ψ : DiracField n) (a : Fin 3) (x : Sites n) : ℂ :=
  (-Complex.I) * pairInner (Ψ x).1 (pauli a (Ψ (after a x)).1) +
  Complex.I * pairInner (Ψ x).2 (pauli a (Ψ (after a x)).2) -
  (r : ℂ) * (pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1)

/-- Dokładna tożsamość prądu wariacyjnego na łączu: `Re (-i U^* linkCoeff) = -J^{DW}`. -/
theorem linkCoeff_current_identity (r q : ℝ) (A : LinkArray n) (Ψ : DiracField n)
    (a : Fin 3) (x : Sites n) :
    ((-Complex.I) * star (gridLink q A a x) * linkCoeff r Ψ a x).re =
      -diracWilsonCurrent r q A Ψ a x := by
  let U : ℂ := star (gridLink q A a x)
  let zL : ℂ := pairInner (Ψ x).1 (pauli a (Ψ (after a x)).1)
  let zR : ℂ := pairInner (Ψ x).2 (pauli a (Ψ (after a x)).2)
  let w : ℂ := pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1
  have hJ : diracWilsonCurrent r q A Ψ a x =
      (U * zL).re - (U * zR).re + r * (U * w).im := by
    unfold diracWilsonCurrent diracCurrent chiralLinkCurrent wilsonLinkCurrent
    have hL : pairInner (Ψ x).1 (pauli a (U • (Ψ (after a x)).1)) = U * zL := by
      rw [pauli_smul, pairInner_smul_right]
    have hR : pairInner (Ψ x).2 (pauli a (U • (Ψ (after a x)).2)) = U * zR := by
      rw [pauli_smul, pairInner_smul_right]
    have hW : pairInner (Ψ x).1 (U • (Ψ (after a x)).2) +
        pairInner (Ψ x).2 (U • (Ψ (after a x)).1) = U * w := by
      rw [pairInner_smul_right, pairInner_smul_right, ← mul_add]
    change 1 * (pairInner (Ψ x).1 (pauli a (U • (Ψ (after a x)).1))).re +
      (-1) * (pairInner (Ψ x).2 (pauli a (U • (Ψ (after a x)).2))).re +
      r * (pairInner (Ψ x).1 (U • (Ψ (after a x)).2) +
           pairInner (Ψ x).2 (U • (Ψ (after a x)).1)).im = _
    rw [hL, hR, hW]
    ring
  have hLHS : (-Complex.I) * U * linkCoeff r Ψ a x =
      -(U * zL) + (U * zR) + Complex.I * (r : ℂ) * (U * w) := by
    change (-Complex.I) * U * ((-Complex.I) * zL + Complex.I * zR - (r : ℂ) * w) = _
    linear_combination (U * zL - U * zR) * Complex.I_sq
  rw [hJ, hLHS]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Dokładny rozkład energii materii `H_{DW}` na część lokalną oraz sumę po łączach `(a, x)`. -/
theorem matterEnergy_eq_linkDecomp (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    matterEnergy m r q A Ψ =
      localMassEnergy m r Ψ +
      ∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q A a x) * linkCoeff r Ψ a x).re := by
  have hWeyl (s : ℝ) (ψ : Sites n → SeedPair) :
      (∑ x : Sites n, (pairInner (ψ x) (weylKin s q A ψ x)).re) =
      ∑ a : Fin 3, ∑ x : Sites n,
        ((-(s : ℂ) * Complex.I) * star (gridLink q A a x) *
          pairInner (ψ x) (pauli a (ψ (after a x)))).re := by
    have hExp : (∑ x : Sites n, (pairInner (ψ x) (weylKin s q A ψ x)).re) =
        ∑ a : Fin 3, ∑ x : Sites n,
          (pairInner (ψ x) ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a ψ x))).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold weylKin
      simp only [Fin.sum_univ_three, pairInner_add_right, Complex.add_re]
    rw [hExp]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hSplit :
        (∑ x : Sites n, (pairInner (ψ x) ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a ψ x))).re) =
        (∑ x : Sites n, ((-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ * star (gridLink q A a x) *
          pairInner (ψ x) (pauli a (ψ (after a x)))).re) -
        (∑ x : Sites n, ((-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ * gridLink q A a (before a x) *
          pairInner (ψ x) (pauli a (ψ (before a x)))).re) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold covDiff
      rw [pauli_smul, pauli_sub, pauli_smul, pauli_smul,
          pairInner_smul_right, pairInner_smul_right, pairInner_sub_right,
          pairInner_smul_right, pairInner_smul_right]
      have heq : (-(s : ℂ) * Complex.I) * ((2 : ℂ)⁻¹ *
          (star (gridLink q A a x) * pairInner (ψ x) (pauli a (ψ (after a x))) -
           gridLink q A a (before a x) * pairInner (ψ x) (pauli a (ψ (before a x))))) =
          (-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ * star (gridLink q A a x) *
            pairInner (ψ x) (pauli a (ψ (after a x))) -
          (-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ * gridLink q A a (before a x) *
            pairInner (ψ x) (pauli a (ψ (before a x))) := by ring
      rw [heq, Complex.sub_re]
    have hShift :
        (∑ x : Sites n, ((-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ * gridLink q A a (before a x) *
          pairInner (ψ x) (pauli a (ψ (before a x)))).re) =
        -(∑ x : Sites n, ((-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ * star (gridLink q A a x) *
          pairInner (ψ x) (pauli a (ψ (after a x)))).re) := by
      rw [← Equiv.sum_comp (translation (n := n) a), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ((-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ * gridLink q A a (before a (after a x)) *
        pairInner (ψ (after a x)) (pauli a (ψ (before a (after a x))))).re = _
      rw [before_after, pauli_hermitian, ← pairInner_conj (ψ x) (pauli a (ψ (after a x)))]
      have hconj :
          star ((-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ * star (gridLink q A a x) *
            pairInner (ψ x) (pauli a (ψ (after a x)))) =
          -((((-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ * gridLink q A a x *
            star (pairInner (ψ x) (pauli a (ψ (after a x))))))) := by
        simp only [star_mul, star_neg, star_inv₀, star_ofNat,
          Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
        ring
      have hre := congrArg Complex.re hconj
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre ⊢
      linarith
    rw [hSplit, hShift, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.add_re]
    congr 1
    ring
  have hWilson :
      (∑ x : Sites n, (((r / 2 : ℝ) : ℂ) *
        (pairInner (Ψ x).1 (wilsonLap q A (fun y => (Ψ y).2) x) +
         pairInner (Ψ x).2 (wilsonLap q A (fun y => (Ψ y).1) x))).re) =
      (∑ x : Sites n, (3 * r) * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re) +
      ∑ a : Fin 3, ∑ x : Sites n,
        (-(r : ℂ) * star (gridLink q A a x) *
          (pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1)).re := by
    have hExp :
        (∑ x : Sites n, (((r / 2 : ℝ) : ℂ) *
          (pairInner (Ψ x).1 (wilsonLap q A (fun y => (Ψ y).2) x) +
           pairInner (Ψ x).2 (wilsonLap q A (fun y => (Ψ y).1) x))).re) =
        ∑ a : Fin 3, ∑ x : Sites n,
          (((r / 2 : ℝ) : ℂ) *
            (pairInner (Ψ x).1 ((2 : ℂ) • (Ψ x).2 - star (gridLink q A a x) • (Ψ (after a x)).2 -
              gridLink q A a (before a x) • (Ψ (before a x)).2) +
             pairInner (Ψ x).2 ((2 : ℂ) • (Ψ x).1 - star (gridLink q A a x) • (Ψ (after a x)).1 -
              gridLink q A a (before a x) • (Ψ (before a x)).1))).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold wilsonLap
      simp only [Fin.sum_univ_three, pairInner_add_right, mul_add, Complex.add_re]
      ring
    have hAxis (a : Fin 3) :
        (∑ x : Sites n,
          (((r / 2 : ℝ) : ℂ) *
            (pairInner (Ψ x).1 ((2 : ℂ) • (Ψ x).2 - star (gridLink q A a x) • (Ψ (after a x)).2 -
              gridLink q A a (before a x) • (Ψ (before a x)).2) +
             pairInner (Ψ x).2 ((2 : ℂ) • (Ψ x).1 - star (gridLink q A a x) • (Ψ (after a x)).1 -
              gridLink q A a (before a x) • (Ψ (before a x)).1))).re) =
        (∑ x : Sites n, r * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re) +
        (∑ x : Sites n, (-(r : ℂ) * star (gridLink q A a x) *
          (pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1)).re) := by
      have hSplit :
          (∑ x : Sites n,
            (((r / 2 : ℝ) : ℂ) *
              (pairInner (Ψ x).1 ((2 : ℂ) • (Ψ x).2 - star (gridLink q A a x) • (Ψ (after a x)).2 -
                gridLink q A a (before a x) • (Ψ (before a x)).2) +
               pairInner (Ψ x).2 ((2 : ℂ) • (Ψ x).1 - star (gridLink q A a x) • (Ψ (after a x)).1 -
                gridLink q A a (before a x) • (Ψ (before a x)).1))).re) =
          (∑ x : Sites n, r * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re) -
          (∑ x : Sites n, (((r / 2 : ℝ) : ℂ) * star (gridLink q A a x) *
            (pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1)).re) -
          (∑ x : Sites n, (((r / 2 : ℝ) : ℂ) * gridLink q A a (before a x) *
            (pairInner (Ψ x).1 (Ψ (before a x)).2 + pairInner (Ψ x).2 (Ψ (before a x)).1)).re) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [pairInner_sub_right, pairInner_smul_right]
        have heq :
            ((r / 2 : ℝ) : ℂ) *
              ((2 : ℂ) * pairInner (Ψ x).1 (Ψ x).2 -
                star (gridLink q A a x) * pairInner (Ψ x).1 (Ψ (after a x)).2 -
                gridLink q A a (before a x) * pairInner (Ψ x).1 (Ψ (before a x)).2 +
              ((2 : ℂ) * pairInner (Ψ x).2 (Ψ x).1 -
                star (gridLink q A a x) * pairInner (Ψ x).2 (Ψ (after a x)).1 -
                gridLink q A a (before a x) * pairInner (Ψ x).2 (Ψ (before a x)).1)) =
            (r : ℂ) * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1) -
            ((r / 2 : ℝ) : ℂ) * star (gridLink q A a x) *
              (pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1) -
            ((r / 2 : ℝ) : ℂ) * gridLink q A a (before a x) *
              (pairInner (Ψ x).1 (Ψ (before a x)).2 + pairInner (Ψ x).2 (Ψ (before a x)).1) := by
          push_cast
          ring
        rw [heq, Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hShift :
          (∑ x : Sites n, (((r / 2 : ℝ) : ℂ) * gridLink q A a (before a x) *
            (pairInner (Ψ x).1 (Ψ (before a x)).2 + pairInner (Ψ x).2 (Ψ (before a x)).1)).re) =
          (∑ x : Sites n, (((r / 2 : ℝ) : ℂ) * star (gridLink q A a x) *
            (pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1)).re) := by
        rw [← Equiv.sum_comp (translation (n := n) a)]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (((r / 2 : ℝ) : ℂ) * gridLink q A a (before a (after a x)) *
          (pairInner (Ψ (after a x)).1 (Ψ (before a (after a x))).2 +
           pairInner (Ψ (after a x)).2 (Ψ (before a (after a x))).1)).re = _
        rw [before_after, ← pairInner_conj (Ψ x).2 (Ψ (after a x)).1,
            ← pairInner_conj (Ψ x).1 (Ψ (after a x)).2]
        have hconj :
            star (((r / 2 : ℝ) : ℂ) * star (gridLink q A a x) *
              (pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1)) =
            ((r / 2 : ℝ) : ℂ) * gridLink q A a x *
              (star (pairInner (Ψ x).2 (Ψ (after a x)).1) +
               star (pairInner (Ψ x).1 (Ψ (after a x)).2)) := by
          simp only [star_mul, star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
          ring
        have hre := congrArg Complex.re hconj
        simp only [Complex.star_def, Complex.conj_re] at hre
        exact hre.symm
      rw [hSplit, hShift, sub_sub, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.add_re, ← Complex.neg_re]
      congr 1
      push_cast
      ring
    rw [hExp]
    simp_rw [hAxis]
    rw [Finset.sum_add_distrib, Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  have hMatterSplit :
      matterEnergy m r q A Ψ =
        (∑ x : Sites n, (pairInner (Ψ x).1 (weylKin 1 q A (fun y => (Ψ y).1) x)).re) +
        (∑ x : Sites n, (pairInner (Ψ x).2 (weylKin (-1) q A (fun y => (Ψ y).2) x)).re) +
        (∑ x : Sites n, m * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re) +
        (∑ x : Sites n, (((r / 2 : ℝ) : ℂ) *
          (pairInner (Ψ x).1 (wilsonLap q A (fun y => (Ψ y).2) x) +
           pairInner (Ψ x).2 (wilsonLap q A (fun y => (Ψ y).1) x))).re) := by
    unfold matterEnergy
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have heq :
        diracInner (Ψ x) (diracWilsonH m r q A Ψ x) =
          pairInner (Ψ x).1 (weylKin 1 q A (fun y => (Ψ y).1) x) +
          pairInner (Ψ x).2 (weylKin (-1) q A (fun y => (Ψ y).2) x) +
          (m : ℂ) * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1) +
          ((r / 2 : ℝ) : ℂ) *
            (pairInner (Ψ x).1 (wilsonLap q A (fun y => (Ψ y).2) x) +
             pairInner (Ψ x).2 (wilsonLap q A (fun y => (Ψ y).1) x)) := by
      simp only [diracInner, diracWilsonH, massWilsonOp, pairInner_add_right, pairInner_smul_right]
      ring
    rw [heq, Complex.add_re, Complex.add_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hMatterSplit, hWeyl 1, hWeyl (-1), hWilson]
  unfold localMassEnergy linkCoeff
  have hLoc :
      (∑ x : Sites n, m * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re) +
      (∑ x : Sites n, (3 * r) * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re) =
      ∑ x : Sites n, (m + 3 * r) * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hLinks :
      (∑ a : Fin 3, ∑ x : Sites n,
        ((-((1 : ℝ) : ℂ) * Complex.I) * star (gridLink q A a x) *
          pairInner (Ψ x).1 (pauli a (Ψ (after a x)).1)).re) +
      (∑ a : Fin 3, ∑ x : Sites n,
        ((-((-1 : ℝ) : ℂ) * Complex.I) * star (gridLink q A a x) *
          pairInner (Ψ x).2 (pauli a (Ψ (after a x)).2)).re) +
      (∑ a : Fin 3, ∑ x : Sites n,
        (-(r : ℂ) * star (gridLink q A a x) *
          (pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1)).re) =
      ∑ a : Fin 3, ∑ x : Sites n,
        (star (gridLink q A a x) *
          ((-Complex.I) * pairInner (Ψ x).1 (pauli a (Ψ (after a x)).1) +
           Complex.I * pairInner (Ψ x).2 (pauli a (Ψ (after a x)).2) -
           (r : ℂ) * (pairInner (Ψ x).1 (Ψ (after a x)).2 +
             pairInner (Ψ x).2 (Ψ (after a x)).1))).re := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.add_re, ← Complex.add_re]
    congr 1
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
    ring
  linarith [hLoc, hLinks]

private theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_pairInner {u v : ℝ → SeedPair} {du dv : SeedPair} {t : ℝ}
    (hu1 : HasDerivAt (fun s => (u s).1) du.1 t)
    (hu2 : HasDerivAt (fun s => (u s).2) du.2 t)
    (hv1 : HasDerivAt (fun s => (v s).1) dv.1 t)
    (hv2 : HasDerivAt (fun s => (v s).2) dv.2 t) :
    HasDerivAt (fun s => pairInner (u s) (v s))
      (pairInner du (v t) + pairInner (u t) dv) t := by
  have h := (hu1.star.mul hv1).add (hu2.star.mul hv2)
  refine h.congr_deriv ?_
  simp only [pairInner]
  ring

private theorem hasDerivAt_pauli (a : Fin 3) {u : ℝ → SeedPair} {du : SeedPair} {t : ℝ}
    (hu1 : HasDerivAt (fun s => (u s).1) du.1 t)
    (hu2 : HasDerivAt (fun s => (u s).2) du.2 t) :
    HasDerivAt (fun s => (pauli a (u s)).1) (pauli a du).1 t ∧
    HasDerivAt (fun s => (pauli a (u s)).2) (pauli a du).2 t := by
  fin_cases a
  · exact ⟨(hu1.const_mul 0).add (hu2.const_mul 1), (hu1.const_mul 1).add (hu2.const_mul 0)⟩
  · exact ⟨(hu1.const_mul 0).add (hu2.const_mul (-Complex.I)),
      (hu1.const_mul Complex.I).add (hu2.const_mul 0)⟩
  · exact ⟨(hu1.const_mul 1).add (hu2.const_mul 0), (hu1.const_mul 0).add (hu2.const_mul (-1))⟩

private theorem hasDerivAt_diracWilsonH_fixedA (m r q : ℝ) (A : LinkArray n)
    {Ψ : ℝ → DiracField n} {dΨ : DiracField n} {t : ℝ}
    (hΨ : ∀ x,
      HasDerivAt (fun s => (Ψ s x).1.1) (dΨ x).1.1 t ∧
      HasDerivAt (fun s => (Ψ s x).1.2) (dΨ x).1.2 t ∧
      HasDerivAt (fun s => (Ψ s x).2.1) (dΨ x).2.1 t ∧
      HasDerivAt (fun s => (Ψ s x).2.2) (dΨ x).2.2 t)
    (x : Sites n) :
    HasDerivAt (fun s => (diracWilsonH m r q A (Ψ s) x).1.1) (diracWilsonH m r q A dΨ x).1.1 t ∧
    HasDerivAt (fun s => (diracWilsonH m r q A (Ψ s) x).1.2) (diracWilsonH m r q A dΨ x).1.2 t ∧
    HasDerivAt (fun s => (diracWilsonH m r q A (Ψ s) x).2.1) (diracWilsonH m r q A dΨ x).2.1 t ∧
    HasDerivAt (fun s => (diracWilsonH m r q A (Ψ s) x).2.2) (diracWilsonH m r q A dΨ x).2.2 t := by
  have hKin (s_ch : ℝ) (ψ : ℝ → Sites n → SeedPair) (dψ : Sites n → SeedPair)
      (hψ : ∀ y, HasDerivAt (fun s => (ψ s y).1) (dψ y).1 t ∧
                 HasDerivAt (fun s => (ψ s y).2) (dψ y).2 t) :
      HasDerivAt (fun s => (weylKin s_ch q A (ψ s) x).1) (weylKin s_ch q A dψ x).1 t ∧
      HasDerivAt (fun s => (weylKin s_ch q A (ψ s) x).2) (weylKin s_ch q A dψ x).2 t := by
    have hAx (a : Fin 3) :
        HasDerivAt (fun s => ((-(s_ch : ℂ) * Complex.I) • pauli a (covDiff q A a (ψ s) x)).1)
          ((-(s_ch : ℂ) * Complex.I) • pauli a (covDiff q A a dψ x)).1 t ∧
        HasDerivAt (fun s => ((-(s_ch : ℂ) * Complex.I) • pauli a (covDiff q A a (ψ s) x)).2)
          ((-(s_ch : ℂ) * Complex.I) • pauli a (covDiff q A a dψ x)).2 t := by
      have hc1 : HasDerivAt (fun s => (covDiff q A a (ψ s) x).1) (covDiff q A a dψ x).1 t := by
        unfold covDiff
        exact (((hψ (after a x)).1.const_mul _).sub ((hψ (before a x)).1.const_mul _)).const_mul _
      have hc2 : HasDerivAt (fun s => (covDiff q A a (ψ s) x).2) (covDiff q A a dψ x).2 t := by
        unfold covDiff
        exact (((hψ (after a x)).2.const_mul _).sub ((hψ (before a x)).2.const_mul _)).const_mul _
      obtain ⟨hp1, hp2⟩ := hasDerivAt_pauli a hc1 hc2
      exact ⟨hp1.const_mul _, hp2.const_mul _⟩
    have hfst : (fun s => (weylKin s_ch q A (ψ s) x).1) =
        fun s => ∑ a : Fin 3, ((-(s_ch : ℂ) * Complex.I) • pauli a (covDiff q A a (ψ s) x)).1 := by
      funext s; unfold weylKin; exact Prod.fst_sum
    have hsnd : (fun s => (weylKin s_ch q A (ψ s) x).2) =
        fun s => ∑ a : Fin 3, ((-(s_ch : ℂ) * Complex.I) • pauli a (covDiff q A a (ψ s) x)).2 := by
      funext s; unfold weylKin; exact Prod.snd_sum
    constructor
    · rw [hfst]
      refine (HasDerivAt.fun_sum (fun a _ => (hAx a).1)).congr_deriv ?_
      unfold weylKin; exact Prod.fst_sum.symm
    · rw [hsnd]
      refine (HasDerivAt.fun_sum (fun a _ => (hAx a).2)).congr_deriv ?_
      unfold weylKin; exact Prod.snd_sum.symm
  have hMass (ψ : ℝ → Sites n → SeedPair) (dψ : Sites n → SeedPair)
      (hψ : ∀ y, HasDerivAt (fun s => (ψ s y).1) (dψ y).1 t ∧
                 HasDerivAt (fun s => (ψ s y).2) (dψ y).2 t) :
      HasDerivAt (fun s => (massWilsonOp m r q A (ψ s) x).1) (massWilsonOp m r q A dψ x).1 t ∧
      HasDerivAt (fun s => (massWilsonOp m r q A (ψ s) x).2) (massWilsonOp m r q A dψ x).2 t := by
    have hAx (a : Fin 3) :
        HasDerivAt (fun s => ((2 : ℂ) • ψ s x - star (gridLink q A a x) • ψ s (after a x) -
          gridLink q A a (before a x) • ψ s (before a x)).1)
          ((2 : ℂ) • dψ x - star (gridLink q A a x) • dψ (after a x) -
            gridLink q A a (before a x) • dψ (before a x)).1 t ∧
        HasDerivAt (fun s => ((2 : ℂ) • ψ s x - star (gridLink q A a x) • ψ s (after a x) -
          gridLink q A a (before a x) • ψ s (before a x)).2)
          ((2 : ℂ) • dψ x - star (gridLink q A a x) • dψ (after a x) -
            gridLink q A a (before a x) • dψ (before a x)).2 t :=
      ⟨(((hψ x).1.const_mul _).sub ((hψ (after a x)).1.const_mul _)).sub ((hψ (before a x)).1.const_mul _),
       (((hψ x).2.const_mul _).sub ((hψ (after a x)).2.const_mul _)).sub ((hψ (before a x)).2.const_mul _)⟩
    have hW1 : HasDerivAt (fun s => (wilsonLap q A (ψ s) x).1) (wilsonLap q A dψ x).1 t := by
      have hf : (fun s => (wilsonLap q A (ψ s) x).1) =
          fun s => ∑ a : Fin 3, ((2 : ℂ) • ψ s x - star (gridLink q A a x) • ψ s (after a x) -
            gridLink q A a (before a x) • ψ s (before a x)).1 := by
        funext s; unfold wilsonLap; exact Prod.fst_sum
      rw [hf]
      refine (HasDerivAt.fun_sum (fun a _ => (hAx a).1)).congr_deriv ?_
      unfold wilsonLap; exact Prod.fst_sum.symm
    have hW2 : HasDerivAt (fun s => (wilsonLap q A (ψ s) x).2) (wilsonLap q A dψ x).2 t := by
      have hf : (fun s => (wilsonLap q A (ψ s) x).2) =
          fun s => ∑ a : Fin 3, ((2 : ℂ) • ψ s x - star (gridLink q A a x) • ψ s (after a x) -
            gridLink q A a (before a x) • ψ s (before a x)).2 := by
        funext s; unfold wilsonLap; exact Prod.snd_sum
      rw [hf]
      refine (HasDerivAt.fun_sum (fun a _ => (hAx a).2)).congr_deriv ?_
      unfold wilsonLap; exact Prod.snd_sum.symm
    exact ⟨((hψ x).1.const_mul _).add (hW1.const_mul _),
           ((hψ x).2.const_mul _).add (hW2.const_mul _)⟩
  obtain ⟨kL1, kL2⟩ := hKin 1 (fun s y => (Ψ s y).1) (fun y => (dΨ y).1) (fun y => ⟨(hΨ y).1, (hΨ y).2.1⟩)
  obtain ⟨kR1, kR2⟩ := hKin (-1) (fun s y => (Ψ s y).2) (fun y => (dΨ y).2) (fun y => ⟨(hΨ y).2.2.1, (hΨ y).2.2.2⟩)
  obtain ⟨mL1, mL2⟩ := hMass (fun s y => (Ψ s y).2) (fun y => (dΨ y).2) (fun y => ⟨(hΨ y).2.2.1, (hΨ y).2.2.2⟩)
  obtain ⟨mR1, mR2⟩ := hMass (fun s y => (Ψ s y).1) (fun y => (dΨ y).1) (fun y => ⟨(hΨ y).1, (hΨ y).2.1⟩)
  exact ⟨kL1.add mL1, kL2.add mL2, kR1.add mR1, kR2.add mR2⟩

/-- Przy zamrożonym polu łączy `A₀` wariacja energii materii wzdłuż `∂_t Ψ = -i H_{DW}(A₀) Ψ`
znika tożsamościowo z hermitowskości `H_{DW}`. -/
theorem matterEnergy_psi_stationary (m r q : ℝ) (A₀ : LinkArray n)
    {Ψ : ℝ → DiracField n} {t : ℝ}
    (hΨ : ∀ x,
      HasDerivAt (fun s => (Ψ s x).1.1) (-Complex.I * (diracWilsonH m r q A₀ (Ψ t) x).1.1) t ∧
      HasDerivAt (fun s => (Ψ s x).1.2) (-Complex.I * (diracWilsonH m r q A₀ (Ψ t) x).1.2) t ∧
      HasDerivAt (fun s => (Ψ s x).2.1) (-Complex.I * (diracWilsonH m r q A₀ (Ψ t) x).2.1) t ∧
      HasDerivAt (fun s => (Ψ s x).2.2) (-Complex.I * (diracWilsonH m r q A₀ (Ψ t) x).2.2) t) :
    HasDerivAt (fun s => matterEnergy m r q A₀ (Ψ s)) 0 t := by
  let dΨ : DiracField n := fun x =>
    ((-Complex.I) • (diracWilsonH m r q A₀ (Ψ t) x).1,
     (-Complex.I) • (diracWilsonH m r q A₀ (Ψ t) x).2)
  have hΨ' : ∀ x,
      HasDerivAt (fun s => (Ψ s x).1.1) (dΨ x).1.1 t ∧
      HasDerivAt (fun s => (Ψ s x).1.2) (dΨ x).1.2 t ∧
      HasDerivAt (fun s => (Ψ s x).2.1) (dΨ x).2.1 t ∧
      HasDerivAt (fun s => (Ψ s x).2.2) (dΨ x).2.2 t := hΨ
  have hTerm (x : Sites n) :
      HasDerivAt (fun s => (diracInner (Ψ s x) (diracWilsonH m r q A₀ (Ψ s) x)).re)
        ((diracInner (dΨ x) (diracWilsonH m r q A₀ (Ψ t) x) +
          diracInner (Ψ t x) (diracWilsonH m r q A₀ dΨ x)).re) t := by
    obtain ⟨h11, h12, h21, h22⟩ := hΨ' x
    obtain ⟨hH11, hH12, hH21, hH22⟩ := hasDerivAt_diracWilsonH_fixedA (dΨ := dΨ) m r q A₀ hΨ' x
    have hp1 := hasDerivAt_pairInner (u := fun s => (Ψ s x).1)
      (v := fun s => (diracWilsonH m r q A₀ (Ψ s) x).1) (du := (dΨ x).1)
      (dv := (diracWilsonH m r q A₀ dΨ x).1) h11 h12 hH11 hH12
    have hp2 := hasDerivAt_pairInner (u := fun s => (Ψ s x).2)
      (v := fun s => (diracWilsonH m r q A₀ (Ψ s) x).2) (du := (dΨ x).2)
      (dv := (diracWilsonH m r q A₀ dΨ x).2) h21 h22 hH21 hH22
    refine (hasDerivAt_re (hp1.add hp2)).congr_deriv (congrArg Complex.re ?_)
    unfold diracInner
    ring
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hTerm x)
  refine hSum.congr_deriv ?_
  have hReSum :
      (∑ x : Sites n, (diracInner (dΨ x) (diracWilsonH m r q A₀ (Ψ t) x) +
        diracInner (Ψ t x) (diracWilsonH m r q A₀ dΨ x)).re) =
      (∑ x : Sites n, (diracInner (dΨ x) (diracWilsonH m r q A₀ (Ψ t) x)).re) +
      (∑ x : Sites n, (diracInner (Ψ t x) (diracWilsonH m r q A₀ dΨ x)).re) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Complex.add_re _ _
  have hHermRe :
      (∑ x : Sites n, (diracInner (Ψ t x) (diracWilsonH m r q A₀ dΨ x)).re) =
      ∑ x : Sites n, (diracInner (dΨ x) (diracWilsonH m r q A₀ (Ψ t) x)).re := by
    rw [← Complex.re_sum, ← Complex.re_sum, diracWilsonH_hermitian]
    have hconj :
        star (∑ x : Sites n, diracInner (dΨ x) (diracWilsonH m r q A₀ (Ψ t) x)) =
        ∑ x : Sites n, diracInner (diracWilsonH m r q A₀ (Ψ t) x) (dΨ x) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [diracInner, star_add, pairInner_conj]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  have hZeroEach (x : Sites n) :
      (diracInner (dΨ x) (diracWilsonH m r q A₀ (Ψ t) x)).re = 0 := by
    have heq : diracInner (dΨ x) (diracWilsonH m r q A₀ (Ψ t) x) =
        Complex.I * (diracDensity (diracWilsonH m r q A₀ (Ψ t) x) : ℂ) := by
      rw [← diracInner_self]
      show pairInner ((-Complex.I) • (diracWilsonH m r q A₀ (Ψ t) x).1)
            (diracWilsonH m r q A₀ (Ψ t) x).1 +
          pairInner ((-Complex.I) • (diracWilsonH m r q A₀ (Ψ t) x).2)
            (diracWilsonH m r q A₀ (Ψ t) x).2 =
        Complex.I * (pairInner (diracWilsonH m r q A₀ (Ψ t) x).1 (diracWilsonH m r q A₀ (Ψ t) x).1 +
          pairInner (diracWilsonH m r q A₀ (Ψ t) x).2 (diracWilsonH m r q A₀ (Ψ t) x).2)
      rw [pairInner_smul_left, pairInner_smul_left, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      ring
    rw [heq, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hReSum, hHermRe, ← two_mul, Finset.sum_eq_zero fun x _ => hZeroEach x, mul_zero]

/-- **Prawo pracy materii Diraca–Wilsona:**
wzdłuż `DiracMaxwellDynamics` tempo zmiany `matterEnergy` wynosi dokładnie `+q ⟨E, J^{DW}⟩`. -/
theorem matterEnergy_work (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (t : ℝ) :
    HasDerivAt (fun s => matterEnergy m r q (A s) (Ψ s))
      (q * ∑ a : Fin 3, ∑ x : Sites n, E t a x * diracWilsonCurrent r q (A t) (Ψ t) a x) t := by
  let dΨ : DiracField n := fun x =>
    ((-Complex.I) • (diracWilsonH m r q (A t) (Ψ t) x).1,
     (-Complex.I) • (diracWilsonH m r q (A t) (Ψ t) x).2)
  have hΨ' : ∀ x,
      HasDerivAt (fun s => (Ψ s x).1.1) (dΨ x).1.1 t ∧
      HasDerivAt (fun s => (Ψ s x).1.2) (dΨ x).1.2 t ∧
      HasDerivAt (fun s => (Ψ s x).2.1) (dΨ x).2.1 t ∧
      HasDerivAt (fun s => (Ψ s x).2.2) (dΨ x).2.2 t := hDyn.1 t
  have hLoc (x : Sites n) :
      HasDerivAt (fun s => (m + 3 * r) *
          (pairInner (Ψ s x).1 (Ψ s x).2 + pairInner (Ψ s x).2 (Ψ s x).1).re)
        ((m + 3 * r) * ((pairInner (dΨ x).1 (Ψ t x).2 + pairInner (Ψ t x).1 (dΨ x).2) +
          (pairInner (dΨ x).2 (Ψ t x).1 + pairInner (Ψ t x).2 (dΨ x).1)).re) t := by
    obtain ⟨h11, h12, h21, h22⟩ := hΨ' x
    have h1 := hasDerivAt_pairInner (u := fun s => (Ψ s x).1) (v := fun s => (Ψ s x).2)
      (du := (dΨ x).1) (dv := (dΨ x).2) h11 h12 h21 h22
    have h2 := hasDerivAt_pairInner (u := fun s => (Ψ s x).2) (v := fun s => (Ψ s x).1)
      (du := (dΨ x).2) (dv := (dΨ x).1) h21 h22 h11 h12
    exact (hasDerivAt_re (h1.add h2)).const_mul (m + 3 * r)
  obtain ⟨dLoc, hdLoc⟩ : ∃ dLoc : ℝ, HasDerivAt (fun s => localMassEnergy m r (Ψ s)) dLoc t :=
    ⟨_, HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hLoc x⟩
  have hCoeffDeriv (a : Fin 3) (x : Sites n) :
      ∃ dC : ℂ, HasDerivAt (fun s => linkCoeff r (Ψ s) a x) dC t := by
    obtain ⟨h11, h12, h21, h22⟩ := hΨ' x
    obtain ⟨g11, g12, g21, g22⟩ := hΨ' (after a x)
    obtain ⟨pL1, pL2⟩ := hasDerivAt_pauli (u := fun s => (Ψ s (after a x)).1)
      (du := (dΨ (after a x)).1) a g11 g12
    obtain ⟨pR1, pR2⟩ := hasDerivAt_pauli (u := fun s => (Ψ s (after a x)).2)
      (du := (dΨ (after a x)).2) a g21 g22
    have hL := (hasDerivAt_pairInner (u := fun s => (Ψ s x).1)
      (v := fun s => pauli a (Ψ s (after a x)).1) (du := (dΨ x).1)
      (dv := pauli a (dΨ (after a x)).1) h11 h12 pL1 pL2).const_mul (-Complex.I)
    have hR := (hasDerivAt_pairInner (u := fun s => (Ψ s x).2)
      (v := fun s => pauli a (Ψ s (after a x)).2) (du := (dΨ x).2)
      (dv := pauli a (dΨ (after a x)).2) h21 h22 pR1 pR2).const_mul Complex.I
    have hW := ((hasDerivAt_pairInner (u := fun s => (Ψ s x).1)
      (v := fun s => (Ψ s (after a x)).2) (du := (dΨ x).1) (dv := (dΨ (after a x)).2)
      h11 h12 g21 g22).add
      (hasDerivAt_pairInner (u := fun s => (Ψ s x).2)
      (v := fun s => (Ψ s (after a x)).1) (du := (dΨ x).2) (dv := (dΨ (after a x)).1)
      h21 h22 g11 g12)).const_mul (r : ℂ)
    exact ⟨_, (hL.add hR).sub hW⟩
  choose dC hdC using hCoeffDeriv
  -- Przy zamrożonym A = A t, pochodna po Ψ jest równa 0:
  have hFixed :
      HasDerivAt (fun s => matterEnergy m r q (A t) (Ψ s))
        (dLoc + ∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q (A t) a x) * dC a x).re) t := by
    have hfun : (fun s => matterEnergy m r q (A t) (Ψ s)) =
        fun s => localMassEnergy m r (Ψ s) +
          ∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q (A t) a x) * linkCoeff r (Ψ s) a x).re := by
      funext s; exact matterEnergy_eq_linkDecomp m r q (A t) (Ψ s)
    rw [hfun]
    refine hdLoc.add (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_)
    exact hasDerivAt_re ((hdC a x).const_mul _)
  have hPsiZero :
      dLoc + ∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q (A t) a x) * dC a x).re = 0 :=
    hFixed.unique (matterEnergy_psi_stationary m r q (A t) (hDyn.1 t))
  -- Teraz pełna pochodna po (A s, Ψ s):
  have hFull :
      HasDerivAt (fun s => matterEnergy m r q (A s) (Ψ s))
        (dLoc + ∑ a : Fin 3, ∑ x : Sites n,
          ((-(((q * (-E t a x) : ℝ) : ℂ) * Complex.I * star (gridLink q (A t) a x))) *
            linkCoeff r (Ψ t) a x +
           star (gridLink q (A t) a x) * dC a x).re) t := by
    have hfun : (fun s => matterEnergy m r q (A s) (Ψ s)) =
        fun s => localMassEnergy m r (Ψ s) +
          ∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q (A s) a x) * linkCoeff r (Ψ s) a x).re := by
      funext s; exact matterEnergy_eq_linkDecomp m r q (A s) (Ψ s)
    rw [hfun]
    refine hdLoc.add (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_)
    have hU := hasDerivAt_star_gridLink q a x (hDyn.2.1 t a x)
    exact hasDerivAt_re (hU.mul (hdC a x))
  refine hFull.congr_deriv ?_
  have hSplit :
      (∑ a : Fin 3, ∑ x : Sites n,
        ((-(((q * (-E t a x) : ℝ) : ℂ) * Complex.I * star (gridLink q (A t) a x))) *
          linkCoeff r (Ψ t) a x +
         star (gridLink q (A t) a x) * dC a x).re) =
      (∑ a : Fin 3, ∑ x : Sites n,
        ((-(((q * (-E t a x) : ℝ) : ℂ) * Complex.I * star (gridLink q (A t) a x))) *
          linkCoeff r (Ψ t) a x).re) +
      (∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q (A t) a x) * dC a x).re) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Complex.add_re _ _
  have hWork :
      (∑ a : Fin 3, ∑ x : Sites n,
        ((-(((q * (-E t a x) : ℝ) : ℂ) * Complex.I * star (gridLink q (A t) a x))) *
          linkCoeff r (Ψ t) a x).re) =
      q * ∑ a : Fin 3, ∑ x : Sites n, E t a x * diracWilsonCurrent r q (A t) (Ψ t) a x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have heq :
        (-(((q * (-E t a x) : ℝ) : ℂ) * Complex.I * star (gridLink q (A t) a x))) *
          linkCoeff r (Ψ t) a x =
        ((-(q * E t a x) : ℝ) : ℂ) *
          ((-Complex.I) * star (gridLink q (A t) a x) * linkCoeff r (Ψ t) a x) := by
      push_cast
      ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, linkCoeff_current_identity]
    ring
  linarith [hSplit, hWork, hPsiZero]

/-- Tożsamość całkowania przez części dla energii magnetycznej:
`∑_{a, x} dA_a(x) * magnetic A a x = ∑_x (flux dA 0 1 * flux A 0 1 + flux dA 0 2 * flux A 0 2 + flux dA 1 2 * flux A 1 2)`. -/
theorem magnetic_variation_identity (dA A : LinkArray n) :
    (∑ a : Fin 3, ∑ x : Sites n, dA a x * magnetic A a x) =
      ∑ x : Sites n,
        (flux dA 0 1 x * flux A 0 1 x +
         flux dA 0 2 x * flux A 0 2 x +
         flux dA 1 2 x * flux A 1 2 x) := by
  have hPair (a b : Fin 3) :
      (∑ x : Sites n, dA a x * diff b (flux A a b) x) =
        ∑ x : Sites n, (dA a x - dA a (after b x)) * flux A a b x := by
    have h1 : (∑ x : Sites n, dA a x * diff b (flux A a b) x) =
        (∑ x : Sites n, dA a x * flux A a b x) -
        (∑ x : Sites n, dA a x * flux A a b (before b x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by unfold diff; ring
    have h2 : (∑ x : Sites n, dA a x * flux A a b (before b x)) =
        ∑ x : Sites n, dA a (after b x) * flux A a b x := by
      rw [← Equiv.sum_comp (translation (n := n) b)]
      refine Finset.sum_congr rfl fun x _ => ?_
      change dA a (after b x) * flux A a b (before b (after b x)) = _
      rw [before_after]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hExp :
      (∑ a : Fin 3, ∑ x : Sites n, dA a x * magnetic A a x) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (dA a x - dA a (after b x)) * flux A a b x := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hm (x : Sites n) :
        dA a x * magnetic A a x = ∑ b : Fin 3, dA a x * diff b (flux A a b) x := by
      unfold magnetic coDiv
      rw [Finset.mul_sum]
    simp_rw [hm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => hPair a b
  have hAnti (a b : Fin 3) (x : Sites n) : flux A b a x = -flux A a b x := by
    unfold flux; ring
  have hDiag (a : Fin 3) (x : Sites n) : flux A a a x = 0 := by
    unfold flux; ring
  rw [hExp]
  simp only [Fin.sum_univ_three]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hDiag 0, hDiag 1, hDiag 2, hAnti 0 1, hAnti 0 2, hAnti 1 2]
  unfold flux
  ring

theorem emEnergy_rate (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (t : ℝ) :
    HasDerivAt (fun s => emEnergy (A s) (E s))
      (-(q * ∑ a : Fin 3, ∑ x : Sites n, E t a x * diracWilsonCurrent r q (A t) (Ψ t) a x)) t := by
  have hE :
      HasDerivAt (fun s => (∑ a : Fin 3, ∑ x : Sites n, (E s a x) ^ 2) / 2)
        (∑ a : Fin 3, ∑ x : Sites n,
          E t a x * (magnetic (A t) a x - q * diracWilsonCurrent r q (A t) (Ψ t) a x)) t := by
    have hsq (a : Fin 3) (x : Sites n) :
        HasDerivAt (fun s => (E s a x) ^ 2)
          (2 * E t a x * (magnetic (A t) a x - q * diracWilsonCurrent r q (A t) (Ψ t) a x)) t := by
      refine ((hDyn.2.2 t a x).fun_pow 2).congr_deriv ?_
      norm_num
    have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hsq a x).div_const 2
    refine h1.congr_deriv ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hFluxDeriv (a b : Fin 3) (x : Sites n) :
      HasDerivAt (fun s => flux (A s) a b x) (flux (-E t) a b x) t := by
    unfold flux
    exact (((hDyn.2.1 t a x).add (hDyn.2.1 t b (after a x))).sub
      (hDyn.2.1 t a (after b x))).sub (hDyn.2.1 t b x)
  have hB :
      HasDerivAt (fun s => (∑ x : Sites n,
          (flux (A s) 0 1 x ^ 2 + flux (A s) 0 2 x ^ 2 + flux (A s) 1 2 x ^ 2)) / 2)
        (∑ x : Sites n,
          (flux (-E t) 0 1 x * flux (A t) 0 1 x +
           flux (-E t) 0 2 x * flux (A t) 0 2 x +
           flux (-E t) 1 2 x * flux (A t) 1 2 x)) t := by
    have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (((hFluxDeriv 0 1 x).fun_pow 2).add ((hFluxDeriv 0 2 x).fun_pow 2)).add
        ((hFluxDeriv 1 2 x).fun_pow 2)).div_const 2
    refine h1.congr_deriv ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  refine (hE.add hB).congr_deriv ?_
  rw [← magnetic_variation_identity (-E t) (A t)]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.neg_apply]
  ring

/-- **Prawo 8 (Ścisłe zachowanie całkowitej energii Diraca–Wilsona–Maxwella):**
`∂_t (emEnergy + matterEnergy) = 0` wzdłuż dowolnego rozwiązania `DiracMaxwellDynamics`. -/
theorem totalEnergy_conserved_rate (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (t : ℝ) :
    HasDerivAt (fun s => totalEnergy m r q (Ψ s) (A s) (E s)) 0 t := by
  unfold totalEnergy
  refine ((emEnergy_rate m r q Ψ A E hDyn t).add
    (matterEnergy_work m r q Ψ A E hDyn t)).congr_deriv ?_
  ring

theorem totalEnergy_conserved (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (u v : ℝ) :
    totalEnergy m r q (Ψ u) (A u) (E u) = totalEnergy m r q (Ψ v) (A v) (E v) :=
  is_const_of_deriv_eq_zero
    (fun s => (totalEnergy_conserved_rate m r q Ψ A E hDyn s).differentiableAt)
    (fun s => (totalEnergy_conserved_rate m r q Ψ A E hDyn s).deriv) u v

/-! ### 5. Pełna kowariancja cechowania `U(1)` całej dynamiki -/

theorem flux_gauge_invariant (h : Sites n → ℝ) (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    flux (gaugeLinks h A) a b x = flux A a b x := by
  have hcomm : after a (after b x) = after b (after a x) := by
    by_cases hab : a = b
    · subst hab; rfl
    · unfold after
      rw [Function.update_of_ne hab, Function.update_of_ne (Ne.symm hab),
          Function.update_comm (Ne.symm hab)]
  unfold flux gaugeLinks
  rw [hcomm]
  ring

theorem magnetic_gauge_invariant (h : Sites n → ℝ) (A : LinkArray n) :
    magnetic (gaugeLinks h A) = magnetic A := by
  funext a x
  unfold magnetic coDiv diff
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [flux_gauge_invariant, flux_gauge_invariant]

theorem emEnergy_gauge_invariant (h : Sites n → ℝ) (A E : LinkArray n) :
    emEnergy (gaugeLinks h A) E = emEnergy A E := by
  unfold emEnergy
  simp only [flux_gauge_invariant]

theorem diracWilsonCurrent_gauge_invariant (r q : ℝ) (h : Sites n → ℝ)
    (A : LinkArray n) (Ψ : DiracField n) :
    diracWilsonCurrent r q (gaugeLinks h A) (gaugeSpinor q h Ψ) =
      diracWilsonCurrent r q A Ψ := by
  have hU (a : Fin 3) (x : Sites n) :
      star (fourierPhase (q * h x)) *
        (star (gridLink q (gaugeLinks h A) a x) * fourierPhase (q * h (after a x))) =
      star (gridLink q A a x) := by
    have hf : star (gridLink q (gaugeLinks h A) a x) * fourierPhase (q * h (after a x)) =
        fourierPhase (q * h x) * star (gridLink q A a x) := by
      unfold gridLink gaugeLinks
      rw [show q * (A a x + (h (after a x) - h x)) =
            q * A a x + q * h (after a x) + -(q * h x) by ring,
          phase_add, phase_add, star_mul, star_mul, phase_neg, star_star]
      have hc : star (fourierPhase (q * h (after a x))) * fourierPhase (q * h (after a x)) = 1 := by
        rw [fourierPhase_eq, rot_star_mul_self]
      calc _ = fourierPhase (q * h x) * star (fourierPhase (q * A a x)) *
              (star (fourierPhase (q * h (after a x))) * fourierPhase (q * h (after a x))) := by ring
        _ = fourierPhase (q * h x) * star (fourierPhase (q * A a x)) := by rw [hc, mul_one]
    have hc0 : star (fourierPhase (q * h x)) * fourierPhase (q * h x) = 1 := by
      rw [fourierPhase_eq, rot_star_mul_self]
    rw [hf, ← mul_assoc, hc0, one_mul]
  have hU' (a : Fin 3) (x : Sites n) :
      star (gridLink q (gaugeLinks h A) a x) * fourierPhase (q * h (after a x)) *
        star (fourierPhase (q * h x)) = star (gridLink q A a x) := by
    rw [mul_comm]
    exact hU a x
  funext a x
  unfold diracWilsonCurrent diracCurrent chiralLinkCurrent wilsonLinkCurrent gaugeSpinor
  simp only [smul_smul, pauli_smul, pairInner_smul_left, pairInner_smul_right,
    ← mul_assoc, hU']

theorem matterEnergy_gauge_invariant (m r q : ℝ) (h : Sites n → ℝ)
    (A : LinkArray n) (Ψ : DiracField n) :
    matterEnergy m r q (gaugeLinks h A) (gaugeSpinor q h Ψ) =
      matterEnergy m r q A Ψ := by
  unfold matterEnergy
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diracWilsonH_gauge_covariant]
  have hc0 : fourierPhase (q * h x) * star (fourierPhase (q * h x)) = 1 := by
    rw [mul_comm, fourierPhase_eq, rot_star_mul_self]
  simp only [diracInner, gaugeSpinor, pairInner_smul_left, pairInner_smul_right,
    ← mul_assoc, hc0, one_mul]

/-- **Prawo 9 (Pełna kowariancja cechowania `U(1)` sprzężonej dynamiki):**
statyczna lokalna transformacja cechowania zachowuje `DiracMaxwellDynamics`, `totalEnergy` i `gaussDW`. -/
theorem dynamics_gauge_covariant (m r q : ℝ) (h : Sites n → ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) :
    DiracMaxwellDynamics m r q (fun t => gaugeSpinor q h (Ψ t)) (fun t => gaugeLinks h (A t)) E ∧
    (∀ t, totalEnergy m r q (gaugeSpinor q h (Ψ t)) (gaugeLinks h (A t)) (E t) =
          totalEnergy m r q (Ψ t) (A t) (E t)) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun t => ?_⟩
  · intro t x
    obtain ⟨h11, h12, h21, h22⟩ := hDyn.1 t x
    rw [diracWilsonH_gauge_covariant]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (h11.const_mul (fourierPhase (q * h x))).congr_deriv ?_
      simp only [gaugeSpinor, Prod.smul_fst, smul_eq_mul]; ring
    · refine (h12.const_mul (fourierPhase (q * h x))).congr_deriv ?_
      simp only [gaugeSpinor, Prod.smul_snd, smul_eq_mul]; ring
    · refine (h21.const_mul (fourierPhase (q * h x))).congr_deriv ?_
      simp only [gaugeSpinor, Prod.smul_fst, smul_eq_mul]; ring
    · refine (h22.const_mul (fourierPhase (q * h x))).congr_deriv ?_
      simp only [gaugeSpinor, Prod.smul_snd, smul_eq_mul]; ring
  · intro t a x
    unfold gaugeLinks
    exact (hDyn.2.1 t a x).add_const (h (after a x) - h x)
  · intro t a x
    rw [magnetic_gauge_invariant, diracWilsonCurrent_gauge_invariant]
    exact hDyn.2.2 t a x
  · unfold totalEnergy
    rw [emEnergy_gauge_invariant, matterEnergy_gauge_invariant]

end Lattice

#print axioms vacuum_witness
#print axioms restFrame_positive_witness
#print axioms restFrame_negative_witness
#print axioms totalNorm_conserved
#print axioms matterEnergy_eq_linkDecomp
#print axioms matterEnergy_work
#print axioms totalEnergy_conserved
#print axioms dynamics_gauge_covariant

end SeedCore.L4_DiracWilsonConservation
