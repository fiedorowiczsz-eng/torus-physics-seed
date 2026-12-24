import SeedCore.L4_DiracWilsonWellPosed
import SeedCore.L3_LatticeHodge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# SeedCore.L5_DiracMaxwellPhysics — Własności fizyczne, próżnia 3D, odpowiedź diamagnetyczna i parzystość

Wersja 5b (zawiera poprawki z `21_POPRAWKI_FALA5.diff` oraz szlif z uwag 1–2 raportu 20):
1. **Brak ucieczki energii EM z morza ujemnych energii Diraca (`matterEnergy_abs_le`, `emEnergy_uniform_bound`):**
   `|matterEnergy m r q A Ψ| ≤ (|m| + 3 + 6 * |r|) * ∑ x, diracDensity (Ψ x)` jednostajnie w `A`,
   co daje globalne, niezależne od czasu ograniczenie `emEnergy (A t) (E t) ≤ const` dla wszystkich `t : ℝ`.
2. **Tożsamość Bianchiego dla pola magnetycznego (`flux_bianchi_zero`):**
   `(F_{12}(x+e₀) - F_{12}(x)) + (F_{20}(x+e₁) - F_{20}(x)) + (F_{01}(x+e₂) - F_{01}(x)) = 0`
   (komplet czterech równań Maxwella na kracie).
3. **Formalne lustro § 3 OpenWave (próżnia `bg = 0` vs odpowiedź diamagnetyczna na `ρ̄ > 0`):**
   - `singleSpecies_bgZero_forces_zero`: w 1-gatunkowym układzie na torusie `bg = 0 ∧ q ≠ 0 ∧ gaussDW = 0 → Ψ = 0`.
   - `wilson_diamagnetic_derivative_restFrame`: na jednorodnym stanie spoczynkowym `restPosPsi` (`ρ̄ = 2‖u‖² > 0`),
     przy ustalonym `Ψ`, pochodna kontaktowa (diamagnetyczna) prądu po potencjale wynosi
     `∂_A J^{DW}|_{A=0} = -r * q * ρ̄` (w odróżnieniu od pełnej odpowiedzi liniowej z wkładem paramagnetycznym
     od `δΨ`), podczas gdy w pustej próżni `Ψ = 0` wynosi `0`.
4. **Pełna 3D izotropowa bezmasowa fala EM w próżni (`maxwellWave3D_witness`, `polBasis1/2/3`, `exists_two_indep_transverse_pols`):**
   dla DOWOLNEGO niezerowego kratowo wektora falowego `k : Fin 3 → ℤ` istnieją DWIE liniowo niezależne
   nad `ℂ` poprzeczne polaryzacje `ε₁, ε₂` (także gdy `k 0 ≡ 0 mod n 0`, dzięki `polBasis3`)
   z dokładną 3D dyspersją `ω²(k) = 4 ∑_a sin²(p_a / 2)`.
5. **Prędkość fermionu vs fotonu przy małych pędach (`fermion_dispersion_deriv2_at_zero`, `photon_dispersion_deriv2_at_zero`):**
   `∂²_{p_a} E_F²|_{p=0} = 2 (1 + m r)` vs `∂²_{p_a} ω_γ²|_{p=0} = 2`.
6. **Symetria parzystości przestrzennej `P` pełnej sprzężonej dynamiki (`dynamics_parity_covariant`).**

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L5_DiracMaxwellPhysics

open SeedCore L0_Seed SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L3_LatticeHodge
open SeedAlternatives hiding pauli
open scoped BigOperators

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Jednostajne ograniczenie `matterEnergy` i brak ucieczki energii EM -/

private theorem norm_pairInner_le (u v : SeedPair) :
    ‖pairInner u v‖ ≤ (normSq u + normSq v) / 2 := by
  have h1 : ‖star u.1 * v.1‖ ≤ (‖u.1‖ ^ 2 + ‖v.1‖ ^ 2) / 2 := by
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖u.1‖ - ‖v.1‖)]
  have h2 : ‖star u.2 * v.2‖ ≤ (‖u.2‖ ^ 2 + ‖v.2‖ ^ 2) / 2 := by
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖u.2‖ - ‖v.2‖)]
  unfold pairInner normSq
  calc ‖star u.1 * v.1 + star u.2 * v.2‖
      ≤ ‖star u.1 * v.1‖ + ‖star u.2 * v.2‖ := norm_add_le _ _
    _ ≤ (‖u.1‖ ^ 2 + ‖v.1‖ ^ 2) / 2 + (‖u.2‖ ^ 2 + ‖v.2‖ ^ 2) / 2 := add_le_add h1 h2
    _ = (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) / 2 := by ring

private theorem normSq_pauli_eq (a : Fin 3) (v : SeedPair) :
    normSq (pauli a v) = normSq v := by
  apply Complex.ofReal_injective
  rw [← pairInner_self, ← pairInner_self, ← pauli_hermitian, pauli_sq]

omit [∀ a, NeZero (n a)] in
private theorem norm_star_gridLink (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    ‖star (gridLink q A a x)‖ = 1 := by
  rw [norm_star]
  unfold gridLink
  rw [fourierPhase_eq]
  have hsq : ‖rot (q * A a x)‖ ^ 2 = 1 := rot_norm_sq_eq_one (q * A a x)
  nlinarith [norm_nonneg (rot (q * A a x))]

/-- **Jednostajne w polu `A` ograniczenie energii materii Diraca–Wilsona:**
`|matterEnergy m r q A Ψ| ≤ (|m| + 3 + 6 * |r|) * ∑ x, diracDensity (Ψ x)`. -/
theorem matterEnergy_abs_le (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    |matterEnergy m r q A Ψ| ≤ (|m| + 3 + 6 * |r|) * ∑ x : Sites n, diracDensity (Ψ x) := by
  rw [matterEnergy_eq_linkDecomp]
  have hLoc : |localMassEnergy m r Ψ| ≤ (|m| + 3 * |r|) * ∑ x : Sites n, diracDensity (Ψ x) := by
    unfold localMassEnergy
    have hpt (x : Sites n) :
        |(m + 3 * r) * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re| ≤
          (|m| + 3 * |r|) * diracDensity (Ψ x) := by
      rw [abs_mul]
      have hm : |m + 3 * r| ≤ |m| + 3 * |r| := by
        calc |m + 3 * r| ≤ |m| + |3 * r| := abs_add_le m (3 * r)
          _ = |m| + 3 * |r| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hp : |(pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re| ≤
          diracDensity (Ψ x) := by
        calc |(pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re|
            ≤ ‖pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1‖ := Complex.abs_re_le_norm _
          _ ≤ ‖pairInner (Ψ x).1 (Ψ x).2‖ + ‖pairInner (Ψ x).2 (Ψ x).1‖ := norm_add_le _ _
          _ ≤ (normSq (Ψ x).1 + normSq (Ψ x).2) / 2 + (normSq (Ψ x).2 + normSq (Ψ x).1) / 2 :=
              add_le_add (norm_pairInner_le _ _) (norm_pairInner_le _ _)
          _ = diracDensity (Ψ x) := by unfold diracDensity; ring
      have hnn : 0 ≤ diracDensity (Ψ x) := by unfold diracDensity normSq; positivity
      exact mul_le_mul hm hp (abs_nonneg _) (by positivity)
    calc |∑ x : Sites n, (m + 3 * r) * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re|
        ≤ ∑ x : Sites n, |(m + 3 * r) * (pairInner (Ψ x).1 (Ψ x).2 + pairInner (Ψ x).2 (Ψ x).1).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Sites n, (|m| + 3 * |r|) * diracDensity (Ψ x) := Finset.sum_le_sum fun x _ => hpt x
      _ = (|m| + 3 * |r|) * ∑ x : Sites n, diracDensity (Ψ x) := by rw [← Finset.mul_sum]
  have hLink :
      |∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q A a x) * linkCoeff r Ψ a x).re| ≤
        (3 + 3 * |r|) * ∑ x : Sites n, diracDensity (Ψ x) := by
    have hpt (a : Fin 3) (x : Sites n) :
        |(star (gridLink q A a x) * linkCoeff r Ψ a x).re| ≤
          ((1 + |r|) / 2) * (diracDensity (Ψ x) + diracDensity (Ψ (after a x))) := by
      have hU : ‖star (gridLink q A a x) * linkCoeff r Ψ a x‖ = ‖linkCoeff r Ψ a x‖ := by
        rw [norm_mul, norm_star_gridLink, one_mul]
      have hC : ‖linkCoeff r Ψ a x‖ ≤
          ((1 + |r|) / 2) * (diracDensity (Ψ x) + diracDensity (Ψ (after a x))) := by
        unfold linkCoeff
        have h1 : ‖(-Complex.I) * pairInner (Ψ x).1 (pauli a (Ψ (after a x)).1)‖ ≤
            (normSq (Ψ x).1 + normSq (Ψ (after a x)).1) / 2 := by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
          simpa [normSq_pauli_eq] using norm_pairInner_le (Ψ x).1 (pauli a (Ψ (after a x)).1)
        have h2 : ‖Complex.I * pairInner (Ψ x).2 (pauli a (Ψ (after a x)).2)‖ ≤
            (normSq (Ψ x).2 + normSq (Ψ (after a x)).2) / 2 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          simpa [normSq_pauli_eq] using norm_pairInner_le (Ψ x).2 (pauli a (Ψ (after a x)).2)
        have h3 : ‖(r : ℂ) * (pairInner (Ψ x).1 (Ψ (after a x)).2 +
            pairInner (Ψ x).2 (Ψ (after a x)).1)‖ ≤
            (|r| / 2) * (diracDensity (Ψ x) + diracDensity (Ψ (after a x))) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hs : ‖pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1‖ ≤
              (diracDensity (Ψ x) + diracDensity (Ψ (after a x))) / 2 := by
            calc _ ≤ ‖pairInner (Ψ x).1 (Ψ (after a x)).2‖ + ‖pairInner (Ψ x).2 (Ψ (after a x)).1‖ :=
                  norm_add_le _ _
              _ ≤ (normSq (Ψ x).1 + normSq (Ψ (after a x)).2) / 2 +
                  (normSq (Ψ x).2 + normSq (Ψ (after a x)).1) / 2 :=
                  add_le_add (norm_pairInner_le _ _) (norm_pairInner_le _ _)
              _ = (diracDensity (Ψ x) + diracDensity (Ψ (after a x))) / 2 := by
                  unfold diracDensity; ring
          have hr : 0 ≤ |r| := abs_nonneg r
          nlinarith
        have htri1 := norm_sub_le
          ((-Complex.I) * pairInner (Ψ x).1 (pauli a (Ψ (after a x)).1) +
           Complex.I * pairInner (Ψ x).2 (pauli a (Ψ (after a x)).2))
          ((r : ℂ) * (pairInner (Ψ x).1 (Ψ (after a x)).2 + pairInner (Ψ x).2 (Ψ (after a x)).1))
        have htri2 := norm_add_le
          ((-Complex.I) * pairInner (Ψ x).1 (pauli a (Ψ (after a x)).1))
          (Complex.I * pairInner (Ψ x).2 (pauli a (Ψ (after a x)).2))
        unfold diracDensity at h3 ⊢
        linarith
      exact (Complex.abs_re_le_norm _).trans (hU.le.trans hC)
    have hAxis (a : Fin 3) :
        (∑ x : Sites n, |(star (gridLink q A a x) * linkCoeff r Ψ a x).re|) ≤
          (1 + |r|) * ∑ x : Sites n, diracDensity (Ψ x) := by
      calc _ ≤ ∑ x : Sites n, ((1 + |r|) / 2) * (diracDensity (Ψ x) + diracDensity (Ψ (after a x))) :=
            Finset.sum_le_sum fun x _ => hpt a x
        _ = ((1 + |r|) / 2) * ((∑ x : Sites n, diracDensity (Ψ x)) +
              (∑ x : Sites n, diracDensity (Ψ (after a x)))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = (1 + |r|) * ∑ x : Sites n, diracDensity (Ψ x) := by
            have hsh : (∑ x : Sites n, diracDensity (Ψ (after a x))) =
                ∑ x : Sites n, diracDensity (Ψ x) :=
              Equiv.sum_comp (translation (n := n) a) (fun y => diracDensity (Ψ y))
            rw [hsh]
            ring
    calc |∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q A a x) * linkCoeff r Ψ a x).re|
        ≤ ∑ a : Fin 3, ∑ x : Sites n, |(star (gridLink q A a x) * linkCoeff r Ψ a x).re| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a : Fin 3, (1 + |r|) * ∑ x : Sites n, diracDensity (Ψ x) :=
          Finset.sum_le_sum fun a _ => hAxis a
      _ = (3 + 3 * |r|) * ∑ x : Sites n, diracDensity (Ψ x) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc |localMassEnergy m r Ψ +
        ∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q A a x) * linkCoeff r Ψ a x).re|
      ≤ |localMassEnergy m r Ψ| +
        |∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q A a x) * linkCoeff r Ψ a x).re| :=
        abs_add_le _ _
    _ ≤ (|m| + 3 * |r|) * (∑ x : Sites n, diracDensity (Ψ x)) +
        (3 + 3 * |r|) * (∑ x : Sites n, diracDensity (Ψ x)) := add_le_add hLoc hLink
    _ = (|m| + 3 + 6 * |r|) * ∑ x : Sites n, diracDensity (Ψ x) := by ring

/-- **Brak ucieczki energii EM (jednostajne ograniczenie w czasie mimo ujemnych energii Diraca):**
dla każdego rozwiązania `DiracMaxwellDynamics` energia elektromagnetyczna `emEnergy (A t) (E t)`
jest ograniczona z góry przez stałą niezależną od czasu `t : ℝ`. -/
theorem emEnergy_uniform_bound (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (t : ℝ) :
    emEnergy (A t) (E t) ≤
      totalEnergy m r q (Ψ 0) (A 0) (E 0) +
      (|m| + 3 + 6 * |r|) * ∑ x : Sites n, diracDensity (Ψ 0 x) := by
  have hTot := totalEnergy_conserved m r q Ψ A E hDyn t 0
  have hNorm := totalNorm_conserved m r q Ψ A E hDyn t 0
  have hMat := (abs_le.mp (matterEnergy_abs_le m r q (A t) (Ψ t))).1
  rw [hNorm] at hMat
  unfold totalEnergy at hTot ⊢
  linarith

/-! ### 2. Tożsamość Bianchiego dla pola magnetycznego (`div_fwd B = 0`) -/

/-- **Czwarte równanie Maxwella (brak monopoli magnetycznych / tożsamość Bianchiego na `Sites n`):**
dyskretna dywergencja przednia strumienia magnetycznego znika tożsamościowo dla każdego pola łączy `A`. -/
theorem flux_bianchi_zero (A : LinkArray n) (x : Sites n) :
    (flux A 1 2 (after 0 x) - flux A 1 2 x) +
    (flux A 2 0 (after 1 x) - flux A 2 0 x) +
    (flux A 0 1 (after 2 x) - flux A 0 1 x) = 0 := by
  unfold flux
  rw [after_comm 1 0 x, after_comm 2 0 x, after_comm 2 1 x]
  ring

/-! ### 3. Formalne lustro § 3 OpenWave: bariera torusa (`bg = 0`) i człon diamagnetyczny przy ustalonym `Ψ` -/

/-- **Lemat no-go dla 1-gatunkowego układu na torusie bez tła (`bg = 0`):**
przy zerowym tle i niezerowym ładunku `q ≠ 0` prawo Gaussa wymusza pustą próżnię `Ψ ≡ 0`.
(Wprowadzenie zlokalizowanej materii przy `bg = 0` wymaga układu dwugatunkowego `+q, -q`.) -/
theorem singleSpecies_bgZero_forces_zero (q : ℝ) (hq : q ≠ 0)
    (Ψ : DiracField n) (E : LinkArray n)
    (hG : gaussDW q 0 Ψ E = 0) :
    ∀ x : Sites n, Ψ x = (0, 0) := by
  have hsum : (∑ x : Sites n, gaussDW q 0 Ψ E x) = 0 := by
    rw [hG]; simp
  have h0 : (∑ x : Sites n, diracDensity (Ψ x)) = 0 := by
    unfold gaussDW at hsum
    simp only [Pi.zero_apply, sub_zero, Finset.sum_sub_distrib, divergence_sum,
      ← Finset.mul_sum, zero_sub, neg_eq_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hq
  intro x
  have hx : diracDensity (Ψ x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by unfold diracDensity normSq; positivity)).mp h0 x
      (Finset.mem_univ x)
  unfold diracDensity normSq at hx
  have h11 : ‖(Ψ x).1.1‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(Ψ x).1.1‖, sq_nonneg ‖(Ψ x).1.2‖, sq_nonneg ‖(Ψ x).2.1‖, sq_nonneg ‖(Ψ x).2.2‖]
  have h12 : ‖(Ψ x).1.2‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(Ψ x).1.1‖, sq_nonneg ‖(Ψ x).1.2‖, sq_nonneg ‖(Ψ x).2.1‖, sq_nonneg ‖(Ψ x).2.2‖]
  have h21 : ‖(Ψ x).2.1‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(Ψ x).1.1‖, sq_nonneg ‖(Ψ x).1.2‖, sq_nonneg ‖(Ψ x).2.1‖, sq_nonneg ‖(Ψ x).2.2‖]
  have h22 : ‖(Ψ x).2.2‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(Ψ x).1.1‖, sq_nonneg ‖(Ψ x).1.2‖, sq_nonneg ‖(Ψ x).2.1‖, sq_nonneg ‖(Ψ x).2.2‖]
  exact Prod.ext
    (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h11)) (norm_eq_zero.mp (sq_eq_zero_iff.mp h12)))
    (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h21)) (norm_eq_zero.mp (sq_eq_zero_iff.mp h22)))

/-- **Odpowiedź diamagnetyczna (kontaktowa) przy ustalonym `Ψ` na jednorodnym stanie `ρ̄ > 0`:**
dla jednorodnego stanu spoczynkowego `restPosPsi m u t` o gęstości `ρ̄ = 2 * normSq u`
prąd Diraca–Wilsona przy zaburzeniu łącza `(a₀, x₀)` o `s` wynosi dokładnie `-r * ρ̄ * sin(q * s)`,
a jego pochodna w `s = 0` to `-r * q * ρ̄` (człon diamagnetyczny przy ustalonym `Ψ`). -/
theorem wilson_diamagnetic_restFrame_formula (m r q : ℝ) (u : SeedPair) (t s : ℝ)
    (a₀ : Fin 3) (x₀ : Sites n) :
    diracWilsonCurrent r q (fun a x => if a = a₀ ∧ x = x₀ then s else 0)
      (restPosPsi (n := n) m u t) a₀ x₀ =
      -(r * (2 * normSq u) * Real.sin (q * s)) := by
  unfold diracWilsonCurrent diracCurrent chiralLinkCurrent wilsonLinkCurrent restPosPsi
  have hU : gridLink q (fun a x => if a = a₀ ∧ x = x₀ then s else 0) a₀ x₀ = rot (q * s) := by
    unfold gridLink
    simp only [and_self, ↓reduceIte, fourierPhase_eq]
  rw [hU]
  have hChCancel :
      1 * (pairInner (rot (-m * t) • u) (pauli a₀ (star (rot (q * s)) • (rot (-m * t) • u)))).re +
      (-1) * (pairInner (rot (-m * t) • u) (pauli a₀ (star (rot (q * s)) • (rot (-m * t) • u)))).re = 0 := by
    ring
  rw [hChCancel, zero_add]
  rw [pairInner_smul_right, pairInner_self, normSq_rot_smul]
  have him : (star (rot (q * s)) * (normSq u : ℂ) + star (rot (q * s)) * (normSq u : ℂ)).im =
      -(2 * normSq u * Real.sin (q * s)) := by
    unfold rot
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, Complex.neg_re, Complex.I_re, Complex.I_im]
    ring
  rw [him]
  ring

theorem wilson_diamagnetic_derivative_restFrame (m r q : ℝ) (u : SeedPair) (t : ℝ)
    (a₀ : Fin 3) (x₀ : Sites n) :
    HasDerivAt
      (fun s => diracWilsonCurrent r q (fun a x => if a = a₀ ∧ x = x₀ then s else 0)
        (restPosPsi (n := n) m u t) a₀ x₀)
      (-(r * q * (2 * normSq u))) 0 := by
  have hfun :
      (fun s => diracWilsonCurrent r q (fun a x => if a = a₀ ∧ x = x₀ then s else 0)
        (restPosPsi (n := n) m u t) a₀ x₀) =
      fun s => -(r * (2 * normSq u) * Real.sin (q * s)) :=
    funext fun s => wilson_diamagnetic_restFrame_formula m r q u t s a₀ x₀
  rw [hfun]
  have hd := (((Real.hasDerivAt_sin (q * 0)).comp 0 ((hasDerivAt_id 0).const_mul q)).const_mul
    (r * (2 * normSq u))).neg
  refine hd.congr_deriv ?_
  simp only [mul_zero, Real.cos_zero]
  ring

theorem wilson_diamagnetic_derivative_vacuum (r q : ℝ) (a₀ : Fin 3) (x₀ : Sites n) :
    HasDerivAt
      (fun s => diracWilsonCurrent r q (fun a x => if a = a₀ ∧ x = x₀ then s else 0)
        (fun _ => (0, 0)) a₀ x₀) 0 0 := by
  have h0 : ∀ s, diracWilsonCurrent r q (fun a x => if a = a₀ ∧ x = x₀ then s else 0)
      (fun _ => (0, 0)) a₀ x₀ = 0 := by
    intro s
    simp [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
      pairInner, pauli]
  simp_rw [h0]
  exact hasDerivAt_const 0 0

/-! ### 4. Pełna 3D bezmasowa fala EM w próżni (dowolny `k ∈ ℤ³` i komplet 3 polaryzacji) -/

def waveDispersionSq3D (n : Fin 3 → ℕ) (k : Fin 3 → ℤ) : ℝ :=
  ∑ a : Fin 3, (2 * Real.sin (waveNum (n := n) k a / 2)) ^ 2

def waveOmega3D (n : Fin 3 → ℕ) (k : Fin 3 → ℤ) : ℝ :=
  Real.sqrt (waveDispersionSq3D n k)

/-- Kratowy warunek poprzeczności polaryzacji `ε : Fin 3 → ℂ` dla wektora falowego `k ∈ ℤ³`. -/
def IsTransversePol (n : Fin 3 → ℕ) (k : Fin 3 → ℤ) (ε : Fin 3 → ℂ) : Prop :=
  (∑ a : Fin 3, (1 - rot (-waveNum (n := n) k a)) * ε a) = 0

/-- Pierwsza kanoniczna polaryzacja poprzeczna (płaszczyzna 0–1). -/
def polBasis1 (n : Fin 3 → ℕ) (k : Fin 3 → ℤ) : Fin 3 → ℂ :=
  ![1 - rot (-waveNum (n := n) k 1), -(1 - rot (-waveNum (n := n) k 0)), 0]

/-- Druga kanoniczna polaryzacja poprzeczna (płaszczyzna 0–2). -/
def polBasis2 (n : Fin 3 → ℕ) (k : Fin 3 → ℤ) : Fin 3 → ℂ :=
  ![1 - rot (-waveNum (n := n) k 2), 0, -(1 - rot (-waveNum (n := n) k 0))]

/-- Trzecia kanoniczna polaryzacja poprzeczna (płaszczyzna 1–2; usuwa degenerację przy `k 0 ≡ 0`). -/
def polBasis3 (n : Fin 3 → ℕ) (k : Fin 3 → ℤ) : Fin 3 → ℂ :=
  ![0, 1 - rot (-waveNum (n := n) k 2), -(1 - rot (-waveNum (n := n) k 1))]

omit [∀ a, NeZero (n a)] in
theorem polBasis1_transverse (k : Fin 3 → ℤ) : IsTransversePol n k (polBasis1 n k) := by
  unfold IsTransversePol polBasis1
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

omit [∀ a, NeZero (n a)] in
theorem polBasis2_transverse (k : Fin 3 → ℤ) : IsTransversePol n k (polBasis2 n k) := by
  unfold IsTransversePol polBasis2
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

omit [∀ a, NeZero (n a)] in
theorem polBasis3_transverse (k : Fin 3 → ℤ) : IsTransversePol n k (polBasis3 n k) := by
  unfold IsTransversePol polBasis3
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

omit [∀ a, NeZero (n a)] in
/-- **Brak degeneracji polaryzacji (domknięcie Uwagi 2 z raportu 20):**
dla KAŻDEGO niezerowego kratowo wektora falowego (`∃ a, 1 - rot (-waveNum k a) ≠ 0`)
istnieją dwie poprzeczne polaryzacje `ε₁, ε₂` liniowo niezależne nad `ℂ`. -/
theorem exists_two_indep_transverse_pols (k : Fin 3 → ℤ)
    (hk : ∃ a : Fin 3, 1 - rot (-waveNum (n := n) k a) ≠ 0) :
    ∃ ε₁ ε₂ : Fin 3 → ℂ,
      IsTransversePol n k ε₁ ∧
      IsTransversePol n k ε₂ ∧
      (∀ α β : ℂ, α • ε₁ + β • ε₂ = 0 → α = 0 ∧ β = 0) := by
  obtain ⟨a, ha⟩ := hk
  fin_cases a
  · refine ⟨polBasis1 n k, polBasis2 n k, polBasis1_transverse k, polBasis2_transverse k, ?_⟩
    intro α β h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, polBasis1, polBasis2,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add, mul_neg, neg_eq_zero] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_right ha, (mul_eq_zero.mp h2).resolve_right ha⟩
  · refine ⟨polBasis1 n k, polBasis3 n k, polBasis1_transverse k, polBasis3_transverse k, ?_⟩
    intro α β h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, polBasis1, polBasis3,
      Matrix.cons_val_zero, Matrix.cons_val, mul_zero, add_zero, zero_add, mul_neg, neg_eq_zero] at h0 h2
    exact ⟨(mul_eq_zero.mp h0).resolve_right ha, (mul_eq_zero.mp h2).resolve_right ha⟩
  · refine ⟨polBasis2 n k, polBasis3 n k, polBasis2_transverse k, polBasis3_transverse k, ?_⟩
    intro α β h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, polBasis2, polBasis3,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨(mul_eq_zero.mp h0).resolve_right ha, (mul_eq_zero.mp h1).resolve_right ha⟩

def profile3D (k : Fin 3 → ℤ) (ε : Fin 3 → ℂ) : LinkArray n :=
  fun a x => (ε a * planeWave (n := n) k x).re

def maxwellWave3DA (k : Fin 3 → ℤ) (ε : Fin 3 → ℂ) (t : ℝ) : LinkArray n :=
  fun a x => Real.cos (waveOmega3D n k * t) * profile3D (n := n) k ε a x

def maxwellWave3DE (k : Fin 3 → ℤ) (ε : Fin 3 → ℂ) (t : ℝ) : LinkArray n :=
  fun a x => waveOmega3D n k * Real.sin (waveOmega3D n k * t) * profile3D (n := n) k ε a x

private theorem planeWave_after_eq (k : Fin 3 → ℤ) (a : Fin 3) (x : Sites n) :
    planeWave (n := n) k (after a x) = rot (waveNum (n := n) k a) * planeWave (n := n) k x := by
  unfold planeWave
  have hfact (b : Fin 3) :
      modePhase (n := n) k b (after a x) =
        (if b = a then rot (waveNum (n := n) k a) else 1) * modePhase (n := n) k b x := by
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      unfold modePhase after waveNum
      simp only [Function.update_self, map_add, map_one, mul_add, mul_one,
        AddChar.map_add_eq_mul, mul_comm, sampled_rotation (n b) (k b)]
    · simp only [hba, ↓reduceIte, one_mul]
      unfold modePhase after
      rw [Function.update_of_ne hba]
  simp_rw [hfact, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_eq' Finset.univ a (fun _ => rot (waveNum (n := n) k a))]
  simp

private theorem planeWave_before_eq (k : Fin 3 → ℤ) (a : Fin 3) (x : Sites n) :
    planeWave (n := n) k (before a x) = rot (-waveNum (n := n) k a) * planeWave (n := n) k x := by
  have h := planeWave_after_eq (n := n) k a (before a x)
  rw [after_before] at h
  rw [h, ← mul_assoc, ← rot_reverse, rot_star_mul_self, one_mul]

theorem profile3D_div_zero (k : Fin 3 → ℤ) (ε : Fin 3 → ℂ)
    (hT : IsTransversePol n k ε) :
    divergence (profile3D (n := n) k ε) = 0 := by
  funext x
  unfold divergence diff profile3D
  have hsum :
      (∑ a : Fin 3, ((ε a * planeWave (n := n) k x).re -
        (ε a * planeWave (n := n) k (before a x)).re)) =
      ((∑ a : Fin 3, (1 - rot (-waveNum (n := n) k a)) * ε a) * planeWave (n := n) k x).re := by
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [planeWave_before_eq, ← Complex.sub_re]
    congr 1
    ring
  rw [hsum, hT, zero_mul, Complex.zero_re]
  rfl

theorem profile3D_lap (k : Fin 3 → ℤ) (ε : Fin 3 → ℂ) (a : Fin 3) (x : Sites n) :
    lap (profile3D (n := n) k ε a) x = waveDispersionSq3D n k * profile3D (n := n) k ε a x := by
  unfold lap divergence diff electro profile3D waveDispersionSq3D
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [after_before]
  have hcos : (2 : ℂ) - rot (waveNum (n := n) k b) - rot (-waveNum (n := n) k b) =
      (((2 * Real.sin (waveNum (n := n) k b / 2)) ^ 2 : ℝ) : ℂ) := by
    unfold rot
    rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    have hhalf : Real.cos (waveNum (n := n) k b) = 1 - 2 * Real.sin (waveNum (n := n) k b / 2) ^ 2 := by
      have h2 : waveNum (n := n) k b = 2 * (waveNum (n := n) k b / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (waveNum (n := n) k b / 2)]
    rw [hhalf]
    push_cast
    ring
  have hcomb :
      -((ε a * planeWave (n := n) k (after b x)).re - (ε a * planeWave (n := n) k x).re) -
      -((ε a * planeWave (n := n) k x).re - (ε a * planeWave (n := n) k (before b x)).re) =
      (((2 : ℂ) - rot (waveNum (n := n) k b) - rot (-waveNum (n := n) k b)) *
        (ε a * planeWave (n := n) k x)).re := by
    rw [planeWave_after_eq, planeWave_before_eq, sub_mul, sub_mul,
        Complex.sub_re, Complex.sub_re]
    have h2re : ((2 : ℂ) * (ε a * planeWave (n := n) k x)).re =
        2 * (ε a * planeWave (n := n) k x).re := by
      simp [Complex.mul_re]
    rw [h2re]
    have hA : rot (waveNum (n := n) k b) * (ε a * planeWave (n := n) k x) =
        ε a * (rot (waveNum (n := n) k b) * planeWave (n := n) k x) := by ring
    have hB : rot (-waveNum (n := n) k b) * (ε a * planeWave (n := n) k x) =
        ε a * (rot (-waveNum (n := n) k b) * planeWave (n := n) k x) := by ring
    rw [hA, hB]
    ring
  rw [hcomb, hcos, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Pełna 3D bezmasowa fala poprzeczna EM w próżni (`Ψ = 0, bg = 0`):**
dla dowolnego `k : Fin 3 → ℤ` i dowolnej polaryzacji poprzecznej `ε` spełnia
`DiracMaxwellDynamics` z `gaussDW = 0` i dokładną 3D dyspersją `ω² = 4 ∑_a sin²(p_a / 2)`. -/
theorem maxwellWave3D_witness (m r q : ℝ) (k : Fin 3 → ℤ) (ε : Fin 3 → ℂ)
    (hT : IsTransversePol n k ε) :
    DiracMaxwellDynamics (n := n) m r q (fun _ _ => (0, 0))
      (maxwellWave3DA (n := n) k ε) (maxwellWave3DE (n := n) k ε) ∧
    (∀ t, gaussDW q (fun _ => 0) (fun _ => (0, 0)) (maxwellWave3DE (n := n) k ε t) = 0) ∧
    (waveOmega3D n k) ^ 2 = waveDispersionSq3D n k := by
  have hdisp_nn : 0 ≤ waveDispersionSq3D n k :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (waveOmega3D n k) ^ 2 = waveDispersionSq3D n k := Real.sq_sqrt hdisp_nn
  have hp0 (a : Fin 3) : pauli a (0 : SeedPair) = 0 := by fin_cases a <;> simp [pauli, linearStep]
  have hH0 (t : ℝ) (x : Sites n) :
      diracWilsonH m r q (maxwellWave3DA (n := n) k ε t) (fun _ => (0, 0)) x = (0, 0) := by
    apply Prod.ext <;>
    · simp [diracWilsonH, massWilsonOp, weylKin, covDiff, wilsonLap, hp0]
  have hJ0 (t : ℝ) (a : Fin 3) (x : Sites n) :
      diracWilsonCurrent r q (maxwellWave3DA (n := n) k ε t) (fun _ => (0, 0)) a x = 0 := by
    simp [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent, pairInner, pauli]
  have hDivA (t : ℝ) : divergence (maxwellWave3DA (n := n) k ε t) = 0 := by
    funext x
    have hscale : divergence (maxwellWave3DA (n := n) k ε t) x =
        Real.cos (waveOmega3D n k * t) * divergence (profile3D (n := n) k ε) x := by
      unfold divergence diff maxwellWave3DA
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hscale, profile3D_div_zero k ε hT, Pi.zero_apply, mul_zero]
  have hMagA (t : ℝ) (a : Fin 3) (x : Sites n) :
      magnetic (maxwellWave3DA (n := n) k ε t) a x =
        (waveOmega3D n k) ^ 2 * maxwellWave3DA (n := n) k ε t a x := by
    rw [curl_lap_identity, hDivA t]
    have hel0 : electro (0 : ScalarField n) a x = 0 := by unfold electro; simp
    rw [hel0, sub_zero, hsq]
    have hlin : lap (maxwellWave3DA (n := n) k ε t a) x =
        Real.cos (waveOmega3D n k * t) * lap (profile3D (n := n) k ε a) x := by
      unfold lap divergence diff electro maxwellWave3DA
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hlin, profile3D_lap]
    unfold maxwellWave3DA
    ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hsq⟩
  · intro t x
    rw [hH0 t x]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero]
    exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0, hasDerivAt_const t 0, hasDerivAt_const t 0⟩
  · intro t a x
    unfold maxwellWave3DA maxwellWave3DE
    have h1 := ((Real.hasDerivAt_cos (waveOmega3D n k * t)).comp t
      ((hasDerivAt_id t).const_mul (waveOmega3D n k))).mul_const (profile3D (n := n) k ε a x)
    refine h1.congr_deriv ?_
    ring
  · intro t a x
    rw [hMagA t a x, hJ0, mul_zero, sub_zero]
    unfold maxwellWave3DA maxwellWave3DE
    have h1 := (((Real.hasDerivAt_sin (waveOmega3D n k * t)).comp t
      ((hasDerivAt_id t).const_mul (waveOmega3D n k))).const_mul (waveOmega3D n k)).mul_const
      (profile3D (n := n) k ε a x)
    refine h1.congr_deriv ?_
    ring
  · intro t
    funext x
    have hdivE : divergence (maxwellWave3DE (n := n) k ε t) x =
        waveOmega3D n k * Real.sin (waveOmega3D n k * t) * divergence (profile3D (n := n) k ε) x := by
      unfold divergence diff maxwellWave3DE
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    unfold gaussDW
    rw [hdivE, profile3D_div_zero k ε hT]
    simp [diracDensity, normSq]

/-! ### 5. Prędkość fermionu vs fotonu przy `p = 0`: `c_F² = 1 + m r` vs `c_γ² = 1` -/

omit [∀ a, NeZero (n a)] in
theorem fermion_dispersion_deriv1 (m r : ℝ) (a : Fin 3) (s : ℝ) :
    HasDerivAt (fun p => diracWilsonDispersionSq m r (Function.update 0 a p))
      (2 * Real.sin s * Real.cos s + 2 * (m + r * (1 - Real.cos s)) * (r * Real.sin s)) s := by
  have hfun : (fun p => diracWilsonDispersionSq m r (Function.update 0 a p)) =
      fun p => Real.sin p ^ 2 + (m + r * (1 - Real.cos p)) ^ 2 := by
    funext p
    unfold diracWilsonDispersionSq
    fin_cases a <;> simp [Fin.sum_univ_three, Function.update, wilsonEffMass] <;> ring
  rw [hfun]
  have h1 : HasDerivAt (fun p => Real.sin p ^ 2) (2 * Real.sin s * Real.cos s) s := by
    refine ((Real.hasDerivAt_sin s).fun_pow 2).congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun p => (m + r * (1 - Real.cos p)) ^ 2)
      (2 * (m + r * (1 - Real.cos s)) * (r * Real.sin s)) s := by
    have hin : HasDerivAt (fun p => m + r * (1 - Real.cos p)) (r * Real.sin s) s := by
      refine (((Real.hasDerivAt_cos s).const_sub 1).const_mul r |>.const_add m).congr_deriv ?_
      ring
    refine (hin.fun_pow 2).congr_deriv ?_
    norm_num
  exact h1.add h2

omit [∀ a, NeZero (n a)] in
/-- **Dokładna krzywizna dyspersji fermionu Wilsona w `p = 0` (`c_F² = 1 + m r`):**
przy skończonym kroku kraty z `m > 0, r > 0` prędkość grupowa fermionu w `p → 0`
wynosi `√(1 + m r)`; zbiega do `c_γ = 1` dla `m = 0` lub w granicy kontinuum `m_lat = h m → 0`. -/
theorem fermion_dispersion_deriv2_at_zero (m r : ℝ) (a : Fin 3) :
    HasDerivAt (deriv (fun p => diracWilsonDispersionSq m r (Function.update 0 a p)))
      (2 * (1 + m * r)) 0 := by
  have hfun : deriv (fun p => diracWilsonDispersionSq m r (Function.update 0 a p)) =
      fun s => 2 * Real.sin s * Real.cos s + 2 * (m + r * (1 - Real.cos s)) * (r * Real.sin s) :=
    funext fun s => (fermion_dispersion_deriv1 m r a s).deriv
  rw [hfun]
  have h1 := ((Real.hasDerivAt_sin 0).const_mul 2).mul (Real.hasDerivAt_cos 0)
  have h2a : HasDerivAt (fun s => 2 * (m + r * (1 - Real.cos s))) (2 * (r * Real.sin 0)) 0 := by
    refine (((Real.hasDerivAt_cos 0).const_sub 1).const_mul r |>.const_add m |>.const_mul 2).congr_deriv ?_
    ring
  have h2b := (Real.hasDerivAt_sin 0).const_mul r
  refine (h1.add (h2a.mul h2b)).congr_deriv ?_
  simp only [Real.sin_zero, Real.cos_zero]
  ring

omit [∀ a, NeZero (n a)] in
/-- **Dokładna krzywizna dyspersji fotonu kratowego w `p = 0` (`c_γ² = 1`).** -/
theorem photon_dispersion_deriv2_at_zero :
    HasDerivAt (deriv (fun p => (2 * Real.sin (p / 2)) ^ 2)) 2 0 := by
  have h1 (s : ℝ) : HasDerivAt (fun p => (2 * Real.sin (p / 2)) ^ 2) (2 * Real.sin s) s := by
    have heq : (fun p => (2 * Real.sin (p / 2)) ^ 2) = fun p => 2 * (1 - Real.cos p) := by
      funext p
      have h2 : p = 2 * (p / 2) := by ring
      have hc : Real.cos p = 1 - 2 * Real.sin (p / 2) ^ 2 := by
        conv_lhs => rw [h2, Real.cos_two_mul']
        linarith [Real.cos_sq_add_sin_sq (p / 2)]
      rw [hc]; ring
    rw [heq]
    refine (((Real.hasDerivAt_cos s).const_sub 1).const_mul 2).congr_deriv ?_
    ring
  have hfun : deriv (fun p => (2 * Real.sin (p / 2)) ^ 2) = fun s => 2 * Real.sin s :=
    funext fun s => (h1 s).deriv
  rw [hfun]
  refine ((Real.hasDerivAt_sin 0).const_mul 2).congr_deriv ?_
  simp

/-! ### 6. Symetria parzystości przestrzennej `P` pełnej sprzężonej dynamiki -/

def paritySite (x : Sites n) : Sites n := fun a => -x a

def paritySpinor (Ψ : DiracField n) : DiracField n :=
  fun x => ((Ψ (paritySite x)).2, (Ψ (paritySite x)).1)

def parityLinks (A : LinkArray n) : LinkArray n :=
  fun a x => -A a (before a (paritySite x))

omit [∀ a, NeZero (n a)] in
theorem paritySite_involutive (x : Sites n) : paritySite (paritySite x) = x := by
  funext a; exact neg_neg (x a)

theorem paritySite_after (a : Fin 3) (x : Sites n) :
    paritySite (after a x) = before a (paritySite x) := by
  funext b
  by_cases h : b = a
  · subst h
    simp only [paritySite, after, before, Function.update_self]
    abel
  · simp only [paritySite, after, before, Function.update_of_ne h]

theorem paritySite_before (a : Fin 3) (x : Sites n) :
    paritySite (before a x) = after a (paritySite x) := by
  funext b
  by_cases h : b = a
  · subst h
    simp only [paritySite, after, before, Function.update_self]
    abel
  · simp only [paritySite, after, before, Function.update_of_ne h]

theorem gridLink_parity (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    gridLink q (parityLinks A) a x = star (gridLink q A a (before a (paritySite x))) := by
  unfold gridLink parityLinks
  rw [mul_neg, phase_neg]

theorem gridLink_parity_before (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    gridLink q (parityLinks A) a (before a x) = star (gridLink q A a (paritySite x)) := by
  rw [gridLink_parity, paritySite_before, before_after]

theorem diracWilsonH_parity_covariant (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) :
    diracWilsonH m r q (parityLinks A) (paritySpinor Ψ) x =
      paritySpinor (diracWilsonH m r q A Ψ) x := by
  have hCov (a : Fin 3) (ψ : Sites n → SeedPair) :
      covDiff q (parityLinks A) a (fun y => ψ (paritySite y)) x =
        -covDiff q A a ψ (paritySite x) := by
    unfold covDiff
    rw [gridLink_parity, star_star, gridLink_parity_before]
    simp only [paritySite_after, paritySite_before]
    rw [← smul_neg, neg_sub]
  have hKin (s : ℝ) (ψ : Sites n → SeedPair) :
      weylKin s q (parityLinks A) (fun y => ψ (paritySite y)) x =
        weylKin (-s) q A ψ (paritySite x) := by
    unfold weylKin
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCov a ψ, pauli_neg, smul_neg, ← neg_smul]
    congr 1
    push_cast
    ring
  have hWil (ψ : Sites n → SeedPair) :
      wilsonLap q (parityLinks A) (fun y => ψ (paritySite y)) x =
        wilsonLap q A ψ (paritySite x) := by
    unfold wilsonLap
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gridLink_parity, star_star, gridLink_parity_before]
    simp only [paritySite_after, paritySite_before]
    abel
  apply Prod.ext
  · simp only [diracWilsonH, massWilsonOp, paritySpinor]
    rw [hKin 1 (fun y => (Ψ y).2), hWil (fun y => (Ψ y).1)]
  · simp only [diracWilsonH, massWilsonOp, paritySpinor]
    have hneg1 : -(-1 : ℝ) = 1 := by norm_num
    rw [hKin (-1) (fun y => (Ψ y).1), hneg1, hWil (fun y => (Ψ y).2)]

theorem diracWilsonCurrent_parity_covariant (r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    diracWilsonCurrent r q (parityLinks A) (paritySpinor Ψ) =
      parityLinks (diracWilsonCurrent r q A Ψ) := by
  funext a x
  have hR : parityLinks (diracWilsonCurrent r q A Ψ) a x =
      -(diracWilsonCurrent r q A Ψ a (before a (paritySite x))) := rfl
  rw [hR]
  unfold diracWilsonCurrent diracCurrent chiralLinkCurrent wilsonLinkCurrent paritySpinor
  rw [gridLink_parity, star_star]
  simp only [paritySite_after]
  obtain ⟨y, hy⟩ : ∃ y, paritySite x = after a y :=
    ⟨before a (paritySite x), (after_before a (paritySite x)).symm⟩
  rw [hy, before_after]
  have hCh (u v : SeedPair) :
      (pairInner u (pauli a (gridLink q A a y • v))).re =
        (pairInner v (pauli a (star (gridLink q A a y) • u))).re := by
    have hconj :
        star (pairInner v (pauli a (star (gridLink q A a y) • u))) =
          pairInner u (pauli a (gridLink q A a y • v)) := by
      rw [pairInner_conj, pauli_hermitian, pauli_smul,
          pairInner_smul_left, pairInner_smul_right, star_star]
    have hre := congrArg Complex.re hconj
    rw [show ∀ z : ℂ, (star z).re = z.re from fun z => Complex.conj_re z] at hre
    exact hre.symm
  have hW :
      (pairInner (Ψ (after a y)).2 (gridLink q A a y • (Ψ y).1) +
       pairInner (Ψ (after a y)).1 (gridLink q A a y • (Ψ y).2)).im =
      -((pairInner (Ψ y).1 (star (gridLink q A a y) • (Ψ (after a y)).2) +
         pairInner (Ψ y).2 (star (gridLink q A a y) • (Ψ (after a y)).1)).im) := by
    have hconj :
        star (pairInner (Ψ y).1 (star (gridLink q A a y) • (Ψ (after a y)).2) +
              pairInner (Ψ y).2 (star (gridLink q A a y) • (Ψ (after a y)).1)) =
        pairInner (Ψ (after a y)).2 (gridLink q A a y • (Ψ y).1) +
        pairInner (Ψ (after a y)).1 (gridLink q A a y • (Ψ y).2) := by
      rw [star_add, pairInner_conj, pairInner_conj, pairInner_smul_left, pairInner_smul_left,
          pairInner_smul_right, pairInner_smul_right, star_star, add_comm]
    have him := congrArg Complex.im hconj
    rw [show ∀ z : ℂ, (star z).im = -z.im from fun z => Complex.conj_im z] at him
    linarith
  change 1 * (pairInner (Ψ (after a y)).2 (pauli a (gridLink q A a y • (Ψ y).2))).re +
    (-1) * (pairInner (Ψ (after a y)).1 (pauli a (gridLink q A a y • (Ψ y).1))).re +
    r * (pairInner (Ψ (after a y)).2 (gridLink q A a y • (Ψ y).1) +
         pairInner (Ψ (after a y)).1 (gridLink q A a y • (Ψ y).2)).im =
    -(1 * (pairInner (Ψ y).1 (pauli a (star (gridLink q A a y) • (Ψ (after a y)).1))).re +
      (-1) * (pairInner (Ψ y).2 (pauli a (star (gridLink q A a y) • (Ψ (after a y)).2))).re +
      r * (pairInner (Ψ y).1 (star (gridLink q A a y) • (Ψ (after a y)).2) +
           pairInner (Ψ y).2 (star (gridLink q A a y) • (Ψ (after a y)).1)).im)
  rw [hCh (Ψ (after a y)).2 (Ψ y).2, hCh (Ψ (after a y)).1 (Ψ y).1, hW]
  ring

theorem flux_parity (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    flux (parityLinks A) a b x = flux A a b (before a (before b (paritySite x))) := by
  unfold flux parityLinks
  rw [paritySite_after, paritySite_after, before_comm a b]
  have h1 : after a (before a (before b (paritySite x))) = before b (paritySite x) :=
    after_before _ _
  have h2 : after b (before a (before b (paritySite x))) = before a (paritySite x) := by
    rw [← before_comm a b, after_before]
  rw [h1, h2]
  ring

theorem magnetic_parity_covariant (A : LinkArray n) :
    magnetic (parityLinks A) = parityLinks (magnetic A) := by
  funext a x
  have hR : parityLinks (magnetic A) a x = -(magnetic A a (before a (paritySite x))) := rfl
  rw [hR]
  unfold magnetic coDiv diff
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [flux_parity, flux_parity, paritySite_before, before_after, before_comm a b]
  ring

/-- **Symetria parzystości przestrzennej `P` pełnej sprzężonej dynamiki `DiracMaxwellDynamics`.** -/
theorem dynamics_parity_covariant (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) :
    DiracMaxwellDynamics m r q
      (fun t => paritySpinor (Ψ t)) (fun t => parityLinks (A t)) (fun t => parityLinks (E t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t x
    obtain ⟨h11, h12, h21, h22⟩ := hDyn.1 t (paritySite x)
    rw [diracWilsonH_parity_covariant]
    exact ⟨h21, h22, h11, h12⟩
  · intro t a x
    unfold parityLinks
    exact (hDyn.2.1 t a (before a (paritySite x))).neg
  · intro t a x
    rw [magnetic_parity_covariant, diracWilsonCurrent_parity_covariant]
    unfold parityLinks
    refine (hDyn.2.2 t a (before a (paritySite x))).neg.congr_deriv ?_
    ring

end Lattice

#print axioms matterEnergy_abs_le
#print axioms emEnergy_uniform_bound
#print axioms flux_bianchi_zero
#print axioms singleSpecies_bgZero_forces_zero
#print axioms wilson_diamagnetic_derivative_restFrame
#print axioms wilson_diamagnetic_derivative_vacuum
#print axioms polBasis1_transverse
#print axioms polBasis2_transverse
#print axioms polBasis3_transverse
#print axioms exists_two_indep_transverse_pols
#print axioms maxwellWave3D_witness
#print axioms fermion_dispersion_deriv2_at_zero
#print axioms photon_dispersion_deriv2_at_zero
#print axioms dynamics_parity_covariant

end SeedCore.L5_DiracMaxwellPhysics
