import SeedCore.L5_CoulombAndGreen

/-!
# SeedCore.L5_SolitonNoGo — Twierdzenia no-go dla klasycznych c-liczbowych solitonów i ładunku ciągłego

Fala 10 — formalizuje na dowolnym 3-torusie `Sites n` (bez `sorry`, wyłącznie na standardowych
aksjomatach) trzy strukturalne bariery klasycznych c-liczbowych modeli fermionowo-elektromagnetycznych
kluczowe dla protokołu OpenWave (kryteria 01.a–b, 03.c, 08.b–c):

1. **Ciągła rodzina ładunków w pustej próżni (`twoSpecies_continuous_charge_family`):**
   w układzie dwugatunkowym `DiracMaxwellTwoSpecies` przy `bg ≡ 0` dla KAŻDEJ liczby dodatniej `Q > 0`
   (w tym dowolnie małej `Q = 1/2, 1/100, ...`) istnieje globalne rozwiązanie `∃!` na całym `ℝ`
   z dokładnym więzem Gaussa `twoSpeciesGauss = 0`, stałą normą obu gatunków równą `Q` oraz
   strumieniem elektrycznym przez brzeg `{xp}` równym dokładnie `q * Q`.
   Dowodzi to, że sam układ c-liczbowy nie kwantuje ładunku (nie zamyka OpenWave 01.a).
2. **Zakaz pełnej anihilacji do czystego promieniowania (`twoSpecies_no_complete_annihilation`):**
   dla każdego rozwiązania `DiracMaxwellTwoSpecies` o niezerowej początkowej normie materii
   (`0 < ∑ ρp(0)`) nie istnieje chwila `t : ℝ`, w której pole materii `Ψp t` znika tożsamościowo.
3. **Dokładna tożsamość defektu Legendrea–Wiriału (`stationary_nonlinear_legendre_virial_defect`)
   i ścisły defekt zegara dla przyciągającego Solera (`soler_clock_defect_strict_pos`):**
   dla dowolnego stanu stacjonarnego nieliniowego układu `H_DW(A) Ψ₀ + F'(s)(ψ_R, ψ_L) = ω Ψ₀`
   (`s_x = 2 Re ⟨ψ_L, ψ_R⟩`) zachodzi dokładnie:
   `E_tot - ω * N₀ = emEnergy A₀ E₀ + ∑ x, (F (s x) - s x * F' (s x))`.
   W szczególności dla przyciągającego potencjału Solera `F(s) = -(gS / 2) s²` (`gS > 0`):
   `E_tot - ω * N₀ = emEnergy A₀ E₀ + (gS / 2) * ∑ x, (s x)² ≥ 0`,
   a dla dowolnego stanu z `∃ x, s x ≠ 0` lub `0 < emEnergy` zachodzi ŚCIŚLE `ω * N₀ < E_tot`
   (formalne wyjaśnienie rozjazdu zegara `E_tot ≠ ω` z serii 9 OpenWave 03.c).

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_SolitonNoGo

open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_CoulombAndGreen
open scoped BigOperators

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Ciągła rodzina ładunków w pustej próżni (`bg ≡ 0`) — bariera OpenWave 01.a -/

/-- Zlokalizowany spinor o dowolnej dodatniej normie `Q > 0` w węźle `x₀`. -/
def scaledLocalizedSpinor (Q : ℝ) (x₀ : Sites n) : DiracField n :=
  fun x => if x = x₀ then ((((Real.sqrt Q : ℝ) : ℂ), (0 : ℂ)), ((0 : ℂ), (0 : ℂ))) else (0, 0)

omit [∀ a, NeZero (n a)] in
theorem diracDensity_scaledLocalizedSpinor {Q : ℝ} (hQ : 0 ≤ Q) (x₀ x : Sites n) :
    diracDensity (scaledLocalizedSpinor Q x₀ x) = if x = x₀ then Q else 0 := by
  unfold scaledLocalizedSpinor
  by_cases h : x = x₀
  · subst h
    simp only [↓reduceIte, diracDensity, normSq, norm_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hQ]
    norm_num
  · simp [h, diracDensity, normSq]

omit [∀ a, NeZero (n a)] in
theorem sum_diracDensity_scaledLocalizedSpinor {Q : ℝ} (hQ : 0 ≤ Q) (x₀ : Sites n) :
    (∑ x : Sites n, diracDensity (scaledLocalizedSpinor Q x₀ x)) = Q := by
  simp [diracDensity_scaledLocalizedSpinor hQ]

/-- **Twierdzenie No-Go (brak kwantyzacji ładunku w klasycznym `DiracMaxwellTwoSpecies`):**
dla KAŻDEJ liczby rzeczywistej `Q > 0` (w tym ułamkowej `Q = 1/2, 1/1000, ...`) oraz rozdzielonych
węzłów `xp ≠ xm` istnieje globalne rozwiązanie `∃!` na całym `ℝ` przy zerowym tle `bg ≡ 0`,
które w `t = 0` ma strumień Gaussa przez brzeg pudełka `{xp}` równy dokładnie `q * Q`,
a wzdłuż całej ewolucji zachowuje `twoSpeciesGauss = 0` i normy obu gatunków równe `Q`. -/
theorem twoSpecies_continuous_charge_family (m r q Q : ℝ) (hQ : 0 < Q)
    (xp xm : Sites n) (hne : xp ≠ xm) (A₀ : LinkArray n) :
    ∃ E₀ : LinkArray n,
      twoSpeciesGauss q (scaledLocalizedSpinor Q xp) (scaledLocalizedSpinor Q xm) E₀ = 0 ∧
      boundaryFlux E₀ {xp} = q * Q ∧
      ∃! sol : ℝ → State2 n,
        sol 0 = ((scaledLocalizedSpinor Q xp, scaledLocalizedSpinor Q xm), (A₀, E₀)) ∧
        DiracMaxwellTwoSpecies m r q
          (fun t => (sol t).1.1) (fun t => (sol t).1.2)
          (fun t => (sol t).2.1) (fun t => (sol t).2.2) ∧
        (∀ t : ℝ, twoSpeciesGauss q (sol t).1.1 (sol t).1.2 (sol t).2.2 = 0) ∧
        (∀ t : ℝ, (∑ x : Sites n, diracDensity ((sol t).1.1 x)) = Q) ∧
        (∀ t : ℝ, (∑ x : Sites n, diracDensity ((sol t).1.2 x)) = Q) := by
  have hNeut :
      (∑ x : Sites n, diracDensity (scaledLocalizedSpinor Q xp x)) =
      ∑ x : Sites n, diracDensity (scaledLocalizedSpinor Q xm x) := by
    rw [sum_diracDensity_scaledLocalizedSpinor hQ.le, sum_diracDensity_scaledLocalizedSpinor hQ.le]
  obtain ⟨E₀, ⟨hG0, _⟩, _⟩ :=
    twoSpecies_neutral_gauss_solvable q (scaledLocalizedSpinor Q xp) (scaledLocalizedSpinor Q xm) hNeut
  have hFlux : boundaryFlux E₀ {xp} = q * Q := by
    rw [← discrete_gauss_ostrogradsky, Finset.sum_singleton]
    have hx := congrFun hG0 xp
    unfold twoSpeciesGauss at hx
    rw [diracDensity_scaledLocalizedSpinor hQ.le, diracDensity_scaledLocalizedSpinor hQ.le] at hx
    simp only [↓reduceIte, hne, sub_zero, Pi.zero_apply] at hx
    linarith
  obtain ⟨sol, ⟨h0, hdyn⟩, huniq⟩ :=
    twoSpecies_global_well_posed m r q (scaledLocalizedSpinor Q xp) (scaledLocalizedSpinor Q xm) A₀ E₀
  have h0P : (sol 0).1.1 = scaledLocalizedSpinor Q xp := congrArg (fun p : State2 n => p.1.1) h0
  have h0M : (sol 0).1.2 = scaledLocalizedSpinor Q xm := congrArg (fun p : State2 n => p.1.2) h0
  have h0E : (sol 0).2.2 = E₀ := congrArg (fun p : State2 n => p.2.2) h0
  refine ⟨E₀, hG0, hFlux, sol, ⟨h0, hdyn, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    have hg := twoSpecies_gauss_conserved m r q
      (fun s => (sol s).1.1) (fun s => (sol s).1.2) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hdyn t 0
    rw [h0P, h0M, h0E, hG0] at hg
    exact hg
  · intro t
    have hn := (twoSpecies_norms_conserved m r q
      (fun s => (sol s).1.1) (fun s => (sol s).1.2) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hdyn t 0).1
    rw [h0P, sum_diracDensity_scaledLocalizedSpinor hQ.le] at hn
    exact hn
  · intro t
    have hn := (twoSpecies_norms_conserved m r q
      (fun s => (sol s).1.1) (fun s => (sol s).1.2) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hdyn t 0).2
    rw [h0M, sum_diracDensity_scaledLocalizedSpinor hQ.le] at hn
    exact hn
  · rintro sol' ⟨h0', hdyn', _⟩
    exact huniq sol' ⟨h0', hdyn'⟩

/-! ### 2. Zakaz pełnej anihilacji materii do czystego promieniowania (bariera OpenWave 08.b–c) -/

/-- **Twierdzenie No-Go (brak pełnej anihilacji w `DiracMaxwellTwoSpecies`):**
jeśli początkowa norma gatunku `Ψp` jest dodatnia, to w żadnej chwili `t : ℝ` pole `Ψp t`
nie może zniknąć do próżni `0`. -/
theorem twoSpecies_no_complete_annihilation (m r q : ℝ)
    (Ψp Ψm : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellTwoSpecies m r q Ψp Ψm A E)
    (hPos : 0 < ∑ x : Sites n, diracDensity (Ψp 0 x)) (t : ℝ) :
    ¬ (∀ x : Sites n, Ψp t x = (0, 0)) := by
  intro hZero
  have hcons := (twoSpecies_norms_conserved m r q Ψp Ψm A E hDyn t 0).1
  have hsum0 : (∑ x : Sites n, diracDensity (Ψp t x)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hZero x]
    simp [diracDensity, normSq]
  linarith

/-! ### 3. Dokładny defekt Legendrea–Wiriału dla stanów stacjonarnych i bariera zegara Solera -/

/-- Skalarny kondensat Diraca `bar Ψ Ψ = 2 Re ⟨ψ_L, ψ_R⟩`. -/
def scalarCond (ψ : DiracSpinor) : ℝ :=
  (pairInner ψ.1 ψ.2 + pairInner ψ.2 ψ.1).re

/-- **Dokładna tożsamość defektu Legendrea–Wiriału dla dowolnej lokalnej nieliniowości `F(bar Ψ Ψ)`:**
jeśli `(Ψ₀, A₀, E₀)` spełnia stacjonarne równanie własne
`H_DW(A₀) Ψ₀ + F'(s_x) (ψ_R, ψ_L) = ω Ψ₀`, to:
`E_tot - ω * N₀ = emEnergy A₀ E₀ + ∑ x, (F (s x) - s x * F' (s x))`. -/
theorem stationary_nonlinear_legendre_virial_defect (m r q ω : ℝ)
    (F F' : ℝ → ℝ) (Ψ₀ : DiracField n) (A₀ E₀ : LinkArray n)
    (hStat : ∀ x : Sites n,
      diracWilsonH m r q A₀ Ψ₀ x +
        (((F' (scalarCond (Ψ₀ x)) : ℝ) : ℂ) • (Ψ₀ x).2,
         ((F' (scalarCond (Ψ₀ x)) : ℝ) : ℂ) • (Ψ₀ x).1) =
      (ω : ℂ) • Ψ₀ x) :
    let N0 := ∑ x : Sites n, diracDensity (Ψ₀ x)
    let Etot := emEnergy A₀ E₀ + matterEnergy m r q A₀ Ψ₀ + ∑ x : Sites n, F (scalarCond (Ψ₀ x))
    Etot - ω * N0 =
      emEnergy A₀ E₀ + ∑ x : Sites n, (F (scalarCond (Ψ₀ x)) - scalarCond (Ψ₀ x) * F' (scalarCond (Ψ₀ x))) := by
  intro N0 Etot
  have hPt (x : Sites n) :
      (diracInner (Ψ₀ x) (diracWilsonH m r q A₀ Ψ₀ x)).re +
        scalarCond (Ψ₀ x) * F' (scalarCond (Ψ₀ x)) =
      ω * diracDensity (Ψ₀ x) := by
    have hEq := congrArg (fun φ => (diracInner (Ψ₀ x) φ).re) (hStat x)
    have hLHS :
        (diracInner (Ψ₀ x)
          (diracWilsonH m r q A₀ Ψ₀ x +
            (((F' (scalarCond (Ψ₀ x)) : ℝ) : ℂ) • (Ψ₀ x).2,
             ((F' (scalarCond (Ψ₀ x)) : ℝ) : ℂ) • (Ψ₀ x).1))).re =
        (diracInner (Ψ₀ x) (diracWilsonH m r q A₀ Ψ₀ x)).re +
          scalarCond (Ψ₀ x) * F' (scalarCond (Ψ₀ x)) := by
      have hadd :
          diracInner (Ψ₀ x)
            (diracWilsonH m r q A₀ Ψ₀ x +
              (((F' (scalarCond (Ψ₀ x)) : ℝ) : ℂ) • (Ψ₀ x).2,
               ((F' (scalarCond (Ψ₀ x)) : ℝ) : ℂ) • (Ψ₀ x).1)) =
          diracInner (Ψ₀ x) (diracWilsonH m r q A₀ Ψ₀ x) +
            ((F' (scalarCond (Ψ₀ x)) : ℝ) : ℂ) *
              (pairInner (Ψ₀ x).1 (Ψ₀ x).2 + pairInner (Ψ₀ x).2 (Ψ₀ x).1) := by
        simp only [diracInner, Prod.fst_add, Prod.snd_add, pairInner_add_right,
          pairInner_smul_right]
        ring
      rw [hadd, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      unfold scalarCond
      ring
    have hRHS : (diracInner (Ψ₀ x) ((ω : ℂ) • Ψ₀ x)).re = ω * diracDensity (Ψ₀ x) := by
      have hsm : diracInner (Ψ₀ x) ((ω : ℂ) • Ψ₀ x) = (ω : ℂ) * (diracDensity (Ψ₀ x) : ℂ) := by
        rw [← diracInner_self]
        simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]
      rw [hsm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]
      ring
    linarith [hEq, hLHS, hRHS]
  have hSum :
      matterEnergy m r q A₀ Ψ₀ + ∑ x : Sites n, scalarCond (Ψ₀ x) * F' (scalarCond (Ψ₀ x)) =
        ω * N0 := by
    unfold matterEnergy N0
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => hPt x
  have hSub :
      (∑ x : Sites n, (F (scalarCond (Ψ₀ x)) - scalarCond (Ψ₀ x) * F' (scalarCond (Ψ₀ x)))) =
      (∑ x : Sites n, F (scalarCond (Ψ₀ x))) -
      (∑ x : Sites n, scalarCond (Ψ₀ x) * F' (scalarCond (Ψ₀ x))) :=
    Finset.sum_sub_distrib _ _
  unfold Etot
  linarith [hSum, hSub]

/-- **Ścisły defekt zegara w przyciągającym modelu Diraca–Wilsona–Solera–Maxwella (`gS > 0`):**
dla `F(s) = -(gS / 2) s²`, `F'(s) = -gS s` zachodzi dokładnie:
`E_tot - ω * N₀ = emEnergy A₀ E₀ + (gS / 2) * ∑ x, (scalarCond (Ψ₀ x))² ≥ 0`,
a dla dowolnego nietrywialnego stanu (`(∃ x, scalarCond (Ψ₀ x) ≠ 0) ∨ 0 < emEnergy A₀ E₀`)
relacja zegara `E_tot = ω * N₀` jest FORMALNIE NIEMOŻLIWA (`ω * N₀ < E_tot`). -/
theorem soler_clock_defect_strict_pos (m r q gS ω : ℝ) (hgS : 0 < gS)
    (Ψ₀ : DiracField n) (A₀ E₀ : LinkArray n)
    (hStat : ∀ x : Sites n,
      diracWilsonH m r q A₀ Ψ₀ x +
        (((-gS * scalarCond (Ψ₀ x) : ℝ) : ℂ) • (Ψ₀ x).2,
         ((-gS * scalarCond (Ψ₀ x) : ℝ) : ℂ) • (Ψ₀ x).1) =
      (ω : ℂ) • Ψ₀ x) :
    let N0 := ∑ x : Sites n, diracDensity (Ψ₀ x)
    let Etot := emEnergy A₀ E₀ + matterEnergy m r q A₀ Ψ₀ -
      (gS / 2) * ∑ x : Sites n, (scalarCond (Ψ₀ x)) ^ 2
    Etot - ω * N0 = emEnergy A₀ E₀ + (gS / 2) * ∑ x : Sites n, (scalarCond (Ψ₀ x)) ^ 2 ∧
    ω * N0 ≤ Etot ∧
    (((∃ x : Sites n, scalarCond (Ψ₀ x) ≠ 0) ∨ 0 < emEnergy A₀ E₀) → ω * N0 < Etot) := by
  intro N0 Etot
  let F : ℝ → ℝ := fun s => -(gS / 2) * s ^ 2
  let F' : ℝ → ℝ := fun s => -gS * s
  have hDef := stationary_nonlinear_legendre_virial_defect m r q ω F F' Ψ₀ A₀ E₀ hStat
  have hFsum : (∑ x : Sites n, F (scalarCond (Ψ₀ x))) =
      -((gS / 2) * ∑ x : Sites n, (scalarCond (Ψ₀ x)) ^ 2) := by
    unfold F
    rw [← Finset.mul_sum]
    ring
  have hRsum :
      (∑ x : Sites n, (F (scalarCond (Ψ₀ x)) - scalarCond (Ψ₀ x) * F' (scalarCond (Ψ₀ x)))) =
      (gS / 2) * ∑ x : Sites n, (scalarCond (Ψ₀ x)) ^ 2 := by
    unfold F F'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hEq : Etot - ω * N0 = emEnergy A₀ E₀ + (gS / 2) * ∑ x : Sites n, (scalarCond (Ψ₀ x)) ^ 2 := by
    unfold Etot N0
    linarith [hDef, hFsum, hRsum]
  have hEMnn : 0 ≤ emEnergy A₀ E₀ := by
    unfold emEnergy
    have h1 : 0 ≤ ∑ a : Fin 3, ∑ x : Sites n, (E₀ a x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ x : Sites n, (flux A₀ 0 1 x ^ 2 + flux A₀ 0 2 x ^ 2 + flux A₀ 1 2 x ^ 2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hSnn : 0 ≤ (gS / 2) * ∑ x : Sites n, (scalarCond (Ψ₀ x)) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨hEq, by linarith, ?_⟩
  rintro (⟨x₀, hx₀⟩ | hEMpos)
  · have hxpos : 0 < (scalarCond (Ψ₀ x₀)) ^ 2 := sq_pos_of_ne_zero hx₀
    have hle : (scalarCond (Ψ₀ x₀)) ^ 2 ≤ ∑ x : Sites n, (scalarCond (Ψ₀ x)) ^ 2 :=
      Finset.single_le_sum (fun x _ => sq_nonneg (scalarCond (Ψ₀ x))) (Finset.mem_univ x₀)
    have hSpos : 0 < (gS / 2) * ∑ x : Sites n, (scalarCond (Ψ₀ x)) ^ 2 :=
      mul_pos (by linarith) (lt_of_lt_of_le hxpos hle)
    linarith
  · linarith

end Lattice

#print axioms twoSpecies_continuous_charge_family
#print axioms twoSpecies_no_complete_annihilation
#print axioms stationary_nonlinear_legendre_virial_defect
#print axioms soler_clock_defect_strict_pos

end SeedCore.L5_SolitonNoGo
