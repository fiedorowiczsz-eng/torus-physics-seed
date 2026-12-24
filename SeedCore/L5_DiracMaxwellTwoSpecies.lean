import SeedCore.L5_DiracMaxwellPhysics
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# SeedCore.L5_DiracMaxwellTwoSpecies — Neutralny układ dwugatunkowy (`+q, -q`) w pustej próżni (`bg ≡ 0`)

Usuwa strukturalną barierę torusa dla 1 gatunku (`singleSpecies_bgZero_forces_zero`):
dwa 4-spinory Diraca–Wilsona `Ψ₊` (ładunek `+q`) i `Ψ₋` (ładunek `-q`) sprzężone ze wspólnym
polem elektromagnetycznym `(A, E)` bez żadnego sztucznego tła neutralizującego (`bg ≡ 0`):
1. **Dokładne prawa zachowania (`bg = 0`):**
   - `twoSpecies_norms_conserved`: osobne zachowanie norm obu gatunków `∑ ρ₊` i `∑ ρ₋`,
   - `twoSpecies_gauss_conserved`: `div E - q (ρ₊ - ρ₋) = const` (bez `bg`),
   - `twoSpecies_totalEnergy_conserved`: zachowanie `emEnergy + matterEnergy(+q, Ψ₊) + matterEnergy(-q, Ψ₋)`,
   - `twoSpecies_emEnergy_uniform_bound`: jednostajne ograniczenie `emEnergy` dla wszystkich `t : ℝ`.
2. **Dokładne symetrie pełnej sprzężonej dynamiki:**
   - `twoSpecies_gauge_covariant`: lokalna kowariancja `U(1)` (`Ψ₊ ↦ e^{iqh} Ψ₊`, `Ψ₋ ↦ e^{-iqh} Ψ₋`),
   - `twoSpecies_chargeSwap_symmetry`: **ścisła symetria zamiany ładunków**
     `(Ψ₊, Ψ₋, A, E) ↦ (Ψ₋, Ψ₊, -A, -E)` zachowująca `DiracMaxwellTwoSpecies`, `twoSpeciesGauss = 0`
     oraz `twoSpeciesTotalEnergy`!
3. **Znak oddziaływania Coulomba i zlokalizowany dipol w pustej próżni (`bg = 0`):**
   - `twoSpecies_neutral_gauss_solvable`: dla dowolnych `Ψ₊, Ψ₋` o równej normie (`∑ ρ₊ = ∑ ρ₋`)
     istnieje jedyne pole elektryczne minimalnej energii spełniające `twoSpeciesGauss = 0`.
   - `coulomb_dipole_strictly_positive_energy`: dla rozdzielonego dipola (`x₊ ≠ x₋`, `0` poza dwoma węzłami)
     energia elektrostatyczna minimalnego pola jest ściśle dodatnia (`0 < linkEnergy E₀`), a przy
     pokryciu ładunków (`x₊ = x₋`) spada dokładnie do `0` (`E₀ = 0`).
4. **Globalne istnienie i jednoznaczność (`twoSpecies_global_well_posed`) i globalny problem Cauchy'ego
   dla zlokalizowanego dipola w pustej próżni (`twoSpecies_localized_dipole_cauchy`).**

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore L0_Seed SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L3_LatticeHodge
open SeedCore.L5_DiracMaxwellPhysics
open SeedAlternatives hiding pauli
open scoped BigOperators Topology NNReal
open Set Filter

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Definicja układu dwugatunkowego (`+q`, `-q`, `bg ≡ 0`) -/

def twoSpeciesCurrent (r q : ℝ) (A : LinkArray n) (Ψp Ψm : DiracField n) : LinkArray n :=
  fun a x => diracWilsonCurrent r q A Ψp a x - diracWilsonCurrent r (-q) A Ψm a x

def twoSpeciesGauss (q : ℝ) (Ψp Ψm : DiracField n) (E : LinkArray n) : Sites n → ℝ :=
  fun x => divergence E x - q * (diracDensity (Ψp x) - diracDensity (Ψm x))

def twoSpeciesTotalEnergy (m r q : ℝ) (Ψp Ψm : DiracField n) (A E : LinkArray n) : ℝ :=
  emEnergy A E + matterEnergy m r q A Ψp + matterEnergy m r (-q) A Ψm

/-- Sprzężona dynamika dwugatunkowa Diraca–Wilsona–Maxwella w pustej próżni (`bg ≡ 0`). -/
def DiracMaxwellTwoSpecies (m r q : ℝ)
    (Ψp Ψm : ℝ → DiracField n) (A E : ℝ → LinkArray n) : Prop :=
  (∀ t x,
    HasDerivAt (fun s => (Ψp s x).1.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψp t) x).1.1) t ∧
    HasDerivAt (fun s => (Ψp s x).1.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψp t) x).1.2) t ∧
    HasDerivAt (fun s => (Ψp s x).2.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψp t) x).2.1) t ∧
    HasDerivAt (fun s => (Ψp s x).2.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψp t) x).2.2) t) ∧
  (∀ t x,
    HasDerivAt (fun s => (Ψm s x).1.1) (-Complex.I * (diracWilsonH m r (-q) (A t) (Ψm t) x).1.1) t ∧
    HasDerivAt (fun s => (Ψm s x).1.2) (-Complex.I * (diracWilsonH m r (-q) (A t) (Ψm t) x).1.2) t ∧
    HasDerivAt (fun s => (Ψm s x).2.1) (-Complex.I * (diracWilsonH m r (-q) (A t) (Ψm t) x).2.1) t ∧
    HasDerivAt (fun s => (Ψm s x).2.2) (-Complex.I * (diracWilsonH m r (-q) (A t) (Ψm t) x).2.2) t) ∧
  (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
  (∀ t a x, HasDerivAt (fun s => E s a x)
    (magnetic (A t) a x - q * twoSpeciesCurrent r q (A t) (Ψp t) (Ψm t) a x) t)

/-! ### 2. Prawa zachowania: obie normy, więz Gaussa (`bg = 0`), energia i ograniczenie EM -/

private theorem density_rate_of_dirac (m r q : ℝ)
    {Ψ : ℝ → DiracField n} {A : ℝ → LinkArray n} {t : ℝ}
    (hΨ : ∀ x,
      HasDerivAt (fun s => (Ψ s x).1.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).1.1) t ∧
      HasDerivAt (fun s => (Ψ s x).1.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).1.2) t ∧
      HasDerivAt (fun s => (Ψ s x).2.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).2.1) t ∧
      HasDerivAt (fun s => (Ψ s x).2.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).2.2) t)
    (x : Sites n) :
    HasDerivAt (fun s => diracDensity (Ψ s x))
      (2 * (diracInner (Ψ t x) (diracWilsonH m r q (A t) (Ψ t) x)).im) t := by
  obtain ⟨h11, h12, h21, h22⟩ := hΨ x
  have hsq {f : ℝ → ℂ} {v : ℂ} (hf : HasDerivAt f v t) :
      HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (star (f t) * v).re) t := by
    have h1 : (fun s => ‖f s‖ ^ 2) = fun s => (f s).re ^ 2 + (f s).im ^ 2 := by
      funext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1]
    have hre : HasDerivAt (fun s => (f s).re) v.re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
    have him : HasDerivAt (fun s => (f s).im) v.im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
    refine ((hre.fun_pow 2).add (him.fun_pow 2)).congr_deriv ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have d1 := ((hsq h11).add (hsq h12)).add ((hsq h21).add (hsq h22))
  have hEq : (fun s => diracDensity (Ψ s x)) =
      fun s => (‖(Ψ s x).1.1‖ ^ 2 + ‖(Ψ s x).1.2‖ ^ 2) +
               (‖(Ψ s x).2.1‖ ^ 2 + ‖(Ψ s x).2.2‖ ^ 2) := by funext s; rfl
  rw [hEq]
  refine d1.congr_deriv ?_
  have hImRe (z w : ℂ) : (star z * (-Complex.I * w)).re = (star z * w).im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]; ring
  simp only [diracInner, pairInner, Complex.add_im, hImRe]; ring

theorem twoSpecies_norms_conserved (m r q : ℝ)
    (Ψp Ψm : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellTwoSpecies m r q Ψp Ψm A E) (u v : ℝ) :
    (∑ x : Sites n, diracDensity (Ψp u x)) = (∑ x : Sites n, diracDensity (Ψp v x)) ∧
    (∑ x : Sites n, diracDensity (Ψm u x)) = (∑ x : Sites n, diracDensity (Ψm v x)) := by
  have hOne (q' : ℝ) (Ψ : ℝ → DiracField n)
      (hΨ : ∀ t x,
        HasDerivAt (fun s => (Ψ s x).1.1) (-Complex.I * (diracWilsonH m r q' (A t) (Ψ t) x).1.1) t ∧
        HasDerivAt (fun s => (Ψ s x).1.2) (-Complex.I * (diracWilsonH m r q' (A t) (Ψ t) x).1.2) t ∧
        HasDerivAt (fun s => (Ψ s x).2.1) (-Complex.I * (diracWilsonH m r q' (A t) (Ψ t) x).2.1) t ∧
        HasDerivAt (fun s => (Ψ s x).2.2) (-Complex.I * (diracWilsonH m r q' (A t) (Ψ t) x).2.2) t) :
      (∑ x : Sites n, diracDensity (Ψ u x)) = ∑ x : Sites n, diracDensity (Ψ v x) := by
    have hrate (t : ℝ) : HasDerivAt (fun s => ∑ x : Sites n, diracDensity (Ψ s x)) 0 t := by
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
        density_rate_of_dirac m r q' (hΨ t) x).congr_deriv ?_
      have hneg :
          (∑ x : Sites n, 2 * (diracInner (Ψ t x) (diracWilsonH m r q' (A t) (Ψ t) x)).im) =
          -(∑ x : Sites n, divergence (diracWilsonCurrent r q' (A t) (Ψ t)) x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        linarith [diracWilson_local_continuity m r q' (A t) (Ψ t) x]
      rw [hneg, divergence_sum, neg_zero]
    exact is_const_of_deriv_eq_zero
      (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) u v
  exact ⟨hOne q Ψp hDyn.1, hOne (-q) Ψm hDyn.2.1⟩

/-- **Ścisłe zachowanie więzu Gaussa bez tła (`bg ≡ 0`) w układzie dwugatunkowym.** -/
theorem twoSpecies_gauss_conserved (m r q : ℝ)
    (Ψp Ψm : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellTwoSpecies m r q Ψp Ψm A E) (u v : ℝ) :
    twoSpeciesGauss q (Ψp u) (Ψm u) (E u) = twoSpeciesGauss q (Ψp v) (Ψm v) (E v) := by
  funext x
  have hrate (t : ℝ) : HasDerivAt (fun s => twoSpeciesGauss q (Ψp s) (Ψm s) (E s) x) 0 t := by
    have hdivE : HasDerivAt (fun s => divergence (E s) x)
        (divergence (fun a y => magnetic (A t) a y - q * twoSpeciesCurrent r q (A t) (Ψp t) (Ψm t) a y) x) t := by
      unfold divergence diff
      exact HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
        (hDyn.2.2.2 t a x).sub (hDyn.2.2.2 t a (before a x))
    have hdP := density_rate_of_dirac m r q (hDyn.1 t) x
    have hdM := density_rate_of_dirac m r (-q) (hDyn.2.1 t) x
    unfold twoSpeciesGauss
    refine (hdivE.sub ((hdP.sub hdM).const_mul q)).congr_deriv ?_
    have hsplit :
        divergence (fun a y => magnetic (A t) a y - q * twoSpeciesCurrent r q (A t) (Ψp t) (Ψm t) a y) x =
        divergence (magnetic (A t)) x -
          q * (divergence (diracWilsonCurrent r q (A t) (Ψp t)) x -
               divergence (diracWilsonCurrent r (-q) (A t) (Ψm t)) x) := by
      unfold divergence diff twoSpeciesCurrent
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      ring
    rw [hsplit, divergence_magnetic]
    linear_combination (-q) * diracWilson_local_continuity m r q (A t) (Ψp t) x +
      q * diracWilson_local_continuity m r (-q) (A t) (Ψm t) x
  exact is_const_of_deriv_eq_zero
    (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) u v

private theorem matterEnergy_work_of_dirac_faraday (m r q : ℝ)
    {Ψ : ℝ → DiracField n} {A E : ℝ → LinkArray n} {t : ℝ}
    (hΨ : ∀ x,
      HasDerivAt (fun s => (Ψ s x).1.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).1.1) t ∧
      HasDerivAt (fun s => (Ψ s x).1.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).1.2) t ∧
      HasDerivAt (fun s => (Ψ s x).2.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).2.1) t ∧
      HasDerivAt (fun s => (Ψ s x).2.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).2.2) t)
    (hA : ∀ a x, HasDerivAt (fun s => A s a x) (-E t a x) t) :
    HasDerivAt (fun s => matterEnergy m r q (A s) (Ψ s))
      (q * ∑ a : Fin 3, ∑ x : Sites n, E t a x * diracWilsonCurrent r q (A t) (Ψ t) a x) t := by
  -- Wykorzystujemy gotowy dowód z `matterEnergy_work` przez chwilową trajektorię pomocniczą
  -- (lub bezpośrednio z `matterEnergy_eq_linkDecomp` i `matterEnergy_psi_stationary`):
  have hre {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun s => (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hPair {u v : ℝ → SeedPair} {du dv : SeedPair}
      (hu1 : HasDerivAt (fun s => (u s).1) du.1 t)
      (hu2 : HasDerivAt (fun s => (u s).2) du.2 t)
      (hv1 : HasDerivAt (fun s => (v s).1) dv.1 t)
      (hv2 : HasDerivAt (fun s => (v s).2) dv.2 t) :
      HasDerivAt (fun s => pairInner (u s) (v s)) (pairInner du (v t) + pairInner (u t) dv) t := by
    have h := (hu1.star.mul hv1).add (hu2.star.mul hv2)
    refine h.congr_deriv ?_
    simp only [pairInner]; ring
  have hPauli (a : Fin 3) {u : ℝ → SeedPair} {du : SeedPair}
      (hu1 : HasDerivAt (fun s => (u s).1) du.1 t)
      (hu2 : HasDerivAt (fun s => (u s).2) du.2 t) :
      HasDerivAt (fun s => (pauli a (u s)).1) (pauli a du).1 t ∧
      HasDerivAt (fun s => (pauli a (u s)).2) (pauli a du).2 t := by
    fin_cases a
    · simp only [pauli, linearStep]
      exact ⟨(hu1.const_mul 0).add (hu2.const_mul 1), (hu1.const_mul 1).add (hu2.const_mul 0)⟩
    · simp only [pauli, linearStep]
      exact ⟨(hu1.const_mul 0).add (hu2.const_mul (-Complex.I)),
             (hu1.const_mul Complex.I).add (hu2.const_mul 0)⟩
    · simp only [pauli, linearStep]
      exact ⟨(hu1.const_mul 1).add (hu2.const_mul 0), (hu1.const_mul 0).add (hu2.const_mul (-1))⟩
  let dΨ : DiracField n := fun x =>
    ((-Complex.I) • (diracWilsonH m r q (A t) (Ψ t) x).1,
     (-Complex.I) • (diracWilsonH m r q (A t) (Ψ t) x).2)
  have hLocDeriv : ∃ dLoc : ℝ, HasDerivAt (fun s => localMassEnergy m r (Ψ s)) dLoc t := by
    have hx : ∀ x : Sites n, ∃ d : ℝ, HasDerivAt
        (fun s => (m + 3 * r) * (pairInner (Ψ s x).1 (Ψ s x).2 + pairInner (Ψ s x).2 (Ψ s x).1).re)
        d t := by
      intro x
      obtain ⟨h11, h12, h21, h22⟩ := hΨ x
      have h1 := hPair (u := fun s => (Ψ s x).1) (v := fun s => (Ψ s x).2)
        (du := (dΨ x).1) (dv := (dΨ x).2) h11 h12 h21 h22
      have h2 := hPair (u := fun s => (Ψ s x).2) (v := fun s => (Ψ s x).1)
        (du := (dΨ x).2) (dv := (dΨ x).1) h21 h22 h11 h12
      exact ⟨_, (hre (h1.add h2)).const_mul (m + 3 * r)⟩
    choose d hd using hx
    unfold localMassEnergy
    exact ⟨_, HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hd x⟩
  obtain ⟨dLoc, hdLoc⟩ := hLocDeriv
  have hCoeffDeriv (a : Fin 3) (x : Sites n) :
      ∃ dC : ℂ, HasDerivAt (fun s => linkCoeff r (Ψ s) a x) dC t := by
    obtain ⟨h11, h12, h21, h22⟩ := hΨ x
    obtain ⟨g11, g12, g21, g22⟩ := hΨ (after a x)
    obtain ⟨pL1, pL2⟩ := hPauli a (u := fun s => (Ψ s (after a x)).1) (du := (dΨ (after a x)).1) g11 g12
    obtain ⟨pR1, pR2⟩ := hPauli a (u := fun s => (Ψ s (after a x)).2) (du := (dΨ (after a x)).2) g21 g22
    have hL := (hPair (u := fun s => (Ψ s x).1) (v := fun s => pauli a (Ψ s (after a x)).1)
      (du := (dΨ x).1) (dv := pauli a (dΨ (after a x)).1) h11 h12 pL1 pL2).const_mul (-Complex.I)
    have hR := (hPair (u := fun s => (Ψ s x).2) (v := fun s => pauli a (Ψ s (after a x)).2)
      (du := (dΨ x).2) (dv := pauli a (dΨ (after a x)).2) h21 h22 pR1 pR2).const_mul Complex.I
    have hW1 := hPair (u := fun s => (Ψ s x).1) (v := fun s => (Ψ s (after a x)).2)
      (du := (dΨ x).1) (dv := (dΨ (after a x)).2) h11 h12 g21 g22
    have hW2 := hPair (u := fun s => (Ψ s x).2) (v := fun s => (Ψ s (after a x)).1)
      (du := (dΨ x).2) (dv := (dΨ (after a x)).1) h21 h22 g11 g12
    exact ⟨_, (hL.add hR).sub ((hW1.add hW2).const_mul (r : ℂ))⟩
  choose dC hdC using hCoeffDeriv
  have hFixed :
      HasDerivAt (fun s => matterEnergy m r q (A t) (Ψ s))
        (dLoc + ∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q (A t) a x) * dC a x).re) t := by
    have hfun : (fun s => matterEnergy m r q (A t) (Ψ s)) =
        fun s => localMassEnergy m r (Ψ s) +
          ∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q (A t) a x) * linkCoeff r (Ψ s) a x).re := by
      funext s; exact matterEnergy_eq_linkDecomp m r q (A t) (Ψ s)
    rw [hfun]
    exact hdLoc.add (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hre ((hdC a x).const_mul _))
  have hPsiZero :
      dLoc + ∑ a : Fin 3, ∑ x : Sites n, (star (gridLink q (A t) a x) * dC a x).re = 0 :=
    hFixed.unique (matterEnergy_psi_stationary m r q (A t) hΨ)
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
    exact hdLoc.add (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
        hre ((hasDerivAt_star_gridLink q a x (hA a x)).mul (hdC a x)))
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
      push_cast; ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, linkCoeff_current_identity]
    ring
  linarith [hSplit, hWork, hPsiZero]

/-- **Ścisłe zachowanie całkowitej energii w układzie dwugatunkowym (`+q, -q`, `bg ≡ 0`).** -/
theorem twoSpecies_totalEnergy_conserved (m r q : ℝ)
    (Ψp Ψm : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellTwoSpecies m r q Ψp Ψm A E) (u v : ℝ) :
    twoSpeciesTotalEnergy m r q (Ψp u) (Ψm u) (A u) (E u) =
      twoSpeciesTotalEnergy m r q (Ψp v) (Ψm v) (A v) (E v) := by
  have hrate (t : ℝ) :
      HasDerivAt (fun s => twoSpeciesTotalEnergy m r q (Ψp s) (Ψm s) (A s) (E s)) 0 t := by
    have hEM : HasDerivAt (fun s => emEnergy (A s) (E s))
        (-(q * ∑ a : Fin 3, ∑ x : Sites n, E t a x *
          twoSpeciesCurrent r q (A t) (Ψp t) (Ψm t) a x)) t := by
      have hE : HasDerivAt (fun s => (∑ a : Fin 3, ∑ x : Sites n, (E s a x) ^ 2) / 2)
          (∑ a : Fin 3, ∑ x : Sites n,
            E t a x * (magnetic (A t) a x - q * twoSpeciesCurrent r q (A t) (Ψp t) (Ψm t) a x)) t := by
        have hsq (a : Fin 3) (x : Sites n) :
            HasDerivAt (fun s => (E s a x) ^ 2)
              (2 * (E t a x * (magnetic (A t) a x - q * twoSpeciesCurrent r q (A t) (Ψp t) (Ψm t) a x))) t := by
          refine ((hDyn.2.2.2 t a x).fun_pow 2).congr_deriv ?_
          norm_num; ring
        have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hsq a x).div_const 2
        refine h1.congr_deriv ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hFluxDeriv (a b : Fin 3) (x : Sites n) :
          HasDerivAt (fun s => flux (A s) a b x) (flux (-E t) a b x) t := by
        unfold flux
        exact (((hDyn.2.2.1 t a x).add (hDyn.2.2.1 t b (after a x))).sub
          (hDyn.2.2.1 t a (after b x))).sub (hDyn.2.2.1 t b x)
      have hB : HasDerivAt (fun s => (∑ x : Sites n,
            (flux (A s) 0 1 x ^ 2 + flux (A s) 0 2 x ^ 2 + flux (A s) 1 2 x ^ 2)) / 2)
          (∑ x : Sites n,
            (flux (-E t) 0 1 x * flux (A t) 0 1 x +
             flux (-E t) 0 2 x * flux (A t) 0 2 x +
             flux (-E t) 1 2 x * flux (A t) 1 2 x)) t := by
        have hsqF (a b : Fin 3) (x : Sites n) :
            HasDerivAt (fun s => flux (A s) a b x ^ 2) (2 * (flux (-E t) a b x * flux (A t) a b x)) t := by
          refine ((hFluxDeriv a b x).fun_pow 2).congr_deriv ?_
          norm_num; ring
        have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
          ((hsqF 0 1 x).add (hsqF 0 2 x)).add (hsqF 1 2 x)).div_const 2
        refine h1.congr_deriv ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
      refine (hE.add hB).congr_deriv ?_
      rw [← magnetic_variation_identity (-E t) (A t)]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.neg_apply]; ring
    have hP := matterEnergy_work_of_dirac_faraday m r q (hDyn.1 t) (hDyn.2.2.1 t)
    have hM := matterEnergy_work_of_dirac_faraday m r (-q) (hDyn.2.1 t) (hDyn.2.2.1 t)
    unfold twoSpeciesTotalEnergy
    refine ((hEM.add hP).add hM).congr_deriv ?_
    have hcur :
        (∑ a : Fin 3, ∑ x : Sites n, E t a x * twoSpeciesCurrent r q (A t) (Ψp t) (Ψm t) a x) =
        (∑ a : Fin 3, ∑ x : Sites n, E t a x * diracWilsonCurrent r q (A t) (Ψp t) a x) -
        (∑ a : Fin 3, ∑ x : Sites n, E t a x * diracWilsonCurrent r (-q) (A t) (Ψm t) a x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by unfold twoSpeciesCurrent; ring
    rw [hcur]
    ring
  exact is_const_of_deriv_eq_zero
    (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) u v

theorem twoSpecies_emEnergy_uniform_bound (m r q : ℝ)
    (Ψp Ψm : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellTwoSpecies m r q Ψp Ψm A E) (t : ℝ) :
    emEnergy (A t) (E t) ≤
      twoSpeciesTotalEnergy m r q (Ψp 0) (Ψm 0) (A 0) (E 0) +
      (|m| + 3 + 6 * |r|) *
        ((∑ x : Sites n, diracDensity (Ψp 0 x)) + ∑ x : Sites n, diracDensity (Ψm 0 x)) := by
  have hTot := twoSpecies_totalEnergy_conserved m r q Ψp Ψm A E hDyn t 0
  obtain ⟨hNP, hNM⟩ := twoSpecies_norms_conserved m r q Ψp Ψm A E hDyn t 0
  have hMP := (abs_le.mp (matterEnergy_abs_le m r q (A t) (Ψp t))).1
  have hMM := (abs_le.mp (matterEnergy_abs_le m r (-q) (A t) (Ψm t))).1
  rw [hNP] at hMP
  rw [hNM] at hMM
  unfold twoSpeciesTotalEnergy at hTot ⊢
  linarith

/-! ### 3. Symetrie pełnego układu dwugatunkowego: cechowanie `U(1)` i zamiana ładunków -/

theorem twoSpecies_gauge_covariant (m r q : ℝ) (h : Sites n → ℝ)
    (Ψp Ψm : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellTwoSpecies m r q Ψp Ψm A E) :
    DiracMaxwellTwoSpecies m r q
      (fun t => gaugeSpinor q h (Ψp t)) (fun t => gaugeSpinor (-q) h (Ψm t))
      (fun t => gaugeLinks h (A t)) E ∧
    (∀ t, twoSpeciesGauss q (gaugeSpinor q h (Ψp t)) (gaugeSpinor (-q) h (Ψm t)) (E t) =
          twoSpeciesGauss q (Ψp t) (Ψm t) (E t)) ∧
    (∀ t, twoSpeciesTotalEnergy m r q (gaugeSpinor q h (Ψp t)) (gaugeSpinor (-q) h (Ψm t))
            (gaugeLinks h (A t)) (E t) =
          twoSpeciesTotalEnergy m r q (Ψp t) (Ψm t) (A t) (E t)) := by
  have hDensG (q' : ℝ) (Ψ : DiracField n) (x : Sites n) :
      diracDensity (gaugeSpinor q' h Ψ x) = diracDensity (Ψ x) := by
    unfold diracDensity gaugeSpinor
    have hc : normSq (fourierPhase (q' * h x) • (Ψ x).1) = normSq (Ψ x).1 := by
      rw [fourierPhase_eq]; exact normSq_rot_smul _ _
    have hc2 : normSq (fourierPhase (q' * h x) • (Ψ x).2) = normSq (Ψ x).2 := by
      rw [fourierPhase_eq]; exact normSq_rot_smul _ _
    rw [hc, hc2]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t x
    obtain ⟨h11, h12, h21, h22⟩ := hDyn.1 t x
    rw [diracWilsonH_gauge_covariant]
    exact ⟨(h11.const_mul _).congr_deriv (by simp [gaugeSpinor]; ring),
           (h12.const_mul _).congr_deriv (by simp [gaugeSpinor]; ring),
           (h21.const_mul _).congr_deriv (by simp [gaugeSpinor]; ring),
           (h22.const_mul _).congr_deriv (by simp [gaugeSpinor]; ring)⟩
  · intro t x
    obtain ⟨h11, h12, h21, h22⟩ := hDyn.2.1 t x
    rw [diracWilsonH_gauge_covariant]
    exact ⟨(h11.const_mul _).congr_deriv (by simp [gaugeSpinor]; ring),
           (h12.const_mul _).congr_deriv (by simp [gaugeSpinor]; ring),
           (h21.const_mul _).congr_deriv (by simp [gaugeSpinor]; ring),
           (h22.const_mul _).congr_deriv (by simp [gaugeSpinor]; ring)⟩
  · intro t a x
    unfold gaugeLinks
    exact (hDyn.2.2.1 t a x).add_const (h (after a x) - h x)
  · intro t a x
    rw [magnetic_gauge_invariant]
    have hcur : twoSpeciesCurrent r q (gaugeLinks h (A t))
        (gaugeSpinor q h (Ψp t)) (gaugeSpinor (-q) h (Ψm t)) a x =
        twoSpeciesCurrent r q (A t) (Ψp t) (Ψm t) a x := by
      unfold twoSpeciesCurrent
      rw [diracWilsonCurrent_gauge_invariant, diracWilsonCurrent_gauge_invariant]
    rw [hcur]
    exact hDyn.2.2.2 t a x
  · intro t; funext x
    unfold twoSpeciesGauss
    rw [hDensG, hDensG]
  · intro t
    unfold twoSpeciesTotalEnergy
    rw [emEnergy_gauge_invariant, matterEnergy_gauge_invariant, matterEnergy_gauge_invariant]

omit [∀ a, NeZero (n a)] in
private theorem gridLink_neg_eq (q : ℝ) (A : LinkArray n) :
    gridLink q (-A) = gridLink (-q) A := by
  funext a x
  unfold gridLink
  simp only [Pi.neg_apply, mul_neg, neg_mul]

private theorem diracWilsonH_negA (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    diracWilsonH m r q (-A) Ψ = diracWilsonH m r (-q) A Ψ := by
  funext x
  simp only [diracWilsonH, massWilsonOp, weylKin, covDiff, wilsonLap, gridLink_neg_eq]

private theorem diracWilsonCurrent_negA (r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    diracWilsonCurrent r q (-A) Ψ = diracWilsonCurrent r (-q) A Ψ := by
  funext a x
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent, gridLink_neg_eq]

private theorem magnetic_neg (A : LinkArray n) : magnetic (-A) = -magnetic A := by
  funext a x
  show coDiv (flux (-A)) a x = -(coDiv (flux A) a x)
  unfold coDiv diff flux
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => by simp only [Pi.neg_apply]; ring

/-- **Dokładna symetria zamiany ładunków pełnej sprzężonej dynamiki dwugatunkowej:**
`(Ψ₊, Ψ₋, A, E) ↦ (Ψ₋, Ψ₊, -A, -E)` zachowuje `DiracMaxwellTwoSpecies`, odwraca znak
`twoSpeciesGauss` (więc zachowuje `twoSpeciesGauss = 0`) i zachowuje `twoSpeciesTotalEnergy`. -/
theorem twoSpecies_chargeSwap_symmetry (m r q : ℝ)
    (Ψp Ψm : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellTwoSpecies m r q Ψp Ψm A E) :
    DiracMaxwellTwoSpecies m r q Ψm Ψp (fun t => -A t) (fun t => -E t) ∧
    (∀ t, twoSpeciesGauss q (Ψm t) (Ψp t) (-E t) = -twoSpeciesGauss q (Ψp t) (Ψm t) (E t)) ∧
    (∀ t, twoSpeciesTotalEnergy m r q (Ψm t) (Ψp t) (-A t) (-E t) =
          twoSpeciesTotalEnergy m r q (Ψp t) (Ψm t) (A t) (E t)) := by
  have hEMneg (A₀ E₀ : LinkArray n) : emEnergy (-A₀) (-E₀) = emEnergy A₀ E₀ := by
    unfold emEnergy flux
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by
        simp only [Pi.neg_apply]; ring
    · congr 1; refine Finset.sum_congr rfl fun x _ => by simp only [Pi.neg_apply]; ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t x
    rw [diracWilsonH_negA]
    exact hDyn.2.1 t x
  · intro t x
    rw [diracWilsonH_negA, neg_neg]
    exact hDyn.1 t x
  · intro t a x
    simp only [Pi.neg_apply, neg_neg]
    exact (hDyn.2.2.1 t a x).neg.congr_deriv (by ring)
  · intro t a x
    rw [magnetic_neg]
    have hcur : twoSpeciesCurrent r q (-A t) (Ψm t) (Ψp t) a x =
        -twoSpeciesCurrent r q (A t) (Ψp t) (Ψm t) a x := by
      unfold twoSpeciesCurrent
      rw [diracWilsonCurrent_negA, diracWilsonCurrent_negA, neg_neg]
      ring
    rw [hcur]
    simp only [Pi.neg_apply]
    exact (hDyn.2.2.2 t a x).neg.congr_deriv (by ring)
  · intro t; funext x
    unfold twoSpeciesGauss divergence diff
    simp only [Pi.neg_apply]
    have hsum : (∑ a : Fin 3, (-E t a x - -E t a (before a x))) =
        ∑ a : Fin 3, -(E t a x - E t a (before a x)) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [hsum, Finset.sum_neg_distrib]
    ring
  · intro t
    unfold twoSpeciesTotalEnergy
    rw [hEMneg]
    have hm1 : matterEnergy m r q (-A t) (Ψm t) = matterEnergy m r (-q) (A t) (Ψm t) := by
      unfold matterEnergy; simp only [diracWilsonH_negA]
    have hm2 : matterEnergy m r (-q) (-A t) (Ψp t) = matterEnergy m r q (A t) (Ψp t) := by
      unfold matterEnergy; simp only [diracWilsonH_negA, neg_neg]
    rw [hm1, hm2]
    ring

/-! ### 4. Zlokalizowany dipol neutralny w pustej próżni (`bg = 0`) i znak siły Coulomba -/

theorem twoSpecies_neutral_gauss_solvable (q : ℝ) (Ψp Ψm : DiracField n)
    (hNeut : (∑ x : Sites n, diracDensity (Ψp x)) = ∑ x : Sites n, diracDensity (Ψm x)) :
    ∃! E : LinkArray n,
      twoSpeciesGauss q Ψp Ψm E = 0 ∧
      ∀ E' : LinkArray n, twoSpeciesGauss q Ψp Ψm E' = 0 → linkEnergy E ≤ linkEnergy E' := by
  let f : ScalarField n := fun x => q * (diracDensity (Ψp x) - diracDensity (Ψm x))
  have hf : ∑ x : Sites n, f x = 0 := by
    unfold f
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hNeut, sub_self, mul_zero]
  have hiff (E : LinkArray n) : twoSpeciesGauss q Ψp Ψm E = 0 ↔ divergence E = f := by
    constructor
    · intro h; funext x
      have hx := congrFun h x
      change divergence E x - f x = 0 at hx
      linarith
    · intro h; funext x
      change divergence E x - f x = 0
      rw [h, sub_self]
  simpa only [hiff] using unique_minimum_energy_field f hf

/-- Zlokalizowany w jednym węźle `x₀` spinor jednostkowy (zero w pozostałych węzłach torusa). -/
def localizedSpinor (x₀ : Sites n) : DiracField n :=
  fun x => if x = x₀ then (((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (0 : ℂ))) else (0, 0)

omit [∀ a, NeZero (n a)] in
theorem diracDensity_localizedSpinor (x₀ x : Sites n) :
    diracDensity (localizedSpinor x₀ x) = if x = x₀ then 1 else 0 := by
  unfold localizedSpinor
  by_cases h : x = x₀ <;> simp [h, diracDensity, normSq]

omit [∀ a, NeZero (n a)] in
theorem sum_diracDensity_localizedSpinor (x₀ : Sites n) :
    (∑ x : Sites n, diracDensity (localizedSpinor x₀ x)) = 1 := by
  simp [diracDensity_localizedSpinor]

/-- **Znak oddziaływania Coulomba w pustej próżni (`bg = 0`):**
1. Rozdzielony dipol (`x₊ ≠ x₋`, próżnia poza 2 węzłami) przy `q ≠ 0` wymaga ściśle dodatniej
   energii elektrostatycznej `0 < linkEnergy E₀` dla każdego pola spełniającego `twoSpeciesGauss = 0`.
2. Przy pokryciu przeciwnych ładunków (`x₊ = x₋`) unikalne pole minimalnej energii to `E₀ = 0`
   o energii `0` (zatem zbliżenie przeciwnych ładunków obniża energię pola). -/
theorem coulomb_dipole_energy_sign (q : ℝ) (hq : q ≠ 0) (xp xm : Sites n) :
    (xp ≠ xm → ∃! E₀ : LinkArray n,
      twoSpeciesGauss q (localizedSpinor xp) (localizedSpinor xm) E₀ = 0 ∧
      (∀ E' : LinkArray n, twoSpeciesGauss q (localizedSpinor xp) (localizedSpinor xm) E' = 0 →
        linkEnergy E₀ ≤ linkEnergy E') ∧
      0 < linkEnergy E₀) ∧
    (twoSpeciesGauss q (localizedSpinor xp) (localizedSpinor xp) 0 = 0 ∧
      linkEnergy (0 : LinkArray n) = 0) := by
  constructor
  · intro hne
    have hNeut : (∑ x : Sites n, diracDensity (localizedSpinor xp x)) =
        ∑ x : Sites n, diracDensity (localizedSpinor xm x) := by
      rw [sum_diracDensity_localizedSpinor, sum_diracDensity_localizedSpinor]
    obtain ⟨E₀, ⟨hG0, hMin⟩, hUniq⟩ :=
      twoSpecies_neutral_gauss_solvable q (localizedSpinor xp) (localizedSpinor xm) hNeut
    have hEne : E₀ ≠ 0 := by
      intro h0
      have hx := congrFun hG0 xp
      rw [h0] at hx
      have hdiv0 : divergence (0 : LinkArray n) xp = 0 := by unfold divergence diff; simp
      unfold twoSpeciesGauss at hx
      rw [hdiv0, diracDensity_localizedSpinor, diracDensity_localizedSpinor] at hx
      simp only [↓reduceIte, hne, sub_zero, zero_sub, Pi.zero_apply, mul_one, neg_eq_zero] at hx
      exact hq hx
    have hpos : 0 < linkEnergy E₀ := by
      have hpow_ne : linkPower E₀ ≠ 0 := mt (linkPower_eq_zero_iff E₀).mp hEne
      have hpow_pos : 0 < linkPower E₀ := lt_of_le_of_ne (linkPower_nonneg E₀) hpow_ne.symm
      unfold linkEnergy; linarith
    refine ⟨E₀, ⟨hG0, hMin, hpos⟩, ?_⟩
    rintro E' ⟨hG', hMin', _⟩
    exact hUniq E' ⟨hG', hMin'⟩
  · refine ⟨?_, ?_⟩
    · funext x
      unfold twoSpeciesGauss divergence diff
      simp
    · unfold linkEnergy linkPower dotLinks
      simp

/-! ### 5. Globalne istnienie i jednoznaczność (`∃!`) układu dwugatunkowego na całym `ℝ` -/

abbrev State2 (n : Fin 3 → ℕ) : Type := (DiracField n × DiracField n) × (LinkArray n × LinkArray n)

def speed2 (m r q : ℝ) (s : State2 n) : State2 n :=
  ((fun x => ((-Complex.I) • (diracWilsonH m r q s.2.1 s.1.1 x).1,
              (-Complex.I) • (diracWilsonH m r q s.2.1 s.1.1 x).2),
    fun x => ((-Complex.I) • (diracWilsonH m r (-q) s.2.1 s.1.2 x).1,
              (-Complex.I) • (diracWilsonH m r (-q) s.2.1 s.1.2 x).2)),
   (-s.2.2,
    fun a x => magnetic s.2.1 a x - q * twoSpeciesCurrent r q s.2.1 s.1.1 s.1.2 a x))

omit [∀ a, NeZero (n a)] in
private theorem hasDerivAt_state2_iff (u : ℝ → State2 n) (w : State2 n) (t : ℝ) :
    HasDerivAt u w t ↔
      ((∀ x,
        HasDerivAt (fun s => ((u s).1.1 x).1.1) (w.1.1 x).1.1 t ∧
        HasDerivAt (fun s => ((u s).1.1 x).1.2) (w.1.1 x).1.2 t ∧
        HasDerivAt (fun s => ((u s).1.1 x).2.1) (w.1.1 x).2.1 t ∧
        HasDerivAt (fun s => ((u s).1.1 x).2.2) (w.1.1 x).2.2 t) ∧
       (∀ x,
        HasDerivAt (fun s => ((u s).1.2 x).1.1) (w.1.2 x).1.1 t ∧
        HasDerivAt (fun s => ((u s).1.2 x).1.2) (w.1.2 x).1.2 t ∧
        HasDerivAt (fun s => ((u s).1.2 x).2.1) (w.1.2 x).2.1 t ∧
        HasDerivAt (fun s => ((u s).1.2 x).2.2) (w.1.2 x).2.2 t) ∧
       (∀ a x, HasDerivAt (fun s => (u s).2.1 a x) (w.2.1 a x) t) ∧
       (∀ a x, HasDerivAt (fun s => (u s).2.2 a x) (w.2.2 a x) t)) := by
  constructor
  · intro h
    have h1 := (ContinuousLinearMap.fst ℝ (DiracField n × DiracField n)
      (LinkArray n × LinkArray n)).hasFDerivAt.comp_hasDerivAt t h
    have h2 := (ContinuousLinearMap.snd ℝ (DiracField n × DiracField n)
      (LinkArray n × LinkArray n)).hasFDerivAt.comp_hasDerivAt t h
    have hP := (ContinuousLinearMap.fst ℝ (DiracField n) (DiracField n)).hasFDerivAt.comp_hasDerivAt t h1
    have hM := (ContinuousLinearMap.snd ℝ (DiracField n) (DiracField n)).hasFDerivAt.comp_hasDerivAt t h1
    have hA := (ContinuousLinearMap.fst ℝ (LinkArray n) (LinkArray n)).hasFDerivAt.comp_hasDerivAt t h2
    have hE := (ContinuousLinearMap.snd ℝ (LinkArray n) (LinkArray n)).hasFDerivAt.comp_hasDerivAt t h2
    have hcomp (f : ℝ → DiracField n) (df : DiracField n) (hf : HasDerivAt f df t) (x : Sites n) :
        HasDerivAt (fun s => (f s x).1.1) (df x).1.1 t ∧
        HasDerivAt (fun s => (f s x).1.2) (df x).1.2 t ∧
        HasDerivAt (fun s => (f s x).2.1) (df x).2.1 t ∧
        HasDerivAt (fun s => (f s x).2.2) (df x).2.2 t := by
      have hx := hasDerivAt_pi.mp hf x
      have hxL := (ContinuousLinearMap.fst ℝ SeedPair SeedPair).hasFDerivAt.comp_hasDerivAt t hx
      have hxR := (ContinuousLinearMap.snd ℝ SeedPair SeedPair).hasFDerivAt.comp_hasDerivAt t hx
      exact ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hxL,
             (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hxL,
             (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hxR,
             (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hxR⟩
    exact ⟨hcomp _ _ hP, hcomp _ _ hM,
           fun a x => hasDerivAt_pi.mp (hasDerivAt_pi.mp hA a) x,
           fun a x => hasDerivAt_pi.mp (hasDerivAt_pi.mp hE a) x⟩
  · rintro ⟨hP, hM, hA, hE⟩
    have dP : HasDerivAt (fun s => (u s).1.1) w.1.1 t :=
      hasDerivAt_pi.mpr fun x =>
        ((hP x).1.prodMk (hP x).2.1).prodMk ((hP x).2.2.1.prodMk (hP x).2.2.2)
    have dM : HasDerivAt (fun s => (u s).1.2) w.1.2 t :=
      hasDerivAt_pi.mpr fun x =>
        ((hM x).1.prodMk (hM x).2.1).prodMk ((hM x).2.2.1.prodMk (hM x).2.2.2)
    have dA : HasDerivAt (fun s => (u s).2.1) w.2.1 t :=
      hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => hA a x
    have dE : HasDerivAt (fun s => (u s).2.2) w.2.2 t :=
      hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => hE a x
    exact (dP.prodMk dM).prodMk (dA.prodMk dE)

theorem hasDerivAt_speed2_iff_pointwise (m r q : ℝ) (u : ℝ → State2 n) (t : ℝ) :
    HasDerivAt u (speed2 m r q (u t)) t ↔
      ((∀ x,
        HasDerivAt (fun s => ((u s).1.1 x).1.1) (-Complex.I * (diracWilsonH m r q (u t).2.1 (u t).1.1 x).1.1) t ∧
        HasDerivAt (fun s => ((u s).1.1 x).1.2) (-Complex.I * (diracWilsonH m r q (u t).2.1 (u t).1.1 x).1.2) t ∧
        HasDerivAt (fun s => ((u s).1.1 x).2.1) (-Complex.I * (diracWilsonH m r q (u t).2.1 (u t).1.1 x).2.1) t ∧
        HasDerivAt (fun s => ((u s).1.1 x).2.2) (-Complex.I * (diracWilsonH m r q (u t).2.1 (u t).1.1 x).2.2) t) ∧
       (∀ x,
        HasDerivAt (fun s => ((u s).1.2 x).1.1) (-Complex.I * (diracWilsonH m r (-q) (u t).2.1 (u t).1.2 x).1.1) t ∧
        HasDerivAt (fun s => ((u s).1.2 x).1.2) (-Complex.I * (diracWilsonH m r (-q) (u t).2.1 (u t).1.2 x).1.2) t ∧
        HasDerivAt (fun s => ((u s).1.2 x).2.1) (-Complex.I * (diracWilsonH m r (-q) (u t).2.1 (u t).1.2 x).2.1) t ∧
        HasDerivAt (fun s => ((u s).1.2 x).2.2) (-Complex.I * (diracWilsonH m r (-q) (u t).2.1 (u t).1.2 x).2.2) t) ∧
       (∀ a x, HasDerivAt (fun s => (u s).2.1 a x) (-(u t).2.2 a x) t) ∧
       (∀ a x, HasDerivAt (fun s => (u s).2.2 a x)
         (magnetic (u t).2.1 a x - q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 a x) t)) := by
  rw [hasDerivAt_state2_iff]
  simp only [speed2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.neg_apply]

theorem speed2_contDiff (m r q : ℝ) : ContDiff ℝ 1 (speed2 (n := n) m r q) := by
  have hS1 := speed_contDiff (n := n) m r q
  have hS2 := speed_contDiff (n := n) m r (-q)
  have hMag : ContDiff ℝ 1 (magnetic (n := n)) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
    simp only [magnetic, coDiv, diff, flux, Fin.sum_univ_three]
    fun_prop
  have hEq : speed2 (n := n) m r q = fun s =>
      (((speed m r q (s.1.1, s.2.1, s.2.2)).1, (speed m r (-q) (s.1.2, s.2.1, s.2.2)).1),
       (-s.2.2, (speed m r q (s.1.1, s.2.1, s.2.2)).2.2 +
          (speed m r (-q) (s.1.2, s.2.1, s.2.2)).2.2 - magnetic s.2.1)) := by
    funext s
    refine Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ?_)
    funext a x
    simp only [speed2, speed, twoSpeciesCurrent, Pi.add_apply, Pi.sub_apply]
    ring
  have h11 : ContDiff ℝ 1 (fun s : State2 n => s.1.1) := contDiff_fst.fst
  have h12 : ContDiff ℝ 1 (fun s : State2 n => s.1.2) := contDiff_fst.snd
  have h21 : ContDiff ℝ 1 (fun s : State2 n => s.2.1) := contDiff_snd.fst
  have h22 : ContDiff ℝ 1 (fun s : State2 n => s.2.2) := contDiff_snd.snd
  have hc1 : ContDiff ℝ 1 (fun s : State2 n => speed m r q (s.1.1, s.2.1, s.2.2)) :=
    hS1.comp (h11.prodMk (h21.prodMk h22))
  have hc2 : ContDiff ℝ 1 (fun s : State2 n => speed m r (-q) (s.1.2, s.2.1, s.2.2)) :=
    hS2.comp (h12.prodMk (h21.prodMk h22))
  rw [hEq]
  exact (hc1.fst.prodMk hc2.fst).prodMk
    (h22.neg.prodMk ((hc1.snd.snd.add hc2.snd.snd).sub (hMag.comp h21)))

omit [∀ a, NeZero (n a)] in
private theorem state2_norm_le (s : State2 n) :
    ‖s‖ ≤ Real.sqrt (∑ x : Sites n, diracDensity (s.1.1 x)) +
          Real.sqrt (∑ x : Sites n, diracDensity (s.1.2 x)) +
          Real.sqrt (2 * emPotEnergy s.2.1 s.2.2) := by
  have h1 := state_norm_le_of_energy ((s.1.1, s.2.1, s.2.2) : State n)
  have h2 := state_norm_le_of_energy ((s.1.2, s.2.1, s.2.2) : State n)
  have hN1 : ‖s.1.1‖ ≤ Real.sqrt (∑ x : Sites n, diracDensity (s.1.1 x)) +
      Real.sqrt (2 * emPotEnergy s.2.1 s.2.2) :=
    (norm_fst_le ((s.1.1, s.2.1, s.2.2) : State n)).trans h1
  have hN2 : ‖s.1.2‖ ≤ Real.sqrt (∑ x : Sites n, diracDensity (s.1.2 x)) +
      Real.sqrt (2 * emPotEnergy s.2.1 s.2.2) :=
    (norm_fst_le ((s.1.2, s.2.1, s.2.2) : State n)).trans h2
  have hEM : ‖s.2‖ ≤ Real.sqrt (∑ x : Sites n, diracDensity (s.1.1 x)) +
      Real.sqrt (2 * emPotEnergy s.2.1 s.2.2) :=
    (norm_snd_le ((s.1.1, s.2.1, s.2.2) : State n)).trans h1
  have hr1 : 0 ≤ Real.sqrt (∑ x : Sites n, diracDensity (s.1.1 x)) := Real.sqrt_nonneg _
  have hr2 : 0 ≤ Real.sqrt (∑ x : Sites n, diracDensity (s.1.2 x)) := Real.sqrt_nonneg _
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (max_le (by linarith) (by linarith)) (by linarith)

/-- **Globalne istnienie i jednoznaczność (`∃!`) układu dwugatunkowego w pustej próżni (`bg ≡ 0`).** -/
theorem twoSpecies_global_well_posed (m r q : ℝ)
    (Ψp₀ Ψm₀ : DiracField n) (A₀ E₀ : LinkArray n) :
    ∃! sol : ℝ → State2 n,
      sol 0 = ((Ψp₀, Ψm₀), (A₀, E₀)) ∧
      DiracMaxwellTwoSpecies m r q
        (fun t => (sol t).1.1) (fun t => (sol t).1.2)
        (fun t => (sol t).2.1) (fun t => (sol t).2.2) := by
  let x₀ : State2 n := ((Ψp₀, Ψm₀), (A₀, E₀))
  let Np : ℝ := ∑ x : Sites n, diracDensity (Ψp₀ x)
  let Nm : ℝ := ∑ x : Sites n, diracDensity (Ψm₀ x)
  let C_J : ℝ := currentBoundConst n r q (Np + Nm)
  let Rbound : ℝ → ℝ := fun T =>
    Real.sqrt Np + Real.sqrt Nm +
    Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) + 1
  -- 1. Jednoznaczność na [-T, T]
  have hUniqueIcc (T : ℝ) (hT : 0 < T) (u v : ℝ → State2 n)
      (hu0 : u 0 = x₀) (hv0 : v 0 = x₀)
      (hu : ∀ t ∈ Icc (-T) T, HasDerivAt u (speed2 m r q (u t)) t)
      (hv : ∀ t ∈ Icc (-T) T, HasDerivAt v (speed2 m r q (v t)) t) :
      ∀ t ∈ Icc (-T) T, u t = v t := by
    have hcontU : ContinuousOn u (Icc (-T) T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
    have hcontV : ContinuousOn v (Icc (-T) T) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
    have hcomp : IsCompact (u '' Icc (-T) T ∪ v '' Icc (-T) T) :=
      (isCompact_Icc.image_of_continuousOn hcontU).union (isCompact_Icc.image_of_continuousOn hcontV)
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : State2 n)
    obtain ⟨K, hK⟩ := (speed2_contDiff (n := n) m r q).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_closedBall (0 : State2 n) R) (isCompact_closedBall (0 : State2 n) R)
    intro t ht
    exact ODE_solution_unique_of_mem_Icc (v := fun _ y => speed2 m r q y)
      (s := fun _ => Metric.closedBall (0 : State2 n) R) (t₀ := 0)
      (fun _ _ => hK) ⟨by linarith, hT⟩ hcontU
      (fun s hs => hu s (Ioo_subset_Icc_self hs))
      (fun s hs => hR (Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
      hcontV (fun s hs => hv s (Ioo_subset_Icc_self hs))
      (fun s hs => hR (Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
      (hu0.trans hv0.symm) ht
  -- 2a. Oszacowania a priori na przedziale [lo, hi] ∋ 0
  have hBoundOn (T : ℝ) (u : ℝ → State2 n) (hu0 : u 0 = x₀) (lo hi : ℝ)
      (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hloT : -T ≤ lo) (hhiT : hi ≤ T)
      (hDer : ∀ s ∈ Icc lo hi, HasDerivAt u (speed2 m r q (u s)) s) :
      ∀ s ∈ Icc lo hi, ‖u s‖ ≤ Rbound T - 1 := by
    have hNormOne (q' : ℝ) (Ψ : ℝ → DiracField n) (N₀ : ℝ)
        (hΨ0 : (∑ x : Sites n, diracDensity (Ψ 0 x)) = N₀)
        (hΨ : ∀ s ∈ Icc lo hi, ∀ x,
          HasDerivAt (fun τ => (Ψ τ x).1.1) (-Complex.I * (diracWilsonH m r q' (u s).2.1 (Ψ s) x).1.1) s ∧
          HasDerivAt (fun τ => (Ψ τ x).1.2) (-Complex.I * (diracWilsonH m r q' (u s).2.1 (Ψ s) x).1.2) s ∧
          HasDerivAt (fun τ => (Ψ τ x).2.1) (-Complex.I * (diracWilsonH m r q' (u s).2.1 (Ψ s) x).2.1) s ∧
          HasDerivAt (fun τ => (Ψ τ x).2.2) (-Complex.I * (diracWilsonH m r q' (u s).2.1 (Ψ s) x).2.2) s) :
        ∀ s ∈ Icc lo hi, (∑ x : Sites n, diracDensity (Ψ s x)) = N₀ := by
      have hrate (s : ℝ) (hs : s ∈ Icc lo hi) :
          HasDerivAt (fun τ => ∑ x : Sites n, diracDensity (Ψ τ x)) 0 s := by
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
          density_rate_of_dirac m r q' (A := fun τ => (u τ).2.1) (hΨ s hs) x).congr_deriv ?_
        have hneg :
            (∑ x : Sites n, 2 * (diracInner (Ψ s x) (diracWilsonH m r q' (u s).2.1 (Ψ s) x)).im) =
            -(∑ x : Sites n, divergence (diracWilsonCurrent r q' (u s).2.1 (Ψ s)) x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          linarith [diracWilson_local_continuity m r q' (u s).2.1 (Ψ s) x]
        rw [hneg, divergence_sum, neg_zero]
      have hconst := constant_of_has_deriv_right_zero
        (f := fun τ => ∑ x : Sites n, diracDensity (Ψ τ x))
        (fun s hs => (hrate s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hrate s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      intro s hs
      rw [hconst s hs, ← hconst 0 ⟨hlo, hhi⟩, hΨ0]
    have hNP : ∀ s ∈ Icc lo hi, (∑ x : Sites n, diracDensity ((u s).1.1 x)) = Np :=
      hNormOne q (fun s => (u s).1.1) Np (by simp [hu0, x₀, Np])
        (fun s hs x => ((hasDerivAt_speed2_iff_pointwise m r q u s).mp (hDer s hs)).1 x)
    have hNM : ∀ s ∈ Icc lo hi, (∑ x : Sites n, diracDensity ((u s).1.2 x)) = Nm :=
      hNormOne (-q) (fun s => (u s).1.2) Nm (by simp [hu0, x₀, Nm])
        (fun s hs x => ((hasDerivAt_speed2_iff_pointwise m r q u s).mp (hDer s hs)).2.1 x)
    have hWRate (t : ℝ) (ht : t ∈ Icc lo hi) :
        HasDerivAt (fun s => emPotEnergy (u s).2.1 (u s).2.2)
          ((∑ ax : Fin 3, ∑ x : Sites n, (u t).2.1 ax x * (-(u t).2.2 ax x)) +
           (∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x *
             (magnetic (u t).2.1 ax x - q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x))) t := by
      have hA : HasDerivAt (fun s => ∑ ax : Fin 3, ∑ x : Sites n, ((u s).2.1 ax x) ^ 2)
          (∑ ax : Fin 3, ∑ x : Sites n, 2 * (u t).2.1 ax x * (-(u t).2.2 ax x)) t := by
        refine HasDerivAt.fun_sum (u := Finset.univ) fun ax _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_
        refine ((((hasDerivAt_speed2_iff_pointwise m r q u t).mp (hDer t ht)).2.2.1 ax x).fun_pow 2).congr_deriv ?_
        norm_num
      have hE : HasDerivAt (fun s => ∑ ax : Fin 3, ∑ x : Sites n, ((u s).2.2 ax x) ^ 2)
          (∑ ax : Fin 3, ∑ x : Sites n, 2 * (u t).2.2 ax x *
            (magnetic (u t).2.1 ax x - q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x)) t := by
        refine HasDerivAt.fun_sum (u := Finset.univ) fun ax _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_
        refine ((((hasDerivAt_speed2_iff_pointwise m r q u t).mp (hDer t ht)).2.2.2 ax x).fun_pow 2).congr_deriv ?_
        norm_num
      unfold emPotEnergy
      refine ((hA.add hE).div_const 2).congr_deriv ?_
      rw [add_div, Finset.sum_div, Finset.sum_div]
      congr 1 <;>
      · refine Finset.sum_congr rfl fun ax _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
    have hAbsRate (t : ℝ) (ht : t ∈ Icc lo hi) :
        |(∑ ax : Fin 3, ∑ x : Sites n, (u t).2.1 ax x * (-(u t).2.2 ax x)) +
         (∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x *
           (magnetic (u t).2.1 ax x - q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x))| ≤
        18 * emPotEnergy (u t).2.1 (u t).2.2 + C_J := by
      have hAE : |∑ ax : Fin 3, ∑ x : Sites n, (u t).2.1 ax x * (-(u t).2.2 ax x)| ≤
          emPotEnergy (u t).2.1 (u t).2.2 := by
        calc _ ≤ ∑ ax : Fin 3, ∑ x : Sites n, |(u t).2.1 ax x * (-(u t).2.2 ax x)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun ax _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ ax : Fin 3, ∑ x : Sites n, (((u t).2.1 ax x) ^ 2 + ((u t).2.2 ax x) ^ 2) / 2 :=
              Finset.sum_le_sum fun ax _ => Finset.sum_le_sum fun x _ => by
                rw [abs_mul, abs_neg]
                nlinarith [sq_nonneg (|(u t).2.1 ax x| - |(u t).2.2 ax x|),
                  sq_abs ((u t).2.1 ax x), sq_abs ((u t).2.2 ax x)]
          _ = emPotEnergy (u t).2.1 (u t).2.2 := by
              unfold emPotEnergy; simp only [← Finset.sum_div, Finset.sum_add_distrib]
      have hMag : |∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x * magnetic (u t).2.1 ax x| ≤
          16 * emPotEnergy (u t).2.1 (u t).2.2 := by
        rw [magnetic_variation_identity (u t).2.2 (u t).2.1]
        have h1 : |∑ x : Sites n,
              (flux (u t).2.2 0 1 x * flux (u t).2.1 0 1 x +
               flux (u t).2.2 0 2 x * flux (u t).2.1 0 2 x +
               flux (u t).2.2 1 2 x * flux (u t).2.1 1 2 x)| ≤
            (∑ x : Sites n, (flux (u t).2.2 0 1 x ^ 2 + flux (u t).2.2 0 2 x ^ 2 + flux (u t).2.2 1 2 x ^ 2)) / 2 +
            (∑ x : Sites n, (flux (u t).2.1 0 1 x ^ 2 + flux (u t).2.1 0 2 x ^ 2 + flux (u t).2.1 1 2 x ^ 2)) / 2 := by
          calc _ ≤ ∑ x : Sites n, |flux (u t).2.2 0 1 x * flux (u t).2.1 0 1 x +
                flux (u t).2.2 0 2 x * flux (u t).2.1 0 2 x +
                flux (u t).2.2 1 2 x * flux (u t).2.1 1 2 x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ x : Sites n,
                ((flux (u t).2.2 0 1 x ^ 2 + flux (u t).2.2 0 2 x ^ 2 + flux (u t).2.2 1 2 x ^ 2) / 2 +
                 (flux (u t).2.1 0 1 x ^ 2 + flux (u t).2.1 0 2 x ^ 2 + flux (u t).2.1 1 2 x ^ 2) / 2) :=
                Finset.sum_le_sum fun x _ => by
                  have p1 : |flux (u t).2.2 0 1 x * flux (u t).2.1 0 1 x| ≤
                      (flux (u t).2.2 0 1 x ^ 2 + flux (u t).2.1 0 1 x ^ 2) / 2 := by
                    rw [abs_mul]; nlinarith [sq_nonneg (|flux (u t).2.2 0 1 x| - |flux (u t).2.1 0 1 x|),
                      sq_abs (flux (u t).2.2 0 1 x), sq_abs (flux (u t).2.1 0 1 x)]
                  have p2 : |flux (u t).2.2 0 2 x * flux (u t).2.1 0 2 x| ≤
                      (flux (u t).2.2 0 2 x ^ 2 + flux (u t).2.1 0 2 x ^ 2) / 2 := by
                    rw [abs_mul]; nlinarith [sq_nonneg (|flux (u t).2.2 0 2 x| - |flux (u t).2.1 0 2 x|),
                      sq_abs (flux (u t).2.2 0 2 x), sq_abs (flux (u t).2.1 0 2 x)]
                  have p3 : |flux (u t).2.2 1 2 x * flux (u t).2.1 1 2 x| ≤
                      (flux (u t).2.2 1 2 x ^ 2 + flux (u t).2.1 1 2 x ^ 2) / 2 := by
                    rw [abs_mul]; nlinarith [sq_nonneg (|flux (u t).2.2 1 2 x| - |flux (u t).2.1 1 2 x|),
                      sq_abs (flux (u t).2.2 1 2 x), sq_abs (flux (u t).2.1 1 2 x)]
                  have ha1 := abs_add_le (flux (u t).2.2 0 1 x * flux (u t).2.1 0 1 x +
                    flux (u t).2.2 0 2 x * flux (u t).2.1 0 2 x) (flux (u t).2.2 1 2 x * flux (u t).2.1 1 2 x)
                  have ha2 := abs_add_le (flux (u t).2.2 0 1 x * flux (u t).2.1 0 1 x)
                    (flux (u t).2.2 0 2 x * flux (u t).2.1 0 2 x)
                  linarith
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
        have hB1 := flux_sq_sum_le (u t).2.2
        have hB2 := flux_sq_sum_le (u t).2.1
        unfold emPotEnergy
        linarith
      have hCur : |∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x *
            (q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x)| ≤
          emPotEnergy (u t).2.1 (u t).2.2 + C_J := by
        have hJpt (ax : Fin 3) (x : Sites n) :
            |twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x| ≤ (1 + |r|) * (Np + Nm) := by
          have h1 := diracWilsonCurrent_pointwise_bound r q (u t).2.1 (u t).1.1 ax x
          have h2 := diracWilsonCurrent_pointwise_bound r (-q) (u t).2.1 (u t).1.2 ax x
          have hnn (Ψ : DiracField n) (y : Sites n) : 0 ≤ diracDensity (Ψ y) := by
            unfold diracDensity normSq; positivity
          have hP1 : diracDensity ((u t).1.1 x) ≤ Np := by
            rw [← hNP t ht]; exact Finset.single_le_sum (fun y _ => hnn _ y) (Finset.mem_univ x)
          have hP2 : diracDensity ((u t).1.1 (after ax x)) ≤ Np := by
            rw [← hNP t ht]; exact Finset.single_le_sum (fun y _ => hnn _ y) (Finset.mem_univ _)
          have hM1 : diracDensity ((u t).1.2 x) ≤ Nm := by
            rw [← hNM t ht]; exact Finset.single_le_sum (fun y _ => hnn _ y) (Finset.mem_univ x)
          have hM2 : diracDensity ((u t).1.2 (after ax x)) ≤ Nm := by
            rw [← hNM t ht]; exact Finset.single_le_sum (fun y _ => hnn _ y) (Finset.mem_univ _)
          have hr : 0 ≤ 1 + |r| := by positivity
          have hsub := abs_sub (diracWilsonCurrent r q (u t).2.1 (u t).1.1 ax x)
            (diracWilsonCurrent r (-q) (u t).2.1 (u t).1.2 ax x)
          unfold twoSpeciesCurrent
          nlinarith
        have hsum : |∑ ax : Fin 3, ∑ x : Sites n,
              (u t).2.2 ax x * (q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x)| ≤
            (∑ ax : Fin 3, ∑ x : Sites n, ((u t).2.2 ax x) ^ 2) / 2 +
            (∑ ax : Fin 3, ∑ x : Sites n, (q * ((1 + |r|) * (Np + Nm))) ^ 2) / 2 := by
          calc _ ≤ ∑ ax : Fin 3, ∑ x : Sites n,
                |(u t).2.2 ax x * (q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun ax _ => Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ ax : Fin 3, ∑ x : Sites n,
                (((u t).2.2 ax x) ^ 2 / 2 + (q * ((1 + |r|) * (Np + Nm))) ^ 2 / 2) :=
                Finset.sum_le_sum fun ax _ => Finset.sum_le_sum fun x _ => by
                  rw [abs_mul, abs_mul]
                  have hqJ : |q| * |twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x| ≤
                      |q| * ((1 + |r|) * (Np + Nm)) :=
                    mul_le_mul_of_nonneg_left (hJpt ax x) (abs_nonneg q)
                  have hsq1 : (|q| * ((1 + |r|) * (Np + Nm))) ^ 2 = (q * ((1 + |r|) * (Np + Nm))) ^ 2 := by
                    rw [mul_pow, sq_abs]; ring
                  have hE := sq_nonneg (|(u t).2.2 ax x| - |q| * ((1 + |r|) * (Np + Nm)))
                  nlinarith [sq_abs ((u t).2.2 ax x), abs_nonneg ((u t).2.2 ax x), hqJ, hsq1, hE]
            _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_div]
        have hconst : (∑ ax : Fin 3, ∑ x : Sites n, (q * ((1 + |r|) * (Np + Nm))) ^ 2) / 2 = C_J := by
          unfold C_J currentBoundConst
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        have hAnn : 0 ≤ ∑ ax : Fin 3, ∑ x : Sites n, ((u t).2.1 ax x) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        unfold emPotEnergy
        linarith
      have hsplit :
          (∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x *
            (magnetic (u t).2.1 ax x - q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x)) =
          (∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x * magnetic (u t).2.1 ax x) -
          (∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x *
            (q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ax _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsplit]
      have h1 := abs_add_le (∑ ax : Fin 3, ∑ x : Sites n, (u t).2.1 ax x * (-(u t).2.2 ax x))
        ((∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x * magnetic (u t).2.1 ax x) -
         (∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x *
           (q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x)))
      have h2 := abs_sub (∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x * magnetic (u t).2.1 ax x)
        (∑ ax : Fin 3, ∑ x : Sites n, (u t).2.2 ax x *
          (q * twoSpeciesCurrent r q (u t).2.1 (u t).1.1 (u t).1.2 ax x))
      linarith
    have hEMbound : ∀ s ∈ Icc lo hi,
        emPotEnergy (u s).2.1 (u s).2.2 ≤ (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * |s|) := by
      intro s hs
      have h0EM : emPotEnergy (u 0).2.1 (u 0).2.2 = emPotEnergy A₀ E₀ := by simp [hu0, x₀]
      by_cases h0 : 0 ≤ s
      · rw [abs_of_nonneg h0]
        let g : ℝ → ℝ := fun τ => Real.exp (-18 * τ) * (emPotEnergy (u τ).2.1 (u τ).2.2 + C_J / 18)
        have hanti : AntitoneOn g (Icc 0 hi) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 hi) ?_ ?_ ?_
          · intro τ hτ
            have hh : τ ∈ Icc lo hi := ⟨hlo.trans hτ.1, hτ.2⟩
            exact (((Real.hasDerivAt_exp _).comp τ ((hasDerivAt_id τ).const_mul (-18))).mul
              ((hWRate τ hh).add (hasDerivAt_const τ (C_J / 18)))).continuousAt.continuousWithinAt
          · intro τ hτ
            rw [interior_Icc] at hτ
            have hh : τ ∈ Icc lo hi := ⟨hlo.trans hτ.1.le, hτ.2.le⟩
            exact (((Real.hasDerivAt_exp _).comp τ ((hasDerivAt_id τ).const_mul (-18))).mul
              ((hWRate τ hh).add (hasDerivAt_const τ (C_J / 18)))).differentiableAt.differentiableWithinAt
          · intro τ hτ
            rw [interior_Icc] at hτ
            have hh : τ ∈ Icc lo hi := ⟨hlo.trans hτ.1.le, hτ.2.le⟩
            have hd := (((Real.hasDerivAt_exp _).comp τ ((hasDerivAt_id τ).const_mul (-18))).mul
              ((hWRate τ hh).add (hasDerivAt_const τ (C_J / 18))))
            rw [show deriv g τ = _ from hd.deriv]
            simp only [Function.comp_apply, id_eq, Pi.add_apply, mul_one, add_zero]
            have habs := (abs_le.mp (hAbsRate τ hh)).2
            have hexp : 0 < Real.exp (-18 * τ) := Real.exp_pos _
            nlinarith [mul_le_mul_of_nonneg_left habs hexp.le]
        have hle := hanti ⟨le_rfl, hhi⟩ ⟨h0, hs.2⟩ h0
        dsimp only [g] at hle
        simp only [mul_zero, Real.exp_zero, one_mul, h0EM] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (18 * s)).le
        have hcancel : Real.exp (-18 * s) * (emPotEnergy (u s).2.1 (u s).2.2 + C_J / 18) * Real.exp (18 * s) =
            emPotEnergy (u s).2.1 (u s).2.2 + C_J / 18 := by
          rw [mul_right_comm, ← Real.exp_add]; simp
        have hCnn : 0 ≤ C_J / 18 := by unfold C_J currentBoundConst; positivity
        linarith
      · push Not at h0
        rw [abs_of_neg h0]
        let g : ℝ → ℝ := fun τ => Real.exp (18 * τ) * (emPotEnergy (u τ).2.1 (u τ).2.2 + C_J / 18)
        have hmono : MonotoneOn g (Icc lo 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc lo 0) ?_ ?_ ?_
          · intro τ hτ
            have hh : τ ∈ Icc lo hi := ⟨hτ.1, hτ.2.trans hhi⟩
            exact (((Real.hasDerivAt_exp _).comp τ ((hasDerivAt_id τ).const_mul 18)).mul
              ((hWRate τ hh).add (hasDerivAt_const τ (C_J / 18)))).continuousAt.continuousWithinAt
          · intro τ hτ
            rw [interior_Icc] at hτ
            have hh : τ ∈ Icc lo hi := ⟨hτ.1.le, hτ.2.le.trans hhi⟩
            exact (((Real.hasDerivAt_exp _).comp τ ((hasDerivAt_id τ).const_mul 18)).mul
              ((hWRate τ hh).add (hasDerivAt_const τ (C_J / 18)))).differentiableAt.differentiableWithinAt
          · intro τ hτ
            rw [interior_Icc] at hτ
            have hh : τ ∈ Icc lo hi := ⟨hτ.1.le, hτ.2.le.trans hhi⟩
            have hd := (((Real.hasDerivAt_exp _).comp τ ((hasDerivAt_id τ).const_mul 18)).mul
              ((hWRate τ hh).add (hasDerivAt_const τ (C_J / 18))))
            rw [show deriv g τ = _ from hd.deriv]
            simp only [Function.comp_apply, id_eq, Pi.add_apply, mul_one, add_zero]
            have habs := (abs_le.mp (hAbsRate τ hh)).1
            have hexp : 0 < Real.exp (18 * τ) := Real.exp_pos _
            nlinarith [mul_le_mul_of_nonneg_left habs hexp.le]
        have hle := hmono ⟨hs.1, h0.le⟩ ⟨hlo, le_rfl⟩ h0.le
        dsimp only [g] at hle
        simp only [mul_zero, Real.exp_zero, one_mul, h0EM] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (18 * (-s))).le
        have hcancel : Real.exp (18 * s) * (emPotEnergy (u s).2.1 (u s).2.2 + C_J / 18) * Real.exp (18 * (-s)) =
            emPotEnergy (u s).2.1 (u s).2.2 + C_J / 18 := by
          rw [mul_right_comm, ← Real.exp_add]; simp
        have hCnn : 0 ≤ C_J / 18 := by unfold C_J currentBoundConst; positivity
        linarith
    intro s hs
    have hE := hEMbound s hs
    have hsT : |s| ≤ T := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hexp : Real.exp (18 * |s|) ≤ Real.exp (18 * T) := Real.exp_le_exp.mpr (by linarith)
    have hnn : 0 ≤ emPotEnergy A₀ E₀ + C_J / 18 := by
      have h1 : 0 ≤ emPotEnergy A₀ E₀ := by unfold emPotEnergy; positivity
      have h2 : 0 ≤ C_J / 18 := by unfold C_J currentBoundConst; positivity
      linarith
    have hst := state2_norm_le (u s)
    rw [hNP s hs, hNM s hs] at hst
    have hsq : Real.sqrt (2 * emPotEnergy (u s).2.1 (u s).2.2) ≤
        Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hexp hnn])
    show ‖u s‖ ≤ Real.sqrt Np + Real.sqrt Nm +
      Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) + 1 - 1
    linarith
  -- 2b. Istnienie na [-T, T] przez gładkie obcięcie + barierę a priori
  have hExistsIcc (T : ℝ) (hT : 0 < T) :
      ∃ u : ℝ → State2 n, u 0 = x₀ ∧ ∀ t ∈ Icc (-T) T, HasDerivAt u (speed2 m r q (u t)) t := by
    have hRpos : 0 < Rbound T := by
      show 0 < Real.sqrt Np + Real.sqrt Nm +
        Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) + 1
      positivity
    let χ : ContDiffBump (0 : State2 n) := ⟨Rbound T, Rbound T + 1, hRpos, by linarith⟩
    let vR : State2 n → State2 n := fun y => ContDiffBump.toFun χ y • speed2 m r q y
    have hχ : ContDiff ℝ 1 (ContDiffBump.toFun χ) := χ.contDiff
    have hvR_contDiff : ContDiff ℝ 1 vR := hχ.smul (speed2_contDiff m r q)
    have hvR_supp : HasCompactSupport vR := χ.hasCompactSupport.smul_right (f' := speed2 m r q)
    obtain ⟨C, hC⟩ := hvR_contDiff.continuous.bounded_above_of_compact_support hvR_supp
    let M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
    have hM : ∀ y, ‖vR y‖ ≤ (M : ℝ) := fun y => (hC y).trans (le_max_left _ _)
    let Tp : ℝ≥0 := ⟨T + 1, by linarith⟩
    let aR : ℝ≥0 := M * Tp
    obtain ⟨K, hK⟩ := hvR_contDiff.contDiffOn.exists_lipschitzOnWith
      (s := Metric.closedBall x₀ (aR : ℝ)) one_ne_zero (convex_closedBall _ _)
      (isCompact_closedBall _ _)
    have hPL : IsPicardLindelof (fun _ : ℝ => vR) (tmin := -(T + 1)) (tmax := T + 1)
        ⟨0, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩ x₀ aR 0 M K :=
      IsPicardLindelof.of_time_independent (fun y _ => hM y) hK (by
        have h1 : ((aR : ℝ≥0) : ℝ) = (M : ℝ) * (T + 1) := NNReal.coe_mul M Tp
        rw [h1]; simp)
    obtain ⟨u, hu0, huDeriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hu0' : u 0 = x₀ := hu0
    have huOpen (t : ℝ) (ht : t ∈ Icc (-T) T) : HasDerivAt u (vR (u t)) t := by
      have hmem : Icc (-(T + 1)) (T + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      exact (huDeriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt hmem
    have hTrue (t : ℝ) (ht : t ∈ Icc (-T) T) (hy : ‖u t‖ ≤ Rbound T) :
        HasDerivAt u (speed2 m r q (u t)) t := by
      have h := huOpen t ht
      have hχ1 : ContDiffBump.toFun χ (u t) = 1 :=
        χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hy)
      have h1 : vR (u t) = speed2 m r q (u t) := by
        show ContDiffBump.toFun χ (u t) • speed2 m r q (u t) = speed2 m r q (u t)
        rw [hχ1, one_smul]
      rwa [h1] at h
    have hcontN : ContinuousOn (fun t => ‖u t‖) (Icc (-T) T) :=
      fun t ht => (huOpen t ht).continuousAt.norm.continuousWithinAt
    have hR0 : ‖u 0‖ ≤ Rbound T - 1 := by
      rw [hu0']
      have hb := state2_norm_le x₀
      have hexp1 : 1 ≤ Real.exp (18 * T) := Real.one_le_exp (by linarith)
      have hCnn : 0 ≤ C_J / 18 := by unfold C_J currentBoundConst; positivity
      have hEmnn : 0 ≤ emPotEnergy A₀ E₀ := by unfold emPotEnergy; positivity
      have hsq : Real.sqrt (2 * emPotEnergy A₀ E₀) ≤
          Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hexp1 (add_nonneg hEmnn hCnn)])
      show ‖x₀‖ ≤ Real.sqrt Np + Real.sqrt Nm +
        Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) + 1 - 1
      linarith
    have hStayPos : ∀ t ∈ Icc 0 T, ‖u t‖ < Rbound T := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := Icc 0 T ∩ (fun t => ‖u t‖) ⁻¹' Ici (Rbound T)
      have hSne : S.Nonempty := by obtain ⟨t1, ht1, ht1R⟩ := hnot; exact ⟨t1, ht1, ht1R⟩
      have hSbd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
      have hSclosed : IsClosed S :=
        (hcontN.mono (Icc_subset_Icc (by linarith) le_rfl)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let τ := sInf S
      have hτS : τ ∈ S := hSclosed.csInf_mem hSne hSbd
      have hτ0 : 0 ≤ τ := hτS.1.1
      have hτT : τ ≤ T := hτS.1.2
      have hbelow : ∀ s ∈ Icc 0 τ, ‖u s‖ ≤ Rbound T := by
        have hlt : ∀ s ∈ Ico 0 τ, ‖u s‖ ≤ Rbound T := by
          intro s hs; by_contra hgt; push Not at hgt
          have : τ ≤ s := csInf_le hSbd ⟨⟨hs.1, hs.2.le.trans hτT⟩, hgt.le⟩
          linarith [hs.2]
        intro s hs
        rcases hs.2.lt_or_eq with hsτ | hsτ
        · exact hlt s ⟨hs.1, hsτ⟩
        · rw [hsτ]
          rcases eq_or_lt_of_le hτ0 with h0 | h0
          · rw [← h0]; linarith [hR0]
          · have hcl : τ ∈ closure (Ico 0 τ) := by rw [closure_Ico h0.ne]; exact ⟨hτ0, le_rfl⟩
            exact ContinuousWithinAt.closure_le hcl
              ((hcontN τ ⟨by linarith, hτT⟩).mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))
              continuousWithinAt_const hlt
      have hτb := hBoundOn T u hu0' 0 τ le_rfl hτ0 (by linarith) hτT
        (fun s hs => hTrue s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbelow s hs)) τ ⟨hτ0, le_rfl⟩
      have hτR : Rbound T ≤ ‖u τ‖ := hτS.2
      linarith
    have hStayNeg : ∀ t ∈ Icc (-T) 0, ‖u t‖ < Rbound T := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := Icc (-T) 0 ∩ (fun t => ‖u t‖) ⁻¹' Ici (Rbound T)
      have hSne : S.Nonempty := by obtain ⟨t1, ht1, ht1R⟩ := hnot; exact ⟨t1, ht1, ht1R⟩
      have hSbd : BddAbove S := ⟨0, fun _ ht => ht.1.2⟩
      have hSclosed : IsClosed S :=
        (hcontN.mono (Icc_subset_Icc le_rfl (by linarith))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let σ := sSup S
      have hσS : σ ∈ S := hSclosed.csSup_mem hSne hSbd
      have hσ0 : σ ≤ 0 := hσS.1.2
      have hσT : -T ≤ σ := hσS.1.1
      have hbelow : ∀ s ∈ Icc σ 0, ‖u s‖ ≤ Rbound T := by
        have hlt : ∀ s ∈ Ioc σ 0, ‖u s‖ ≤ Rbound T := by
          intro s hs; by_contra hgt; push Not at hgt
          have : s ≤ σ := le_csSup hSbd ⟨⟨hσT.trans hs.1.le, hs.2⟩, hgt.le⟩
          linarith [hs.1]
        intro s hs
        rcases hs.1.lt_or_eq with hsσ | hsσ
        · exact hlt s ⟨hsσ, hs.2⟩
        · rw [← hsσ]
          rcases eq_or_lt_of_le hσ0 with h0 | h0
          · rw [h0]; linarith [hR0]
          · have hcl : σ ∈ closure (Ioc σ 0) := by rw [closure_Ioc h0.ne]; exact ⟨le_rfl, hσ0⟩
            exact ContinuousWithinAt.closure_le hcl
              ((hcontN σ ⟨hσT, by linarith⟩).mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))
              continuousWithinAt_const hlt
      have hσb := hBoundOn T u hu0' σ 0 hσ0 le_rfl hσT hT.le
        (fun s hs => hTrue s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbelow s hs)) σ ⟨le_rfl, hσ0⟩
      have hσR : Rbound T ≤ ‖u σ‖ := hσS.2
      linarith
    refine ⟨u, hu0', fun t ht => hTrue t ht ?_⟩
    rcases le_total 0 t with h0 | h0
    · exact (hStayPos t ⟨h0, ht.2⟩).le
    · exact (hStayNeg t ⟨ht.1, h0⟩).le
  -- 3. Sklejenie na całym ℝ
  choose loc hloc0 hlocDeriv using fun (k : ℕ) => hExistsIcc ((k : ℝ) + 1) (by positivity)
  have hAgree (k l : ℕ) (t : ℝ) (htk : |t| ≤ (k : ℝ) + 1) (htl : |t| ≤ (l : ℝ) + 1) :
      loc k t = loc l t := by
    let T := min ((k : ℝ) + 1) ((l : ℝ) + 1)
    exact hUniqueIcc T (lt_min (by positivity) (by positivity)) (loc k) (loc l) (hloc0 k) (hloc0 l)
      (fun s hs => hlocDeriv k s ⟨(neg_le_neg (min_le_left _ _)).trans hs.1,
        hs.2.trans (min_le_left _ _)⟩)
      (fun s hs => hlocDeriv l s ⟨(neg_le_neg (min_le_right _ _)).trans hs.1,
        hs.2.trans (min_le_right _ _)⟩)
      t (abs_le.mp (le_min htk htl))
  let sol : ℝ → State2 n := fun t => loc (Nat.ceil |t|) t
  have hsolEq (k : ℕ) (t : ℝ) (ht : |t| ≤ (k : ℝ) + 1) : sol t = loc k t :=
    hAgree (Nat.ceil |t|) k t (by linarith [Nat.le_ceil |t|]) ht
  have hsol0 : sol 0 = x₀ := by
    rw [hsolEq 0 0 (by norm_num)]; exact hloc0 0
  have hsolDeriv (t : ℝ) : HasDerivAt sol (speed2 m r q (sol t)) t := by
    let k : ℕ := Nat.ceil |t| + 1
    have hlt : |t| < (k : ℝ) + 1 := by dsimp only [k]; push_cast; linarith [Nat.le_ceil |t|]
    have hmem : Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith [(abs_lt.mp hlt).1]) (by linarith [(abs_lt.mp hlt).2])
    have hev : sol =ᶠ[𝓝 t] loc k :=
      Filter.eventually_of_mem hmem fun s hs => hsolEq k s (abs_le.mpr hs)
    have hd := hlocDeriv k t (abs_le.mp hlt.le)
    rw [hsolEq k t hlt.le]
    exact hd.congr_of_eventuallyEq hev
  have hiff (u : ℝ → State2 n) :
      (∀ t, HasDerivAt u (speed2 m r q (u t)) t) ↔
      DiracMaxwellTwoSpecies m r q (fun t => (u t).1.1) (fun t => (u t).1.2)
        (fun t => (u t).2.1) (fun t => (u t).2.2) := by
    constructor
    · intro h
      exact ⟨fun t x => ((hasDerivAt_speed2_iff_pointwise m r q u t).mp (h t)).1 x,
             fun t x => ((hasDerivAt_speed2_iff_pointwise m r q u t).mp (h t)).2.1 x,
             fun t a x => ((hasDerivAt_speed2_iff_pointwise m r q u t).mp (h t)).2.2.1 a x,
             fun t a x => ((hasDerivAt_speed2_iff_pointwise m r q u t).mp (h t)).2.2.2 a x⟩
    · intro h t
      exact (hasDerivAt_speed2_iff_pointwise m r q u t).mpr ⟨h.1 t, h.2.1 t, h.2.2.1 t, h.2.2.2 t⟩
  refine ⟨sol, ⟨hsol0, (hiff sol).mp hsolDeriv⟩, ?_⟩
  rintro sol' ⟨h0', hdyn'⟩
  have hDeriv' := (hiff sol').mpr hdyn'
  funext t
  exact hUniqueIcc (|t| + 1) (by positivity) sol' sol h0' hsol0
    (fun s _ => hDeriv' s) (fun s _ => hsolDeriv s) t (abs_le.mp (by linarith))

/-- **Kompletny globalny świadek zlokalizowanego neutralnego dipola w pustej próżni (`bg ≡ 0`):**
dla rozdzielonych węzłów `x₊ ≠ x₋` i `q ≠ 0` istnieje jedyne początkowe pole Coulomba `E₀`
o ściśle dodatniej energii oraz jedyne globalne rozwiązanie na `ℝ` z `twoSpeciesGauss = 0` (`bg = 0`),
zachowanymi obiema normami, stałą energią całkowitą i jednostajnie ograniczoną `emEnergy`. -/
theorem twoSpecies_localized_dipole_cauchy (m r q : ℝ) (hq : q ≠ 0)
    (xp xm : Sites n) (hne : xp ≠ xm) (A₀ : LinkArray n) :
    ∃ E₀ : LinkArray n,
      0 < linkEnergy E₀ ∧
      twoSpeciesGauss q (localizedSpinor xp) (localizedSpinor xm) E₀ = 0 ∧
      ∃! sol : ℝ → State2 n,
        sol 0 = ((localizedSpinor xp, localizedSpinor xm), (A₀, E₀)) ∧
        DiracMaxwellTwoSpecies m r q
          (fun t => (sol t).1.1) (fun t => (sol t).1.2)
          (fun t => (sol t).2.1) (fun t => (sol t).2.2) ∧
        (∀ t : ℝ, twoSpeciesGauss q (sol t).1.1 (sol t).1.2 (sol t).2.2 = 0) ∧
        (∀ t : ℝ, twoSpeciesTotalEnergy m r q (sol t).1.1 (sol t).1.2 (sol t).2.1 (sol t).2.2 =
                  twoSpeciesTotalEnergy m r q (localizedSpinor xp) (localizedSpinor xm) A₀ E₀) ∧
        (∀ t : ℝ, emEnergy (sol t).2.1 (sol t).2.2 ≤
                  twoSpeciesTotalEnergy m r q (localizedSpinor xp) (localizedSpinor xm) A₀ E₀ +
                  2 * (|m| + 3 + 6 * |r|)) := by
  obtain ⟨E₀, ⟨hG0, _, hpos⟩, _⟩ := (coulomb_dipole_energy_sign q hq xp xm).1 hne
  obtain ⟨sol, ⟨h0, hdyn⟩, huniq⟩ :=
    twoSpecies_global_well_posed m r q (localizedSpinor xp) (localizedSpinor xm) A₀ E₀
  have h0P : (sol 0).1.1 = localizedSpinor xp := congrArg (fun p : State2 n => p.1.1) h0
  have h0M : (sol 0).1.2 = localizedSpinor xm := congrArg (fun p : State2 n => p.1.2) h0
  have h0A : (sol 0).2.1 = A₀ := congrArg (fun p : State2 n => p.2.1) h0
  have h0E : (sol 0).2.2 = E₀ := congrArg (fun p : State2 n => p.2.2) h0
  refine ⟨E₀, hpos, hG0, sol, ⟨h0, hdyn, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    have hg := twoSpecies_gauss_conserved m r q
      (fun s => (sol s).1.1) (fun s => (sol s).1.2) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hdyn t 0
    rw [h0P, h0M, h0E, hG0] at hg
    exact hg
  · intro t
    have he := twoSpecies_totalEnergy_conserved m r q
      (fun s => (sol s).1.1) (fun s => (sol s).1.2) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hdyn t 0
    rw [h0P, h0M, h0A, h0E] at he
    exact he
  · intro t
    have hb := twoSpecies_emEnergy_uniform_bound m r q
      (fun s => (sol s).1.1) (fun s => (sol s).1.2) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hdyn t
    rw [h0P, h0M, h0A, h0E, sum_diracDensity_localizedSpinor, sum_diracDensity_localizedSpinor] at hb
    linarith
  · rintro sol' ⟨h0', hdyn', _⟩
    exact huniq sol' ⟨h0', hdyn'⟩

end Lattice

#print axioms twoSpecies_norms_conserved
#print axioms twoSpecies_gauss_conserved
#print axioms twoSpecies_totalEnergy_conserved
#print axioms twoSpecies_emEnergy_uniform_bound
#print axioms twoSpecies_gauge_covariant
#print axioms twoSpecies_chargeSwap_symmetry
#print axioms twoSpecies_neutral_gauss_solvable
#print axioms coulomb_dipole_energy_sign
#print axioms twoSpecies_global_well_posed
#print axioms twoSpecies_localized_dipole_cauchy

end SeedCore.L5_DiracMaxwellTwoSpecies
