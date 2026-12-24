import SeedCore.L6_UnifiedGates

/-!
# SeedCore.L7_SeedUniverse — Zunifikowany Rdzeń Matematyczno-Fizyczny SEED v2

Wersja audytowa 4b (zamyka uwagi audytowe 2, 3 i 4 z `11_RAPORT_FALA4_FINALNY.txt`):
1. **`diracMaxwell_neutral_cauchy_problem`:** pełne twierdzenie międzywarstwowe (`L3 + L4`)
   z jednoznacznością i ostrą minimalnością energii początkowego pola `E₀` oraz globalnym `∃!`
   rozwiązaniem na całym `ℝ`, zachowującym Gaussa, normę, energię i plakietkę `U(1) ↪ U(N)`.
2. **`SeedUniverse n` (wzmocnione certyfikaty z pełnym `∃!` i ostrą minimalnością):**
   - obejmuje warstwy `L0`, `L1`, `L2` (bariera R72 + iniektywność `locate240`), `L3` (Hodge + `U(N)/SU(3)`)
     oraz pełne, nieosłabione twierdzenia `L4` z jednoznacznością `∃!`.
   - Uwaga metodologiczna (Uwaga 3): `canonicalSeedUniverse : SeedUniverse n` zachodzi dla KAŻDEGO
     dodatniego torusa `Sites n`. Wymiar `boxDims = (6, 4, 10)` (`|Sites boxDims| = 240`) nie jest
     wyprowadzany z dynamiki `L4`, lecz pochodzi z warstwy kombinatoryczno-zegarowej `L1 × L2`
     (4 gałęzie R72 × 60 taktów CRT) i stanowi kanoniczną instancję modelu w `box240SeedUniverse_complete`.
3. **`box240SeedUniverse_complete`:** bez pustych kwantyfikatorów — zmienne `m, r, q` są jawnie
   związane w `DiracMaxwellDynamics` i `gaussDW` nietrywialnej fali EM.

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L7_SeedUniverse

open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L3_LatticeHodge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L6_UnifiedGates
open Matrix
open scoped BigOperators

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- **Pełny neutralny problem Cauchy'ego Diraca–Wilsona–Maxwella (`L3_LatticeHodge` + `L4_DiracWilsonWellPosed`):**
dla dowolnych `(m, r, q : ℝ)`, neutralnej konfiguracji fermionowej `Ψ₀` względem tła `bg`
oraz dowolnego potencjału początkowego `A₀`:
1. istnieje dokładnie jedno początkowe pole elektryczne `E₀` minimalnej energii spełniające
   więz Gaussa `gaussDW q bg Ψ₀ E₀ = 0` (z ostrą minimalnością dla każdego `E' ≠ E₀`);
2. z danych `(Ψ₀, A₀, E₀)` istnieje dokładnie jedno globalne rozwiązanie `sol : ℝ → State n`
   na całym `ℝ`;
3. wzdłuż całej trajektorii zachowane są: więz Gaussa (`gaussDW = 0`), całkowita norma fermionowa,
   całkowita energia `totalEnergy` oraz zgodność działania plakietkowego `U(1) ↪ U(N)` dla `N = 1`. -/
theorem diracMaxwell_neutral_cauchy_problem (m r q : ℝ)
    (bg : ScalarField n) (Ψ₀ : DiracField n) (A₀ : LinkArray n)
    (hNeut : (∑ x : Sites n, (diracDensity (Ψ₀ x) - bg x)) = 0) :
    ∃ E₀ : LinkArray n,
      gaussDW q bg Ψ₀ E₀ = 0 ∧
      (∀ E' : LinkArray n, gaussDW q bg Ψ₀ E' = 0 → E' ≠ E₀ → linkEnergy E₀ < linkEnergy E') ∧
      (∃! sol : ℝ → State n,
        sol 0 = (Ψ₀, A₀, E₀) ∧
        DiracMaxwellDynamics m r q
          (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2)) ∧
      (∀ sol : ℝ → State n,
        sol 0 = (Ψ₀, A₀, E₀) →
        DiracMaxwellDynamics m r q
          (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2) →
        (∀ t : ℝ, gaussDW q bg (sol t).1 (sol t).2.2 = 0) ∧
        (∀ t : ℝ, (∑ x : Sites n, diracDensity ((sol t).1 x)) =
                  (∑ x : Sites n, diracDensity (Ψ₀ x))) ∧
        (∀ t : ℝ, totalEnergy m r q (sol t).1 (sol t).2.1 (sol t).2.2 =
                  totalEnergy m r q Ψ₀ A₀ E₀) ∧
        (∀ t : ℝ, ∀ a b : Fin 3, ∀ x : Sites n,
          wilsonPlaquetteAction (abelianToMatrix q (sol t).2.1) a b x =
            1 - Real.cos (q * flux (sol t).2.1 a b x))) := by
  obtain ⟨E₀, ⟨hGauss0, hMinLe⟩, hUniq⟩ := dirac_neutral_gauss_solvable (n := n) q bg Ψ₀ hNeut
  have hMin : ∀ E' : LinkArray n, gaussDW q bg Ψ₀ E' = 0 → E' ≠ E₀ →
      linkEnergy E₀ < linkEnergy E' := by
    intro E' hE' hne
    by_contra hle
    push Not at hle
    exact hne (hUniq E' ⟨hE', fun E'' hE'' => hle.trans (hMinLe E'' hE'')⟩)
  refine ⟨E₀, hGauss0, hMin, diracMaxwell_global_well_posed (n := n) m r q Ψ₀ A₀ E₀, ?_⟩
  intro sol h0 hDyn
  have h0_1 : (sol 0).1 = Ψ₀ := congrArg Prod.fst h0
  have h0_21 : (sol 0).2.1 = A₀ := congrArg (fun p : State n => p.2.1) h0
  have h0_22 : (sol 0).2.2 = E₀ := congrArg (fun p : State n => p.2.2) h0
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t a b x => ?_⟩
  · have hg := gaussDW_conserved m r q bg
      (fun s => (sol s).1) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hDyn t 0
    rw [h0_1, h0_22, hGauss0] at hg
    exact hg
  · have hn := totalNorm_conserved m r q
      (fun s => (sol s).1) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hDyn t 0
    rw [h0_1] at hn
    exact hn
  · have he := totalEnergy_conserved m r q
      (fun s => (sol s).1) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hDyn t 0
    rw [h0_1, h0_21, h0_22] at he
    exact he
  · exact abelian_wilsonAction_eq_one_sub_cos q (sol t).2.1 a b x

/-- **Zunifikowany certyfikat Rdzenia `SEED v2` na dowolnym 3-torusie `Sites n`:**
zawiera pełne, nieosłabione twierdzenia `L0–L4` (z jednoznacznością `∃!` i ostrą minimalnością `E₀`). -/
structure SeedUniverse (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop where
  l0_abstract_unitary :
    ∀ (ω : ℝ) (u : SeedPair), normSq (Q ω u) = normSq u
  l1_clock_crt :
    Nonempty (ZMod 60 ≃+* ZMod 3 × ZMod 4 × ZMod 5)
  l2_r72_barrier :
    (∀ (u : SeedPair) (decode : ℝ × ℂ → Bool × Bool),
      ¬ ∀ b : Bool × Bool, ∃ v : SeedPair,
        normSq v = normSq u ∧ blochC v = blochC u ∧ decode (blochX v, blochC v) = b) ∧
    Function.Injective L2_Memory240.locate240
  l3_hodge :
    ∀ A : LinkArray n, ∃ p : ScalarField n, ∃ A_T : LinkArray n,
      (∑ x : Sites n, p x) = 0 ∧ divergence A_T = 0 ∧
      magnetic A_T = magnetic A ∧ A = electro p + A_T ∧
      linkEnergy A = linkEnergy (electro p) + linkEnergy A_T
  l3_nonabelian_gauge :
    ∀ (N : ℕ) (G : GaugeField n N), (∀ x, IsUnitaryMat (G x)) →
      ∀ (U : NonAbelianLinks n N) (a b : Fin 3) (x : Sites n),
        wilsonPlaquetteAction (nonAbelianGaugeTransform G U) a b x =
          wilsonPlaquetteAction U a b x
  l3_su3_casimir :
    (∑ a : Fin 8, (((1 / 2 : ℂ) • gellMann a) * ((1 / 2 : ℂ) • gellMann a))) =
      ((4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
  l4_no_doublers :
    ∀ (m r : ℝ) (p : Fin 3 → ℝ), 0 ≤ m → 0 < r →
      (diracWilsonDispersionSq m r p = 0 ↔ m = 0 ∧ ∀ a : Fin 3, Real.cos (p a) = 1)
  l4_neutral_cauchy :
    ∀ (m r q : ℝ) (bg : ScalarField n) (Ψ₀ : DiracField n) (A₀ : LinkArray n),
      (∑ x : Sites n, (diracDensity (Ψ₀ x) - bg x)) = 0 →
      ∃ E₀ : LinkArray n,
        gaussDW q bg Ψ₀ E₀ = 0 ∧
        (∀ E' : LinkArray n, gaussDW q bg Ψ₀ E' = 0 → E' ≠ E₀ → linkEnergy E₀ < linkEnergy E') ∧
        (∃! sol : ℝ → State n,
          sol 0 = (Ψ₀, A₀, E₀) ∧
          DiracMaxwellDynamics m r q
            (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2)) ∧
        (∀ sol : ℝ → State n,
          sol 0 = (Ψ₀, A₀, E₀) →
          DiracMaxwellDynamics m r q
            (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2) →
          (∀ t : ℝ, gaussDW q bg (sol t).1 (sol t).2.2 = 0) ∧
          (∀ t : ℝ, totalEnergy m r q (sol t).1 (sol t).2.1 (sol t).2.2 =
                    totalEnergy m r q Ψ₀ A₀ E₀))
  l4_nontrivial_exchange :
    ∀ m r : ℝ, ∃! sol : ℝ → State n,
      sol 0 = (coupledInitPsi (n := n), (0 : LinkArray n), coupledInitE (n := n)) ∧
      DiracMaxwellDynamics m r 1
        (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2) ∧
      HasDerivAt (fun s => matterEnergy m r 1 (sol s).2.1 (sol s).1)
        (Fintype.card (Sites n) : ℝ) 0 ∧
      HasDerivAt (fun s => emEnergy (sol s).2.1 (sol s).2.2)
        (-(Fintype.card (Sites n) : ℝ)) 0 ∧
      (0 < (Fintype.card (Sites n) : ℝ))

/-- **Twierdzenie o istnieniu kanonicznego modelu `SeedUniverse n` dla każdego torusa `Sites n`.** -/
theorem canonicalSeedUniverse : SeedUniverse n where
  l0_abstract_unitary := L0_Abstract.complex_Q_preserves_normSq_from_abstract
  l1_clock_crt := ⟨L1_Clock12_60.crt60RingEquiv⟩
  l2_r72_barrier := ⟨L2_Memory240.r72_no_two_bits_on_single_dial, L2_Memory240.locate240_injective⟩
  l3_hodge := fun A => by
    obtain ⟨p, hp, _, hdiv, hmag, _, hen⟩ := hodge_decompose (n := n) A
    exact ⟨p, A - electro p, hp, hdiv, hmag, by abel, hen⟩
  l3_nonabelian_gauge := fun _ G hG U a b x =>
    wilsonPlaquetteAction_gauge_invariant G hG U a b x
  l3_su3_casimir := gellMann_casimir
  l4_no_doublers := fun m r p hm hr => wilson_eliminates_all_doublers hm hr p
  l4_neutral_cauchy := fun m r q bg Ψ₀ A₀ hNeut => by
    obtain ⟨E₀, hGauss0, hMin, hUniq, hProp⟩ :=
      diracMaxwell_neutral_cauchy_problem (n := n) m r q bg Ψ₀ A₀ hNeut
    refine ⟨E₀, hGauss0, hMin, hUniq, fun sol h0 hDyn => ?_⟩
    obtain ⟨hGauss, _, hEn, _⟩ := hProp sol h0 hDyn
    exact ⟨hGauss, hEn⟩
  l4_nontrivial_exchange := fun m r => by
    obtain ⟨sol, ⟨h0, hDyn, _, hMat, hEM, hPos, _, _⟩, _⟩ :=
      coupled_energy_exchange_witness (n := n) m r
    refine ⟨sol, ⟨h0, hDyn, hMat, hEM, hPos⟩, ?_⟩
    rintro sol' ⟨h0', hDyn', _⟩
    have hU := diracMaxwell_global_well_posed (n := n) m r 1
      coupledInitPsi 0 coupledInitE
    exact hU.unique ⟨h0', hDyn'⟩ ⟨h0, hDyn⟩

end Lattice

/-- Kanoniczna instancja modelu `SeedUniverse` na 240-węzłowym torusie `6 × 4 × 10` (`boxDims`),
wraz z zamkniętymi bramkami rdzenia i jawną nietrywialną falą EM dla dowolnych `(m, r, q)`. -/
theorem box240SeedUniverse_complete :
    SeedUniverse boxDims ∧
    ClosedCoreGates ∧
    Fintype.card (Sites boxDims) = 240 ∧
    (∀ m r q : ℝ,
      DiracMaxwellDynamics (n := boxDims) m r q (fun _ _ => (0, 0))
        (maxwellWaveA (n := boxDims) 1) (maxwellWaveE (n := boxDims) 1) ∧
      (∀ t, gaussDW q (fun _ => 0) (fun _ => (0, 0)) (maxwellWaveE (n := boxDims) 1 t) = 0) ∧
      flux (maxwellWaveA (n := boxDims) 1 0) 0 1 0 = -(1 / 2 : ℝ) ∧
      maxwellWaveE (n := boxDims) 1 (Real.pi / 2) 1 0 = 1) := by
  refine ⟨canonicalSeedUniverse (n := boxDims), closedCoreGates_witness, card_sites_boxDims, ?_⟩
  intro m r q
  obtain ⟨hDyn, hGauss, hFlux, _, hE, _⟩ := maxwell_wave_nontrivial_box240 m r q
  exact ⟨hDyn, hGauss, hFlux, hE⟩

#print axioms diracMaxwell_neutral_cauchy_problem
#print axioms canonicalSeedUniverse
#print axioms box240SeedUniverse_complete

end SeedCore.L7_SeedUniverse
