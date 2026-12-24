import SeedCore.Spine
import SeedCore.L0_Abstract
import SeedCore.L3_LatticeHodge
import SeedCore.L3_LatticeNonAbelian
import SeedCore.L4_DiracWilsonWellPosed
import SeedCore.L5_DiracMaxwellPhysics
import SeedCore.L5_DiracMaxwellTwoSpecies
import SeedCore.L5_DiscreteIntegrator
import SeedCore.L5_SU3YangMillsDynamics
import SeedCore.L5_DiscreteConsistency
import SeedCore.L5_CoulombAndGreen
import SeedCore.L5_SpinMagneticAndNoether
import SeedCore.L5_SolitonNoGo

/-!
# SeedCore.L6_UnifiedGates — Audytowo Czysty Rejestr Bramek Rdzenia Fizycznego SEED v2 (v7)

Wersja finalna (Fala 10b — zamyka uwagi audytowe (a), (b) i (d) z `30_RAPORT_FALA10_KONSOLIDACJA.txt`):
1. **Czysty rdzeń fizyczny (bez „silosów podręcznikowych” i bez arytmetyki liczb pierwszych):**
   - `L5_LatticeQCD`, `L5_ElectroweakChiral`, `L5_SolitonAndDerrick` i `L5_LatticeGravityGEM`
     zostały wydzielone poza główny pakiet `SeedCoreV2` (do opcjonalnego `SeedExtensions`),
     natomiast `EffectiveAbcGate` i `DirichletGRHGate` przeniesiono do `SeedArithmetic`.
2. **Uogólnione, bezwarunkowe bramki zamknięte (`ClosedCoreGates` = 12 pól certyfikowanych przez `closedCoreGates_witness`):**
   - Wszystkie bramki geometryczno-dynamiczne (`L3`, `L4`, `L5`) są skwantyfikowane po **DOWOLNYM**
     dodatnim 3-torusie `Sites n` (bez sztucznego zawężania do sztywnego `boxDims = (6, 4, 10)`).
   - Warstwa zegarowo-kombinatoryczna (`l1_l2_combinatorial_clock`) i jawny świadek na torusie 240
     (`l4_box240_concrete_witness`) są wyraźnie oddzielone od ogólnej dynamiki.
   - Bramka **`l5_soliton_and_charge_nogo`** obejmuje pełne twierdzenie dynamiczne
     `twoSpecies_continuous_charge_family` (z `∃! sol`), `twoSpecies_no_complete_annihilation`
     oraz ścisły defekt zegara Legendrea–Wiriału w przyciągającym modelu Solera.
3. **Naprawione bramki otwarte (`OpenFrontierGates` — wyłącznie 2 czyste hipotezy fizyczne):**
   - **`ContinuumScalingGate`:** uzupełniono o jawne pola **1-okresowości przestrzennej**
     `periodic_psi`, `periodic_A`, `periodic_E`, dzięki czemu ciągłe rozwiązanie PDE żyje na
     3-torusie `𝕋³ = (ℝ / ℤ)³` (zgodność geometryczna z `Sites (uniformDims N)` dla każdego `t : ℝ`).
   - **`PhysicalSolitonLocalizationGate`:** stała objętość fizyczna `1/8` torusa (`physCoreBox N`:
     kostka `[0, 1/2)³`, `O(N³)` węzłów) oraz fizyczne skalowanie energii
     `gap ≤ (meshH N)⁻¹ * twoSpeciesTotalEnergy` (spójne z `E_lat = h_N · E_phys` w `ContinuumScalingGate`).

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L6_UnifiedGates

open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L3_LatticeHodge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L5_SU3YangMillsDynamics
open SeedCore.L5_DiscreteConsistency
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_SpinMagneticAndNoether
open SeedCore.L5_SolitonNoGo
open Matrix
open scoped BigOperators

/-! ### 1. Uzupełnienie plakietkowe i kanoniczna instancja `boxDims` (`6 × 4 × 10 = 240`) -/

section PlaquetteAction
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem wilsonPlaquetteAction_nonneg {N : ℕ} {U : NonAbelianLinks n N}
    (hU : ∀ a x, IsUnitaryMat (U a x)) (a b : Fin 3) (x : Sites n) :
    0 ≤ wilsonPlaquetteAction U a b x :=
  wilsonActionMat_nonneg (plaquette_unitary hU a b x)

theorem wilsonPlaquetteAction_eq_zero_iff {N : ℕ} {U : NonAbelianLinks n N}
    (hU : ∀ a x, IsUnitaryMat (U a x)) (a b : Fin 3) (x : Sites n) :
    wilsonPlaquetteAction U a b x = 0 ↔ plaquette U a b x = 1 :=
  wilsonActionMat_eq_zero_iff (plaquette_unitary hU a b x)

end PlaquetteAction

def boxDims : Fin 3 → ℕ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 10

instance boxDims_neZero : ∀ a : Fin 3, NeZero (boxDims a) := by
  intro a
  fin_cases a <;> exact ⟨by decide⟩

theorem card_sites_boxDims : Fintype.card (Sites boxDims) = 240 := by
  rw [Fintype.card_pi, Fin.prod_univ_three, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem waveK0_boxDims_one : waveK0 boxDims 1 = Real.pi / 3 := by
  unfold waveK0 boxDims; push_cast; ring

theorem waveOmega0_boxDims_one : waveOmega0 boxDims 1 = 1 := by
  unfold waveOmega0
  rw [waveK0_boxDims_one, show (Real.pi / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  norm_num

theorem maxwell_wave_nontrivial_box240 (m r q : ℝ) :
    DiracMaxwellDynamics (n := boxDims) m r q (fun _ _ => (0, 0))
      (maxwellWaveA (n := boxDims) 1) (maxwellWaveE (n := boxDims) 1) ∧
    (∀ t, gaussDW q (fun _ => 0) (fun _ => (0, 0)) (maxwellWaveE (n := boxDims) 1 t) = 0) ∧
    flux (maxwellWaveA (n := boxDims) 1 0) 0 1 0 = -(1 / 2 : ℝ) ∧
    flux (maxwellWaveA (n := boxDims) 1 0) 0 1 0 ≠ 0 ∧
    maxwellWaveE (n := boxDims) 1 (Real.pi / 2) 1 0 = 1 ∧
    maxwellWaveE (n := boxDims) 1 (Real.pi / 2) 1 0 ≠ 0 := by
  obtain ⟨hDyn, hGauss, hFlux, hE⟩ := maxwell_wave_witness (n := boxDims) m r q 1
  have hFluxVal : flux (maxwellWaveA (n := boxDims) 1 0) 0 1 0 = -(1 / 2 : ℝ) := by
    rw [hFlux, waveK0_boxDims_one, Real.cos_pi_div_three]; norm_num
  have hEVal : maxwellWaveE (n := boxDims) 1 (Real.pi / 2) 1 0 = 1 := by
    rw [hE (Real.pi / 2), waveOmega0_boxDims_one, one_mul, one_mul, Real.sin_pi_div_two]
  refine ⟨hDyn, hGauss, hFluxVal, ?_, hEVal, ?_⟩
  · rw [hFluxVal]; norm_num
  · rw [hEVal]; norm_num

/-! ### 2. Domknięta bramka `SU3YangMillsWellPosedGate` (na dowolnym torusie `Sites n`) -/

structure SU3YangMillsWellPosedGate (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Type where
  global_well_posed :
    ∀ (U₀ : NonAbelianLinks n 3)
      (E₀ : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ a x, IsSU3Mat (U₀ a x)) →
      (∀ a x, (E₀ a x)ᴴ = E₀ a x ∧ Matrix.trace (E₀ a x) = 0) →
      ∃! sol : ℝ → NonAbelianLinks n 3 × (Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ),
        sol 0 = (U₀, E₀) ∧
        SU3YangMillsDynamics (fun t => (sol t).1) (fun t => (sol t).2)
  energy_conserved :
    ∀ (U : ℝ → NonAbelianLinks n 3)
      (E : ℝ → Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ),
      SU3YangMillsDynamics U E →
      ∀ t : ℝ, ymHamiltonian (U t) (E t) = ymHamiltonian (U 0) (E 0)
  gauss_conserved :
    ∀ (U : ℝ → NonAbelianLinks n 3)
      (E : ℝ → Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ),
      SU3YangMillsDynamics U E →
      ∀ t x, ymGauss (U t) (E t) x = ymGauss (U 0) (E 0) x
  nonabelian_witness :
    ∃ (U : ℝ → NonAbelianLinks n 3)
      (E : ℝ → Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ),
      SU3YangMillsDynamics U E ∧
      (∀ t x, ymGauss (U t) (E t) x = 0) ∧
      (∃ t a b x y, U t a x * U t b y ≠ U t b y * U t a x) ∧
      (∃ t a x, E t a x * U t a x ≠ U t a x * E t a x) ∧
      (∃ t a b x, 0 < wilsonPlaquetteAction (U t) a b x)

def su3YangMillsWellPosedGate_closed (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    SU3YangMillsWellPosedGate n where
  global_well_posed := su3YM_global_well_posed (n := n)
  energy_conserved := su3YM_energy_conserved (n := n)
  gauss_conserved := su3YM_gauss_conserved (n := n)
  nonabelian_witness := su3YM_nonabelian_witness (n := n)

/-! ### 3. Kompletny, uogólniony rejestr 12 bezwarunkowo domkniętych bramek rdzenia (`ClosedCoreGates`) -/

structure ClosedCoreGates : Prop where
  l0_abstract_algebra :
    (∀ (ω : ℝ) (u : SeedPair), normSq (Q ω u) = normSq u) ∧
    (∀ (N : ℕ) (k : ZMod N) (u v : ZMod N × ZMod N),
      L0_Abstract.wedge (L0_Abstract.linearStep 1 k 0 1 u) (L0_Abstract.linearStep 1 k 0 1 v) =
        L0_Abstract.wedge u v)
  l1_l2_combinatorial_clock :
    Nonempty (ZMod 60 ≃+* ZMod 3 × ZMod 4 × ZMod 5) ∧
    (∀ (u : SeedPair) (decode : ℝ × ℂ → Bool × Bool),
      ¬ ∀ b : Bool × Bool, ∃ v : SeedPair,
        normSq v = normSq u ∧ blochC v = blochC u ∧ decode (blochX v, blochC v) = b) ∧
    Function.Injective L2_Memory240.locate240
  l3_hodge_general :
    ∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (A : LinkArray n),
      ∃ p : ScalarField n, ∃ A_T : LinkArray n,
        (∑ x : Sites n, p x) = 0 ∧ divergence A_T = 0 ∧
        magnetic A_T = magnetic A ∧ A = electro p + A_T ∧
        linkEnergy A = linkEnergy (electro p) + linkEnergy A_T
  l3_nonabelian_wilson_su3 :
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (N : ℕ) (G : GaugeField n N),
      (∀ x, IsUnitaryMat (G x)) →
      ∀ (U : NonAbelianLinks n N) (a b : Fin 3) (x : Sites n),
        wilsonPlaquetteAction (nonAbelianGaugeTransform G U) a b x =
          wilsonPlaquetteAction U a b x) ∧
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (q : ℝ) (A : LinkArray n) (a b : Fin 3) (x : Sites n),
      wilsonPlaquetteAction (abelianToMatrix q A) a b x = 1 - Real.cos (q * flux A a b x)) ∧
    ((∑ a : Fin 8, (((1 / 2 : ℂ) • gellMann a) * ((1 / 2 : ℂ) • gellMann a))) =
      ((4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))
  l4_wilson_no_doublers :
    ∀ (m r : ℝ) (p : Fin 3 → ℝ), 0 ≤ m → 0 < r →
      (diracWilsonDispersionSq m r p = 0 ↔ m = 0 ∧ ∀ a : Fin 3, Real.cos (p a) = 1)
  l4_global_well_posed :
    ∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)]
      (m r q : ℝ) (Ψ₀ : DiracField n) (A₀ E₀ : LinkArray n),
      ∃! sol : ℝ → State n,
        sol 0 = (Ψ₀, A₀, E₀) ∧
        DiracMaxwellDynamics m r q
          (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2)
  l4_box240_concrete_witness :
    Fintype.card (Sites boxDims) = 240 ∧
    (∀ m r : ℝ, ∃! sol : ℝ → State boxDims,
      sol 0 = (coupledInitPsi (n := boxDims), (0 : LinkArray boxDims), coupledInitE (n := boxDims)) ∧
      DiracMaxwellDynamics m r 1
        (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2) ∧
      HasDerivAt (fun s => matterEnergy m r 1 (sol s).2.1 (sol s).1) 240 0 ∧
      HasDerivAt (fun s => emEnergy (sol s).2.1 (sol s).2.2) (-240) 0 ∧
      (∀ t : ℝ, totalEnergy m r 1 (sol t).1 (sol t).2.1 (sol t).2.2 =
                totalEnergy m r 1 (sol 0).1 (sol 0).2.1 (sol 0).2.2)) ∧
    (∀ m r q : ℝ,
      DiracMaxwellDynamics (n := boxDims) m r q (fun _ _ => (0, 0))
        (maxwellWaveA (n := boxDims) 1) (maxwellWaveE (n := boxDims) 1) ∧
      (∀ t, gaussDW q (fun _ => 0) (fun _ => (0, 0)) (maxwellWaveE (n := boxDims) 1 t) = 0) ∧
      flux (maxwellWaveA (n := boxDims) 1 0) 0 1 0 ≠ 0 ∧
      maxwellWaveE (n := boxDims) 1 (Real.pi / 2) 1 0 ≠ 0)
  l5_openwave_physics_and_discrete :
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (k : Fin 3 → ℤ),
      (∃ a : Fin 3, 1 - SeedCore.L0_Seed.rot (-waveNum (n := n) k a) ≠ 0) →
      ∃ ε₁ ε₂ : Fin 3 → ℂ, IsTransversePol n k ε₁ ∧ IsTransversePol n k ε₂ ∧
        (∀ α β : ℂ, α • ε₁ + β • ε₂ = 0 → α = 0 ∧ β = 0)) ∧
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)]
      (m r q : ℝ) (Ψp₀ Ψm₀ : DiracField n) (A₀ E₀ : LinkArray n),
      ∃! sol : ℝ → State2 n,
        sol 0 = ((Ψp₀, Ψm₀), (A₀, E₀)) ∧
        DiracMaxwellTwoSpecies m r q
          (fun t => (sol t).1.1) (fun t => (sol t).1.2)
          (fun t => (sol t).2.1) (fun t => (sol t).2.2)) ∧
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r q dt : ℝ) (s : State2 n),
      twoSpeciesGauss q (strangStep2 m r q dt s).1.1 (strangStep2 m r q dt s).1.2
        (strangStep2 m r q dt s).2.2 = twoSpeciesGauss q s.1.1 s.1.2 s.2.2 ∧
      strangStep2 m r q (-dt) (strangStep2 m r q dt s) = s)
  l5_su3_ym_dynamics :
    ∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)], Nonempty (SU3YangMillsWellPosedGate n)
  l5_discrete_consistency_and_su3_step :
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n),
      HasDerivAt (fun dt : ℝ => cnStep m r q dt A Ψ) ((-Complex.I) • diracWilsonH m r q A Ψ) 0) ∧
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (dt : ℝ) (U : NonAbelianLinks n 3)
      (E : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ a x, IsSU3Mat (U a x)) →
      (∀ a x, (E a x)ᴴ = E a x ∧ Matrix.trace (E a x) = 0) →
      ∀ x, ymGauss (strangSU3Step dt (U, E)).1 (strangSU3Step dt (U, E)).2 x = ymGauss U E x)
  l5_coulomb_green_and_spin :
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (F : LinkArray n) (Ω : Finset (Sites n)),
      (∑ x ∈ Ω, divergence F x) = boundaryFlux F Ω) ∧
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r q : ℝ) (A : LinkArray n),
      (diracWilsonMat m r q A).IsHermitian) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Matrix.det U = 1 → (su2ToSO3 U = 1 ↔ U = 1 ∨ U = -1)) ∧
    (∀ μ ν : Fin 4, gammaWeyl μ * gammaWeyl ν + gammaWeyl ν * gammaWeyl μ =
      (2 * minkowskiEta μ ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
  l5_soliton_and_charge_nogo :
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r q Q : ℝ), 0 < Q →
      ∀ (xp xm : Sites n), xp ≠ xm → ∀ A₀ : LinkArray n,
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
          (∀ t : ℝ, (∑ x : Sites n, diracDensity ((sol t).1.2 x)) = Q)) ∧
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r q : ℝ)
      (Ψp Ψm : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      DiracMaxwellTwoSpecies m r q Ψp Ψm A E →
      0 < ∑ x : Sites n, diracDensity (Ψp 0 x) →
      ∀ t : ℝ, ¬ (∀ x : Sites n, Ψp t x = (0, 0))) ∧
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r q gS ω : ℝ), 0 < gS →
      ∀ (Ψ₀ : DiracField n) (A₀ E₀ : LinkArray n),
      (∀ x : Sites n,
        diracWilsonH m r q A₀ Ψ₀ x +
          (((-gS * scalarCond (Ψ₀ x) : ℝ) : ℂ) • (Ψ₀ x).2,
           ((-gS * scalarCond (Ψ₀ x) : ℝ) : ℂ) • (Ψ₀ x).1) = (ω : ℂ) • Ψ₀ x) →
      ((∃ x : Sites n, scalarCond (Ψ₀ x) ≠ 0) ∨ 0 < emEnergy A₀ E₀) →
      ω * (∑ x : Sites n, diracDensity (Ψ₀ x)) <
        emEnergy A₀ E₀ + matterEnergy m r q A₀ Ψ₀ -
          (gS / 2) * ∑ x : Sites n, (scalarCond (Ψ₀ x)) ^ 2)

theorem closedCoreGates_witness : ClosedCoreGates where
  l0_abstract_algebra :=
    ⟨L0_Abstract.complex_Q_preserves_normSq_from_abstract, L0_Abstract.zmod_shear_preserves_wedge⟩
  l1_l2_combinatorial_clock :=
    ⟨⟨L1_Clock12_60.crt60RingEquiv⟩, L2_Memory240.r72_no_two_bits_on_single_dial,
     L2_Memory240.locate240_injective⟩
  l3_hodge_general := fun n _ A => by
    obtain ⟨p, hp, _, hdiv, hmag, _, hen⟩ := hodge_decompose (n := n) A
    exact ⟨p, A - electro p, hp, hdiv, hmag, by abel, hen⟩
  l3_nonabelian_wilson_su3 :=
    ⟨fun n _ _ G hG U a b x => wilsonPlaquetteAction_gauge_invariant (n := n) G hG U a b x,
     fun n _ q A a b x => abelian_wilsonAction_eq_one_sub_cos (n := n) q A a b x,
     gellMann_casimir⟩
  l4_wilson_no_doublers := fun m r p hm hr => wilson_eliminates_all_doublers hm hr p
  l4_global_well_posed := fun n _ m r q Ψ₀ A₀ E₀ =>
    diracMaxwell_global_well_posed (n := n) m r q Ψ₀ A₀ E₀
  l4_box240_concrete_witness := by
    refine ⟨card_sites_boxDims, fun m r => ?_, fun m r q => ?_⟩
    · obtain ⟨sol, ⟨h0, hdyn, _, hMat, hEM, _, hTot, _⟩, _⟩ :=
        coupled_energy_exchange_witness (n := boxDims) m r
      rw [card_sites_boxDims] at hMat hEM
      norm_num at hMat hEM
      refine ⟨sol, ⟨h0, hdyn, hMat, hEM, hTot⟩, ?_⟩
      rintro sol' ⟨h0', hdyn', _⟩
      have hU := diracMaxwell_global_well_posed (n := boxDims) m r 1
        coupledInitPsi 0 coupledInitE
      exact hU.unique ⟨h0', hdyn'⟩ ⟨h0, hdyn⟩
    · obtain ⟨hDyn, hGauss, _, hFluxNe, _, hENe⟩ := maxwell_wave_nontrivial_box240 m r q
      exact ⟨hDyn, hGauss, hFluxNe, hENe⟩
  l5_openwave_physics_and_discrete :=
    ⟨fun n _ k hk => exists_two_indep_transverse_pols (n := n) k hk,
     fun n _ m r q Ψp₀ Ψm₀ A₀ E₀ => twoSpecies_global_well_posed (n := n) m r q Ψp₀ Ψm₀ A₀ E₀,
     fun n _ m r q dt s => ⟨strangStep2_gauss_exact (n := n) m r q dt s,
                            strangStep2_time_reversible (n := n) m r q dt s⟩⟩
  l5_su3_ym_dynamics := fun n _ => ⟨su3YangMillsWellPosedGate_closed n⟩
  l5_discrete_consistency_and_su3_step :=
    ⟨fun n _ m r q A Ψ => cnStep_hasDerivAt_zero (n := n) m r q A Ψ,
     fun n _ dt U E hU hE x => strangSU3Step_gauss_exact (n := n) dt U E hU hE x⟩
  l5_coulomb_green_and_spin :=
    ⟨fun n _ F Ω => discrete_gauss_ostrogradsky (n := n) F Ω,
     fun n _ m r q A => diracWilsonMat_isHermitian (n := n) m r q A,
     fun _ hU => su2ToSO3_ker_eq_pm_one hU,
     clifford_anticomm⟩
  l5_soliton_and_charge_nogo :=
    ⟨fun n _ m r q Q hQ xp xm hne A₀ =>
       twoSpecies_continuous_charge_family (n := n) m r q Q hQ xp xm hne A₀,
     fun n _ m r q Ψp Ψm A E hDyn hPos t =>
       twoSpecies_no_complete_annihilation (n := n) m r q Ψp Ψm A E hDyn hPos t,
     fun n _ m r q gS ω hgS Ψ₀ A₀ E₀ hStat hNT =>
       (soler_clock_defect_strict_pos (n := n) m r q gS ω hgS Ψ₀ A₀ E₀ hStat).2.2 hNT⟩

/-! ### 4. Czysto fizyczne bramki otwarte (`OpenFrontierGates` — 2 poprawione hipotezy fizyczne; `ABC`/`GRH` przeniesione do `SeedArithmetic`) -/

def uniformDims (N : ℕ) : Fin 3 → ℕ := fun _ => N + 1
instance uniformDims_neZero (N : ℕ) : ∀ a : Fin 3, NeZero (uniformDims N a) :=
  fun _ => ⟨Nat.succ_ne_zero N⟩

def meshH (N : ℕ) : ℝ := (1 : ℝ) / ((N : ℝ) + 1)
def physCoord (N : ℕ) (x : Sites (uniformDims N)) : Fin 3 → ℝ :=
  fun a => ((x a).val : ℝ) * meshH N

def contInitPsi (y : Fin 3 → ℝ) : DiracSpinor :=
  (((Real.cos (2 * Real.pi * y 0) : ℝ), (Real.sin (2 * Real.pi * y 1) : ℝ)),
   ((Real.sin (2 * Real.pi * y 2) : ℝ), (Real.cos (2 * Real.pi * y 0) : ℝ)))
def contInitA (a : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  if a = 1 then Real.cos (2 * Real.pi * y 0) else 0
def contInitE (a : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  if a = 2 then Real.sin (2 * Real.pi * y 0) else 0

def sampledInitPsi (N : ℕ) : DiracField (uniformDims N) :=
  let s : ℂ := ((meshH N * Real.sqrt (meshH N) : ℝ) : ℂ)
  fun x => let ψ := contInitPsi (physCoord N x); (s • ψ.1, s • ψ.2)
def sampledInitA (N : ℕ) : LinkArray (uniformDims N) :=
  fun a x => meshH N * contInitA a (physCoord N x)
def sampledInitE (N : ℕ) : LinkArray (uniformDims N) :=
  fun a x => (meshH N) ^ 2 * contInitE a (physCoord N x)

def contDiracH (A : Fin 3 → ℝ) (Ψ : DiracSpinor) (dΨ : Fin 3 → DiracSpinor) : DiracSpinor :=
  ((∑ a : Fin 3, pauli a ((-Complex.I) • (dΨ a).1 - ((A a : ℝ) : ℂ) • Ψ.1)) + Ψ.2,
   -(∑ a : Fin 3, pauli a ((-Complex.I) • (dΨ a).2 - ((A a : ℝ) : ℂ) • Ψ.2)) + Ψ.1)
def contCurrent (Ψ : DiracSpinor) (a : Fin 3) : ℝ :=
  (pairInner Ψ.1 (pauli a Ψ.1)).re - (pairInner Ψ.2 (pauli a Ψ.2)).re

def refinedN (k : ℕ) : ℕ := 4 * (k + 1) - 1
def quarterCoord (q : Sites (uniformDims 3)) : Fin 3 → ℝ := fun a => ((q a).val : ℝ) / 4
def refinedSite (k : ℕ) (q : Sites (uniformDims 3)) : Sites (uniformDims (refinedN k)) :=
  fun a => ⟨(q a).val * (k + 1), by
    have hq : (q a).val < 4 := (q a).isLt
    have hm : (q a).val * (k + 1) ≤ 3 * (k + 1) := Nat.mul_le_mul_right _ (by omega)
    show (q a).val * (k + 1) < (4 * (k + 1) - 1) + 1
    omega⟩

/-- **Otwarta bramka fizyczna 1 (Prawdziwa granica kontinuum `h_N → 0` na 3-torusie `𝕋³ = (ℝ/ℤ)³`):**
zawiera jawne pola **1-okresowości przestrzennej** `periodic_psi`, `periodic_A`,
`periodic_E`, aby ciągłe rozwiązanie PDE żyło na tym samym okresowym 3-torusie co siatki kratowe. -/
structure ContinuumScalingGate : Type where
  contPsi : ℝ → (Fin 3 → ℝ) → DiracSpinor
  contA : ℝ → Fin 3 → (Fin 3 → ℝ) → ℝ
  contE : ℝ → Fin 3 → (Fin 3 → ℝ) → ℝ
  dPsi : ℝ → Fin 3 → (Fin 3 → ℝ) → DiracSpinor
  dA : ℝ → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ
  dB : ℝ → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ
  periodic_psi : ∀ t y (a : Fin 3), contPsi t (Function.update y a (y a + 1)) = contPsi t y
  periodic_A : ∀ t b y (a : Fin 3), contA t b (Function.update y a (y a + 1)) = contA t b y
  periodic_E : ∀ t b y (a : Fin 3), contE t b (Function.update y a (y a + 1)) = contE t b y
  init_psi : ∀ y, contPsi 0 y = contInitPsi y
  init_A : ∀ a y, contA 0 a y = contInitA a y
  init_E : ∀ a y, contE 0 a y = contInitE a y
  spatial_dPsi : ∀ t a y,
    HasDerivAt (fun s => (contPsi t (Function.update y a s)).1.1) (dPsi t a y).1.1 (y a) ∧
    HasDerivAt (fun s => (contPsi t (Function.update y a s)).1.2) (dPsi t a y).1.2 (y a) ∧
    HasDerivAt (fun s => (contPsi t (Function.update y a s)).2.1) (dPsi t a y).2.1 (y a) ∧
    HasDerivAt (fun s => (contPsi t (Function.update y a s)).2.2) (dPsi t a y).2.2 (y a)
  spatial_dA : ∀ t a b y,
    HasDerivAt (fun s => contA t b (Function.update y a s)) (dA t a b y) (y a)
  spatial_dB : ∀ t a b y,
    HasDerivAt (fun s => dA t a b (Function.update y b s) - dA t b a (Function.update y b s))
      (dB t a b y) (y b)
  pde_dirac : ∀ t y,
    let H := contDiracH (fun a => contA t a y) (contPsi t y) (fun a => dPsi t a y)
    HasDerivAt (fun s => (contPsi s y).1.1) (-Complex.I * H.1.1) t ∧
    HasDerivAt (fun s => (contPsi s y).1.2) (-Complex.I * H.1.2) t ∧
    HasDerivAt (fun s => (contPsi s y).2.1) (-Complex.I * H.2.1) t ∧
    HasDerivAt (fun s => (contPsi s y).2.2) (-Complex.I * H.2.2) t
  pde_faraday : ∀ t a y, HasDerivAt (fun s => contA s a y) (-contE t a y) t
  pde_ampere : ∀ t a y,
    HasDerivAt (fun s => contE s a y)
      ((∑ b : Fin 3, dB t a b y) - contCurrent (contPsi t y) a) t
  latticeSeq : (N : ℕ) → ℝ → State (uniformDims N)
  lattice_init : ∀ N : ℕ,
    latticeSeq N 0 = (sampledInitPsi N, sampledInitA N, sampledInitE N)
  lattice_solves : ∀ N : ℕ,
    DiracMaxwellDynamics (n := uniformDims N) (meshH N) 1 1
      (fun t => (latticeSeq N t).1) (fun t => (latticeSeq N t).2.1) (fun t => (latticeSeq N t).2.2)
  converges_psi : ∀ (t : ℝ) (q : Sites (uniformDims 3)),
    Filter.Tendsto
      (fun k : ℕ =>
        let N := refinedN k
        let invS : ℂ := (((meshH N * Real.sqrt (meshH N))⁻¹ : ℝ) : ℂ)
        let ψ := (latticeSeq N (t / meshH N)).1 (refinedSite k q)
        (invS • ψ.1, invS • ψ.2))
      Filter.atTop (nhds (contPsi t (quarterCoord q)))
  converges_A : ∀ (t : ℝ) (a : Fin 3) (q : Sites (uniformDims 3)),
    Filter.Tendsto
      (fun k : ℕ =>
        let N := refinedN k
        (meshH N)⁻¹ * (latticeSeq N (t / meshH N)).2.1 a (refinedSite k q))
      Filter.atTop (nhds (contA t a (quarterCoord q)))
  converges_E : ∀ (t : ℝ) (a : Fin 3) (q : Sites (uniformDims 3)),
    Filter.Tendsto
      (fun k : ℕ =>
        let N := refinedN k
        ((meshH N) ^ 2)⁻¹ * (latticeSeq N (t / meshH N)).2.2 a (refinedSite k q))
      Filter.atTop (nhds (contE t a (quarterCoord q)))

/-- Kostka o STAŁEJ objętości fizycznej `1/8` torusa (`[0, 1/2)³`, czyli `O(N³)` węzłów —
NIE kurczy się do punktu przy `N → ∞`, w odróżnieniu od dawnego 8-węzłowego `coreBox`). -/
def physCoreBox (N : ℕ) : Finset (Sites (uniformDims N)) :=
  Finset.univ.filter fun x => ∀ a : Fin 3, 2 * (x a).val < N + 1

section PhysicalSoliton
attribute [local irreducible] matterEnergy twoSpeciesTotalEnergy

/-- **Otwarta bramka fizyczna 2 (Trwała lokalizacja neutralnego układu dwugatunkowego w stałej
objętości fizycznej `[0, 1/2)³` przy pustej próżni `bg ≡ 0`):**
w odróżnieniu od jednorodnego rozproszenia (które daje tylko `1/8` normy w `physCoreBox N`),
wymaga utrzymania co najmniej `1/2` normy obu gatunków w stałej kostce fizycznej `[0, 1/2)³`
dla wszystkich `t : ℝ` i `N ≥ 3`, z `twoSpeciesGauss = 0` (`bg ≡ 0`) oraz dodatnią fizyczną energią
całkowitą `(meshH N)⁻¹ * twoSpeciesTotalEnergy ≥ gap` (spójną ze skalowaniem `E_lat = h_N · E_phys`
z `ContinuumScalingGate`). -/
structure PhysicalSolitonLocalizationGate : Type where
  gap : ℝ
  hgap : 0 < gap
  sol : (N : ℕ) → ℝ → State2 (uniformDims N)
  solves : ∀ N : ℕ, 3 ≤ N →
    DiracMaxwellTwoSpecies (n := uniformDims N) (meshH N) 1 1
      (fun t => (sol N t).1.1) (fun t => (sol N t).1.2)
      (fun t => (sol N t).2.1) (fun t => (sol N t).2.2)
  unit_norms : ∀ N : ℕ, 3 ≤ N → ∀ t : ℝ,
    (∑ x : Sites (uniformDims N), diracDensity ((sol N t).1.1 x)) = 1 ∧
    (∑ x : Sites (uniformDims N), diracDensity ((sol N t).1.2 x)) = 1
  gauss_zero_empty_bg : ∀ N : ℕ, 3 ≤ N → ∀ t : ℝ,
    twoSpeciesGauss 1 (sol N t).1.1 (sol N t).1.2 (sol N t).2.2 = 0
  uniform_physical_localization : ∀ N : ℕ, 3 ≤ N → ∀ t : ℝ,
    (1 / 2 : ℝ) ≤ ∑ x ∈ physCoreBox N, diracDensity ((sol N t).1.1 x) ∧
    (1 / 2 : ℝ) ≤ ∑ x ∈ physCoreBox N, diracDensity ((sol N t).1.2 x)
  uniform_energy_gap : ∀ N : ℕ, 3 ≤ N → ∀ t : ℝ,
    gap ≤ (meshH N)⁻¹ * twoSpeciesTotalEnergy (meshH N) 1 1
      (sol N t).1.1 (sol N t).1.2 (sol N t).2.1 (sol N t).2.2

end PhysicalSoliton

/-- Czysto fizyczny rejestr otwartych hipotez (`ABC` i `GRH` przeniesiono do `SeedArithmetic`). -/
structure OpenFrontierGates : Type where
  continuumScaling : ContinuumScalingGate
  physicalSolitonLocalization : PhysicalSolitonLocalizationGate

#print axioms wilsonPlaquetteAction_nonneg
#print axioms wilsonPlaquetteAction_eq_zero_iff
#print axioms maxwell_wave_nontrivial_box240
#print axioms su3YangMillsWellPosedGate_closed
#print axioms closedCoreGates_witness

end SeedCore.L6_UnifiedGates
