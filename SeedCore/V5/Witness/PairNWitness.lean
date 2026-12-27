import SeedCore.V5.Witness.PairNCap
import SeedCore.V5.Witness.PairNFailure
import SeedCore.V5.Witness.PairNLocal
import SeedCore.V5.Witness.PairNWound

/-!
# Dwa świadectwa ze wspólnym wyborem ładunku

Dane na wejściu to rozmiary torusa, sprzężenia oraz żądany dolny próg.
Wynik podaje cztery funkcje czasu dla każdego z dwóch przebiegów.
Każdy z certyfikatów można niezależnie przenieść przez zgodność z L5.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5 SeedCore.V5.B1Restrict
open SeedCore.V5.B1YM (Couplings Phase Physical number Gauge gauge)
open SeedCore.V5.B1Bridge (axisState axisPath axis_physical G)
open Filter
open scoped Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q M lam v : ℝ} {k : ℕ}

structure SmallWitness (u : SeedPair) (q : ℝ) (c : Couplings)
    (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n) : Prop where
  cap : CapWitness u q c P D A E
  neutral : LocalNeutral u q P D A E
  quadratic : Tendsto (fun t => flux (A t) 2 0 0 / t ^ 2) (𝓝[≠] 0) (𝓝 (-q))
  signed : ∀ᶠ t in 𝓝[≠] (0 : ℝ), q * flux (A t) 2 0 0 < 0

structure LargeWitness (u : SeedPair) (q M : ℝ) (k : ℕ)
    (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n) : Prop where
  core : Solution u q (wound q k) P D A E
  neutral : LocalNeutral u q P D A E
  gauss : ∀ t x, G q (axisPath u q (paired u P D) A E t) x = 0
  huge : Huge q M (A 0)
  initialAngle : q * flux (A 0) 2 0 0 = angle k
  curl : flux (jrChargeCurrent u 0 q (embed u q (A 0)) (paired u P D 0)) 2 0 0 = 2 * q
  dynamic : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Huge q M (A t) ∧ q * flux (A t) 2 0 0 < angle k
  obstruction : ∀ B : LinkArray n, embed u q B = embed u q (A 0) → Mismatch u q B
  noWilson : ∀ (lam v : ℝ) (hl : 0 ≤ lam),
    ¬B1Bridge.motion (params lam v hl) q (axisPath u q (paired u P D) A E)
  noCap : ∀ (lam v : ℝ) (hl : 0 ≤ lam),
    ¬B1General.motion (params lam v hl) (capEnergy q) q (axisPath u q (paired u P D) A E)

theorem small_witness (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0) (hl : 0 ≤ lam)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : 48 * q ^ 2 * layerSize n < Real.pi ^ 2) :
    ∃ (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      SmallWitness u q (params lam v hl) P D A E := by
  obtain ⟨P,D,A,E,h⟩ := cap_exists hu hq hn hl hv hs
  exact ⟨P,D,A,E,h,h.core.local_zero hu,h.exciting.quadratic h.core.initE,
    h.exciting.signed h.core.initE hq⟩

theorem large_witness (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0) (M : ℝ) :
    ∃ (k : ℕ) (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      LargeWitness u q M k P D A E := by
  obtain ⟨k,P,D,A,E,h,hh,hk⟩ := large_exists hu hq hn M
  have hm := hh.mismatch hu hq
  refine ⟨k,P,D,A,E,h,h.local_sheet hu,matrix_gauss hu h.l5 (h.split 0) (h.gauss 0),hh,
    ?_,?_,wound_evolves hu hq hn h hh hk,?_,
    fun _ v hl => wilson_impossible hu hq hl v h.l5 ⟨0,hm.notFlat⟩,
    fun _ v hl => cap_impossible hu hq hl v h.l5 ⟨0,hm.notHalf⟩⟩
  · rw [h.initA, wound_angle hq hn]
  · rw [h.initA, paired, h.initP, h.initD, wound_curl hu hq hn]
  · intro B he
    rw [h.initA] at he
    exact wound_mismatch hu hq hn he

theorem both_witnesses (hn : 1 < n 0) (hl : 0 ≤ lam) (hv : lam = 0 ∨ v ^ 2 = 1) :
    ∃ q : ℝ, 0 < q ∧
      (∃ (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
        SmallWitness pole q (params lam v hl) P D A E) ∧
      ∀ M : ℝ, ∃ (k : ℕ) (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
        LargeWitness pole q M k P D A E := by
  have hq : 0 < testCharge n := testCharge_pos
  exact ⟨testCharge n,hq,small_witness pole_unit hq.ne' hn hl hv
    ((capSmall_iff pole_unit _).mp (testCharge_small pole_unit)),
    large_witness pole_unit hq.ne' hn⟩

end SeedCore.V5.PairN
