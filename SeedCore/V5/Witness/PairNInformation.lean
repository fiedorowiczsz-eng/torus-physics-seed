import SeedCore.V5.Witness.PairNWitness
import SeedCore.V5.Witness.PairNOrbit

/-!
# Przyspieszenie rzeczywistego strumienia a informacja w stanie zwartym

Predyktor może czytać pełny stan początkowy 36A, wraz z pędami, Higgsem
i obiema składowymi materii. Nawet przy dowolnie wielu skończonych etykietach
błąd predykcji (qB)''(0) jest nieograniczony na rodzinie dokładnych rozwiązań
L5 z G = 0. Nie wymaga to ciągłości predyktora.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q M R : ℝ} {k : ℕ}
variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem Huge.mono {B : LinkArray n} (h : Huge q M B) (hr : R ≤ M) : Huge q R B :=
  ⟨(max_le_max hr le_rfl).trans_lt h.1,(max_le_max hr le_rfl).trans_lt h.2⟩

theorem LargeWitness.mono (h : LargeWitness u q M k P D A E) (hr : R ≤ M) :
    LargeWitness u q R k P D A E :=
  { h with
    huge := h.huge.mono hr
    dynamic := h.dynamic.mono fun _ ht => ⟨ht.1.mono hr,ht.2⟩ }

def commonState (u : SeedPair) (q : ℝ) : Phase n :=
  axisState u q (join u layerP layerD) (wound q 0) 0

theorem LargeWitness.compact_init (hu : normSq u = 1) (hq : q ≠ 0)
    (h : LargeWitness u q M k P D A E) :
    axisPath u q (paired u P D) A E 0 = commonState u q := by
  rw [axisPath, paired, h.core.initP, h.core.initD, h.core.initA, h.core.initE,
    commonState, axisState, axisState, wound_same_links hu hq k 0]

theorem finite_acceleration_error (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    {ι : Type*} [Finite ι] (F : Phase n → ι → ℝ) (R : ℝ) :
    ∃ (k : ℕ) (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      LargeWitness u q R k P D A E ∧
      axisPath u q (paired u P D) A E 0 = commonState u q ∧
      (∀ t, HasDerivAt (fun s => q * flux (A s) 2 0 0) (q * -flux (E t) 2 0 0) t) ∧
      HasDerivAt (fun t => q * -flux (E t) 2 0 0) (deceleration n q k) 0 ∧
      ∀ j, R < |deceleration n q k - F (axisPath u q (paired u P D) A E 0) j| := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j => |F (commonState u q) j|)).bddAbove
  obtain ⟨k,P,D,A,E,h⟩ := large_witness hu hq hn (max R (R + C + 2 * q ^ 2))
  refine ⟨k,P,D,A,E,h.mono (le_max_left _ _),h.compact_init hu hq,
    fun t => (flux_rate h.core.l5 t 2 0 0).const_mul q,wound_acceleration hu hq hn h.core,?_⟩
  intro j
  rw [h.compact_init hu hq]
  have hb : |F (commonState u q) j| ≤ C := hC ⟨j,rfl⟩
  have ha : 0 < angle k := by unfold angle; positivity
  have hh := h.huge.1
  rw [h.initialAngle, abs_of_pos ha] at hh
  have ht := (le_max_right R (R + C + 2 * q ^ 2)).trans_lt
    ((le_max_left _ _).trans_lt hh)
  apply lt_of_lt_of_le _ (neg_le_abs _)
  unfold deceleration factor
  split <;> linarith [(abs_le.mp hb).1]

end SeedCore.V5.PairN
