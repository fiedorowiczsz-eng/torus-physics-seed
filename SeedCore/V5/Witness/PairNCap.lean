import SeedCore.V5.Witness.PairNBridge
import SeedCore.V5.Witness.PairNThreshold
import SeedCore.V5.Witness.PairNExcitation

/-!
# Świadek neutralny w pełnym układzie capEnergy

Hamiltonian zawiera wszystkie stopnie swobody SU(2) i Higgsa. Trajektoria
pozostaje na osi dzięki jednoznaczności w całej przestrzeni stanów.
Ładunek można wybrać jawnie i niezależnie od sprzężeń potencjału Higgsa.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q lam v : ℝ}
variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

def layerSite (p : Fin (n 1) × Fin (n 2)) : Sites n
  | 0 => 0
  | 1 => p.1
  | 2 => p.2

/-- Jawna liczba stopni swobody obsadzonych przez każdą linię. -/
theorem layerSize_eq : layerSize n = (n 1 : ℝ) * (n 2 : ℝ) := by
  calc
    layerSize n = ∑ _p : Fin (n 1) × Fin (n 2), (1 : ℝ) := by
      unfold layerSize
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ => layerSite (n := n) p)
        (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩) ?_ ?_ (fun _ _ => rfl)
      · intro p _ z _ he
        exact Prod.ext (congrFun he 1) (congrFun he 2)
      · intro x hx
        refine ⟨(x 1,x 2), Finset.mem_univ _, ?_⟩
        funext i
        fin_cases i
        · exact (Finset.mem_filter.mp hx).2.symm
        · rfl
        · rfl
    _ = _ := by simp

structure CapWitness (u : SeedPair) (q : ℝ) (c : Couplings)
    (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n) : Prop where
  core : Solution u q 0 P D A E
  exciting : Excitation u q P D A E
  small : capSmall u 0 0 0 q (start (n := n) u 0)
  strict : ∀ t i j x, |q * flux (A t) i j x| < Real.pi / 2
  exact_energy : ∀ t, capEnergy q (embed u q (A t)) = emEnergy (A t) 0
  exact_force : ∀ t, capMagnetic q (A t) = magnetic (A t)
  full : B1General.motion c (capEnergy q) q (axisPath u q (paired u P D) A E)
  unique : ∀ z : ℝ → Phase n, z 0 = axisState (n := n) u q (join u layerP layerD) 0 0 →
    B1General.motion c (capEnergy q) q z → z = axisPath u q (paired u P D) A E
  gauss : ∀ t x, G q (axisPath u q (paired u P D) A E t) x = 0
  number : ∀ t, SeedCore.V5.B1YM.number (axisPath u q (paired u P D) A E t).1.2.2 =
    2 * layerSize n
  conservation : ∀ t, B1General.total c (capEnergy q) (axisPath u q (paired u P D) A E t) =
    B1General.total c (capEnergy q) (axisState (n := n) u q (join u layerP layerD) 0 0)
  covariance : ∀ g : Gauge n, B1General.motion c (capEnergy q) q
    (fun t => gauge g (axisPath u q (paired u P D) A E t))
  noWilson : ¬B1Bridge.motion c q (axisPath u q (paired u P D) A E)

theorem cap_witness (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0) (hl : 0 ≤ lam)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : capSmall u 0 0 0 q (start (n := n) u 0))
    (h : Solution u q 0 P D A E) :
    CapWitness u q (params lam v hl) P D A E := by
  have he := h.excitation hu hq hn
  have hi : paired u P D 0 = join u layerP layerD := by rw [paired, h.initP, h.initD]
  have hs₀ : capSmall u 0 0 0 q (paired u P D 0, A 0, E 0) := by
    rw [hi, h.initA, h.initE]
    exact hs
  obtain ⟨hb,hm⟩ := cap_exact_of_initial hu hq hl hv h.l5 (h.split 0) hs₀
  have hc (t) := (halfBranch_iff q _).mpr (closed_of_open (hb t))
  have hd := ((hm _).mpr rfl).2
  refine ⟨h,he,hs,?_,fun t => (capEnergy_iff hu hq _).mpr (hc t),
    fun t => (capMagnetic_iff hq _).mpr (hc t),hd,?_,
    matrix_gauss hu h.l5 (h.split 0) (h.gauss 0),h.number,?_,
    B1General.covariant (B1General.regular_cap q) (B1General.invariant_cap q) hq hd,?_⟩
  · intro t i j x
    have hh := hb t i j x
    rw [mul_assoc, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    linarith
  · intro z hz hdz
    exact (hm z).mp ⟨by rw [hi,h.initA,h.initE]; exact hz,hdz⟩
  · intro t
    have hh := (B1General.conserved (B1General.regular_cap q)
      (B1General.invariant_cap q) hq hd t 0).1
    have hstart : axisPath u q (paired u P D) A E 0 = axisState (n := n) u q (join u layerP layerD) 0 0 :=
      by rw [axisPath,hi,h.initA,h.initE]
    exact hh.trans (congrArg (B1General.total (params lam v hl) (capEnergy q)) hstart)
  · obtain ⟨t,_,_,ht⟩ := he.immediate 1 one_pos
    exact wilson_impossible hu hq hl v h.l5 ⟨t,fun hf => ht (congrFun (congrFun (congrFun hf 2) 0) 0)⟩

theorem CapWitness.total_zero (hu : normSq u = 1) {hl : 0 ≤ lam}
    (hv : lam = 0 ∨ v ^ 2 = 1) (h : CapWitness u q (params lam v hl) P D A E) (t : ℝ) :
    B1General.total (params lam v hl) (capEnergy q)
      (axisPath u q (paired u P D) A E t) = 0 := by
  change axisEnergy (capEnergy q) u lam v 0 0 0 q (paired u P D t) (A t) (E t) = 0
  rw [(axis_energy_identity hu (capEnergy q) lam v 0 0 0 q
    (paired u P D t) (A t) (E t)).mpr (h.exact_energy t),
    h.core.energy t, layer_energy_zero hu, zero_add]
  have hunit : colourPair (blochHiggs u) (blochHiggs u) = 1 := axis_self hu
  rcases hv with hzero | hv'
  · simp [higgsPotential,hzero]
  · simp [higgsPotential,constantHiggs,hunit,hv']

/-- Wzbudzeniu pola odpowiada ujemny wkład energii materii,
zgodnie z zachowaniem całej energii. -/
theorem Solution.energy_transfer (hu : normSq u = 1) (h : Solution u q 0 P D A E)
    {t : ℝ} (ht : flux (A t) 2 0 0 ≠ 0) :
    0 < emEnergy (A t) (E t) ∧
    jrEnergy 0 0 0 (embed u q (A t)) (constantHiggs u) (paired u P D t) =
      -emEnergy (A t) (E t) := by
  constructor
  · linarith [sq_pos_of_ne_zero ht,flux_square_bound (A t) (E t) 2 0 0]
  · have hh := h.energy t
    rw [layer_energy_zero hu, jrCoupledEnergy] at hh
    exact eq_neg_of_add_eq_zero_right hh

theorem cap_exists (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0) (hl : 0 ≤ lam)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : 48 * q ^ 2 * layerSize n < Real.pi ^ 2) :
    ∃ (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      CapWitness u q (params lam v hl) P D A E := by
  obtain ⟨P,D,A,E,h⟩ := solution_exists (n := n) hu q 0
  exact ⟨P,D,A,E,cap_witness hu hq hn hl hv ((capSmall_iff hu _).mpr hs) h⟩

theorem cap_example (hn : 1 < n 0) (hl : 0 ≤ lam) (hv : lam = 0 ∨ v ^ 2 = 1) :
    ∃ (q : ℝ) (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      0 < q ∧ CapWitness pole q (params lam v hl) P D A E := by
  obtain ⟨P,D,A,E,h⟩ := solution_exists (n := n) pole_unit (testCharge n) 0
  have hq : 0 < testCharge n := testCharge_pos
  exact ⟨testCharge n,P,D,A,E,hq,
    cap_witness pole_unit hq.ne' hn hl hv (testCharge_small (n := n) pole_unit) h⟩

end SeedCore.V5.PairN
