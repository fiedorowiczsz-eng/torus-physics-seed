import SeedCore.V5.LiePotential.BchAExp
import SeedCore.V5.LiePotential.BchARigidity
import SeedCore.V5.LiePotential.BchAAxes
import SeedCore.V5.LiePotential.BchAField
import SeedCore.V5.LiePotential.BchAPlate
import SeedCore.V5.LiePotential.BchABound
import SeedCore.V5.LiePotential.BchAPrincipal
import SeedCore.V5.LiePotential.BchASpectral
import SeedCore.V5.LiePotential.BchAAxial
import SeedCore.V5.LiePotential.BchAScope
import SeedCore.V5.LiePotential.BchACut
import SeedCore.V5.LiePotential.BchAConnectivity
import SeedCore.V5.LiePotential.BchALocal
import SeedCore.V5.LiePotential.BchALower
import SeedCore.V5.LiePotential.BchAEdges
import SeedCore.V5.LiePotential.BchAWalls
import SeedCore.V5.LiePotential.BchAAngles
import SeedCore.V5.LiePotential.BchACompactAxis
import SeedCore.V5.LiePotential.BchAChoice
import SeedCore.V5.LiePotential.BchATorsion
import SeedCore.V5.LiePotential.BchAHamiltonian
import SeedCore.V5.LiePotential.BchAGauss
import SeedCore.V5.LiePotential.BchAWard
import SeedCore.V5.LiePotential.BchACharge
import SeedCore.V5.LiePotential.BchASlope
import SeedCore.V5.LiePotential.BchAOffAxis
import SeedCore.V5.LiePotential.BchAFibres
import SeedCore.V5.LiePotential.BchANoAction
import SeedCore.V5.LiePotential.BchAPolar
import SeedCore.V5.LiePotential.BchACircle
import SeedCore.V5.LiePotential.BchADiscrete
import SeedCore.V5.LiePotential.BchASigns
import SeedCore.V5.LiePotential.BchAFlip
import SeedCore.V5.LiePotential.BchACentral
import SeedCore.V5.LiePotential.BchARadial
import SeedCore.V5.LiePotential.BchABijection
import SeedCore.V5.LiePotential.BchAClassification
import SeedCore.V5.LiePotential.BchAResonance
import SeedCore.V5.LiePotential.BchAClosed
import SeedCore.V5.LiePotential.BchADiagonal
import SeedCore.V5.LiePotential.BchAAlternating
import SeedCore.V5.LiePotential.BchAGradient
import SeedCore.V5.LiePotential.BchAStrict
import SeedCore.V5.LiePotential.BchAPauli
import SeedCore.V5.LiePotential.BchAMirror
import SeedCore.V5.LiePotential.BchATiles
import SeedCore.V5.LiePotential.BchASignedFlat
import SeedCore.V5.LiePotential.BchAFlat
import SeedCore.V5.LiePotential.BchASeparation
import SeedCore.V5.LiePotential.BchALimits
import SeedCore.V5.LiePotential.BchAApprox
import SeedCore.V5.LiePotential.BchASignBound
import SeedCore.V5.LiePotential.BchAInfimum
import SeedCore.V5.LiePotential.BchAUniform
import SeedCore.V5.LiePotential.BchANeutral
import SeedCore.V5.LiePotential.BchAWitness
import SeedCore.V5.LiePotential.BchAForm
import SeedCore.V5.LiePotential.BchAAction
import SeedCore.V5.LiePotential.BchAInfinitesimal
import SeedCore.V5.LiePotential.BchAProjection
import SeedCore.V5.LiePotential.BchAMoment
import SeedCore.V5.LiePotential.BchAFirstClass
import SeedCore.V5.LiePotential.BchANormalizer
import SeedCore.V5.LiePotential.BchAReflection
import SeedCore.V5.LiePotential.BchAOrientation
import SeedCore.V5.LiePotential.BchAAffine
import SeedCore.V5.LiePotential.BchAWeyl
import SeedCore.V5.LiePotential.BchASignedState
import SeedCore.V5.LiePotential.BchACanonical
import SeedCore.V5.LiePotential.BchARecords
import SeedCore.V5.LiePotential.BchAContinuity
import SeedCore.V5.LiePotential.BchAOrthogonal
import SeedCore.V5.LiePotential.BchAOrthogonalEdges
import SeedCore.V5.LiePotential.BchAOrthogonalSteps
import SeedCore.V5.LiePotential.BchAOrthogonalGrid
import SeedCore.V5.LiePotential.BchAOrthogonalTotal
import SeedCore.V5.LiePotential.BchAOrthogonalSharp
import SeedCore.V5.LiePotential.BchAOrthogonalPath
import SeedCore.V5.LiePotential.BchAOrthogonalRange
import SeedCore.V5.LiePotential.BchAOrthogonalMatter
import SeedCore.V5.LiePotential.BchADisplacement
import SeedCore.V5.LiePotential.BchAProbes
import SeedCore.V5.LiePotential.BchAProbeBounds
import SeedCore.V5.LiePotential.BchAProbeSharp
import SeedCore.V5.LiePotential.BchAProbeLocal
import SeedCore.V5.LiePotential.BchAProbePath
import SeedCore.V5.LiePotential.BchAProbeTangent
import SeedCore.V5.LiePotential.BchARebranch
import SeedCore.V5.LiePotential.BchAUnique
import SeedCore.V5.LiePotential.BchAGroup
import SeedCore.V5.LiePotential.BchAMaximal
import SeedCore.V5.LiePotential.BchAOrbit
import SeedCore.V5.LiePotential.BchATransport
import SeedCore.V5.LiePotential.BchAAbstract
import SeedCore.V5.LiePotential.BchAResults

/-!
# Testy Architektury I(b)

Jawne przykłady na małej kracie, obie konwencje znaku ładunku, przypadki
zdegenerowane i testy granic twierdzeń. Każdy test ma dowód symboliczny.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Tests

open SeedCore.V5.B1Restrict (spike)
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open scoped Topology

abbrev cube : Fin 3 → ℕ := fun _ => 2
abbrev point : Fin 3 → ℕ := fun _ => 1
def strip (a : Fin 3) : ℕ := if a = 0 then 3 else 1

local instance strip_ne (i : Fin 3) : NeZero (strip i) :=
  ⟨by unfold strip; split <;> decide⟩

theorem concrete_bch :
    let A := (Real.pi / 2) • fromSeed north
    let B := (Real.pi / 2) • fromSeed tilt
    link 1 (A+B) ≠ link 1 A * link 1 B := by
  apply bch_failure
  rw [link_axis north_unit, link_axis tilt_unit, one_mul]
  exact rotations_noncommute (by simp) (by simp)

theorem resonant_exception :
    ∃ A B : Color, ¬ Commute A.val B.val ∧ link 1 (A+B) = link 1 A * link 1 B := by
  obtain ⟨hn,ha,hb,hc⟩ := resonant_example
  exact ⟨_,_,hn,by rw [hc,ha,hb,Matrix.one_mul]⟩

/-- Przypadek q = −1 ma dokładnie znak eksponenty z zadania dla ładunku 1. -/
theorem negative_convention (A : Color) :
    link (-1) A = NormedSpace.exp ((-Complex.I) • A.val) := by
  simp [link]

theorem cube_flat_positive :
    let g : Gauge cube := plateGauge 0 1 (Real.pi / 4)
    (∃ B, Lifts (-1) g 0 B) ∧
    ∀ B, Lifts (-1) g 0 B →
      (∀ i j x, plaquette (project (-1) B) i j x = 1) ∧
      curl B 0 1 0 ≠ 0 ∧ 0 < energy B :=
  pure_gauge_gap (by decide) (by decide) (by decide) (by positivity)
    (by linarith [Real.pi_pos]) (by norm_num)

theorem cube_uniform {B : Potential cube} (hl : Lifts 1 (plateGauge 0 1 (Real.pi / 4)) 0 B) :
    18 * Real.pi ^ 2 / 625 ≤ energy B := by
  have he := uniform_gap (by decide) (by decide) (by decide) (by positivity)
    (by linarith [Real.pi_pos]) hl
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,one_pow,one_mul] at he
  linarith

theorem cube_layered {B : Potential cube} (hl : Lifts 1 (plateGauge 0 1 (Real.pi / 4)) 0 B) :
    144 * Real.pi ^ 2 / 625 ≤ energy B := by
  have he := layered_gap (c := 2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by positivity) (by linarith [Real.pi_pos]) hl
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,one_pow,one_mul] at he
  norm_num [cube] at he
  linarith

theorem cube_small (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ Metric.ball (identityGauge cube) ε,
      (∃ B ∈ Metric.ball (0 : Potential cube) ε, Lifts 1 g 0 B) ∧
        ∀ B, Lifts 1 g 0 B → (∀ i j x, plaquette (project 1 B) i j x = 1) ∧ 0 < energy B :=
  local_gap (a := 0) (b := 1) (by decide) (by decide) (by decide) one_ne_zero
    (Metric.ball_mem_nhds _ hε) (Metric.ball_mem_nhds _ hε)

theorem cube_full (c : Couplings) (Φ : Scalar cube) (Ψ : DoubletField cube)
    (r : Mom cube) {B : Potential cube} (hB : Lifts 1 (plateGauge 0 1 (Real.pi / 4)) 0 B) :
    144 * Real.pi ^ 2 / 625 ≤ total 1 c B (moveHiggs (plateGauge 0 1 (Real.pi / 4)) Φ)
      (moveSpin (plateGauge 0 1 (Real.pi / 4)) Ψ) r - total 1 c 0 Φ Ψ 0 := by
  rw [total_change hB,energy_zero,sub_zero,kinetic,kinetic,map_zero,zero_div,sub_zero]
  exact (cube_layered hB).trans
    (le_add_of_nonneg_right (div_nonneg (metric_nonneg r) (by norm_num)))

theorem vacuum_law {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (U : Links n) (X : Scalar n) :
    GaussLaw ((U,X,0),0) := by
  intro x
  simp [gauss,covDivE,bracket,vacuum_charge]

theorem move_vacuum {n : Fin 3 → ℕ} (g : Gauge n) : moveSpin g 0 = 0 := by
  funext x
  exact map_zero (isoTensor (g.val x))

/-- Również po stronie zwartych łączy oba stany spełniają cały
trójskładowy więz z 36A. Nie jest to definicja nowego więzu na pokryciu. -/
theorem cube_compact_gauss_gap (c : Couplings) (Φ : Scalar cube)
    {B : Potential cube} (hB : Lifts 1 (plateGauge 0 1 (Real.pi / 4)) 0 B) :
    GaussLaw ((project 1 (0 : Potential cube),Φ,0),0) ∧
      GaussLaw ((project 1 B,moveHiggs (plateGauge 0 1 (Real.pi / 4)) Φ,0),0) ∧
      144 * Real.pi ^ 2 / 625 ≤ total 1 c B (moveHiggs (plateGauge 0 1 (Real.pi / 4)) Φ)
        0 0 - total 1 c 0 Φ 0 0 := by
  refine ⟨vacuum_law _ _,vacuum_law _ _,?_⟩
  have hh := cube_full c Φ 0 0 hB
  rw [move_vacuum] at hh
  exact hh

theorem endpoint_minus :
    ¬ ∃ F : Color → Color, Continuous F ∧ ∀ A, link 1 (F A) = -link 1 A := by
  intro h
  apply one_ne_minus
  apply (endpoint_lift_iff 1 (by simp [IsSU2Mat] : IsSU2Mat (1 : Mat2)) minus_one_su2).mp
  simpa using h

theorem cube_no_abstract_action :
    ¬ ∀ g : Gauge cube, ∃ F : Potential cube → Potential cube, Function.Injective F ∧
      ∀ A, Lifts 1 g A (F A) := no_action_on_potentials one_ne_zero (b := 0) (by decide)

theorem axis_large_flux (h : Sites cube → ℝ) :
    let A := spike 0 (0 : Sites cube) (8 * Real.pi)
    let B := axialField tilt (gaugeLinks h A)
    Lifts 1 (axialGauge tilt_unit 1 h) (axialField tilt A) B ∧
    energy B = energy (axialField tilt A) ∧
    curl B 0 1 0 = (8 * Real.pi) • fromSeed tilt ∧
    2 * Real.pi < |flux (gaugeLinks h A) 0 1 0| := by
  intro A B
  obtain ⟨hl,_,he⟩ := axial_symmetry tilt_unit 1 h A
  refine ⟨hl,he,arbitrary_flux tilt (by decide) (by decide) _ _,?_⟩
  rw [SeedCore.L4_DiracWilsonConservation.flux_gauge_invariant]
  unfold A
  rw [SeedCore.V5.B1Restrict.spike_flux (by decide) (by decide), abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

theorem same_links_different_data :
    let A := spike 0 (0 : Sites cube) (8 * Real.pi)
    (recordAxis north 1 A).val.1 = (recordAxis north 1 (0 : LinkArray cube)).val.1 ∧
      recordAxis north 1 A ≠ recordAxis north 1 (0 : LinkArray cube) := by
  intro A
  constructor
  · simp only [recordAxis,project_axis north_unit]
    exact SeedCore.V5.B1Restrict.spike_invisible north_unit (k := 4) (by push_cast; ring) _ _
  · intro he
    have hh : flux A 0 1 0 = flux (0 : LinkArray cube) 0 1 0 :=
      congrArg (fun p : AxisData cube north 1 => p.val.2 0 1 0) he
    unfold A at hh
    rw [SeedCore.V5.B1Restrict.spike_flux (by decide) (by decide)] at hh
    have hz : flux (0 : LinkArray cube) 0 1 0 = 0 := by
      simp [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux]
    exact (by positivity : 0 < 8 * Real.pi).ne' (hh.trans hz)

theorem compact_axis_action (g k : Sites cube → Circle) (A : LinkArray cube) :
    let p := recordAxis tilt 1 A
    turnData tilt_unit one_ne_zero (g*k) p =
      turnData tilt_unit one_ne_zero g (turnData tilt_unit one_ne_zero k p) ∧
    dataEnergy (turnData tilt_unit one_ne_zero (g*k) p) = energy (axialField tilt A) :=
  ⟨turnData_mul _ _ _ _ _, (data_invariance _ _ _ _).2.trans (dataEnergy_axis tilt_unit _ _)⟩

theorem raw_group_law (g k : Sites cube → Circle) (A : LinkArray cube) :
    rawTurn (q := 1) one_ne_zero (g*k) A = rawTurn (q := 1) one_ne_zero g (rawTurn (q := 1) one_ne_zero k A) ∧
    energy (axialField tilt (rawTurn (q := 1) one_ne_zero (g*k) A)) = energy (axialField tilt A) :=
  ⟨rawTurn_mul _ _ _ _,(rawTurn_spec tilt_unit _ _ _).2.2⟩

theorem raw_sign_involution :
    let F := rawTurn (n := cube) (q := 1) one_ne_zero (signPhase 0)
    Function.Involutive F ∧ ¬ Continuous F := by
  intro F
  refine ⟨?_,rawTurn_discontinuous one_ne_zero (by decide)⟩
  intro A
  unfold F
  rw [← rawTurn_mul,signPhase_sq,rawTurn_one]

theorem axis_winding (A : LinkArray cube) :
    axialGauge (n := cube) north_unit 1 (winding 0 1 (2 * Real.pi)) =
      axialGauge north_unit 1 (winding 0 1 0) ∧
    gaugeLinks (winding 0 1 (2 * Real.pi)) A ≠ A :=
  ⟨winding_closed north_unit one_ne_zero 0,winding_open one_ne_zero (by decide) A⟩

theorem axis_gauss_zero_background (h : Sites cube → ℝ) (A E : LinkArray cube)
    (Ψ : DoubletField cube) :
    jrGauss tilt 1 0 (moveSpin (axialGauge tilt_unit 1 h) Ψ,gaugeLinks h A,E) =
      jrGauss tilt 1 0 (Ψ,A,E) :=
  SeedCore.V5.BchA.gauss_gauge tilt_unit 1 h 0 A E Ψ

theorem axis_higgs_charge (h : Sites cube → ℝ) (A E : LinkArray cube)
    (Φ P : Scalar cube) (Ψ : DoubletField cube) :
    let g := axialGauge north_unit (-1) h
    axialGauss north (-1) 0 (moveHiggs g Φ) (moveHiggs g P) (moveSpin g Ψ) (gaugeLinks h A) E =
      axialGauss north (-1) 0 Φ P Ψ A E :=
  axialGauss_gauge north_unit (-1) h 0 Φ P Ψ A E

theorem cube_large_slope (c : Couplings) (Φ : Scalar cube) (Ψ : DoubletField cube)
    (p : Mom cube) :
    let A := spike 0 (0 : Sites cube) (8 * Real.pi)
    HasDerivAt (fun t => total 1 c (axialField north (A + spike 0 0 t)) Φ Ψ p)
      (axisForce north 1 c A Φ Ψ 0 0) 0 :=
  axis_electric_slope north_unit 1 c _ Φ Ψ p 0 0

theorem strip_thin : Thin strip := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem strip_distinction :
    (∀ g : Gauge strip, ∃ B, Lifts 1 g 0 B ∧ energy B = 0) ∧
    ¬ ∀ (g : Gauge strip) (A : Potential strip), ∃ B, Lifts 1 g A B ∧ energy B = energy A := by
  refine ⟨(pure_lift_iff one_ne_zero).mpr strip_thin,?_⟩
  intro h
  have he := (energy_lift_iff 1).mp h 0
  exact (by decide : strip 0 ≠ 1) he

theorem central_wall (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    CentralJumps (n := n) (wall 0 minus_one_su2) := by
  intro i x
  simp only [jump,wall]
  split_ifs <;> simp

theorem strip_sign :
    let g : Gauge strip := wall 0 minus_one_su2
    Preserves 1 g ∧ ¬ ∃ F : Potential strip → Potential strip,
      Continuous F ∧ ∀ A, Lifts 1 g A (F A) := by
  intro g
  refine ⟨thin_suffices one_ne_zero strip_thin (central_wall _),?_⟩
  intro h
  have he := (continuous_lift_iff 1 g).mp h (after 0 0)
  have hc := coord_ne (n := strip) (a := 0) (by decide)
  apply one_ne_minus
  simpa [g,wall,hc] using he.symm

theorem cube_sign :
    let g : Gauge cube := wall 0 minus_one_su2
    let A : Potential cube := signTest 1 0 1 0
    energy A = 0 ∧ (∃ B, Lifts 1 g A B) ∧ ∀ B, Lifts 1 g A B → 0 < energy B := by
  intro g A
  refine ⟨gradient_zero _,lift_exists one_ne_zero _ _,fun _ h => ?_⟩
  apply central_flip_gap one_ne_zero (central_wall cube) (a := 0) (b := 1)
    (by decide) (by decide) (by decide) _ h
  simp [jump,wall,coord_ne (n := cube) (a := 0) (by decide)]

/-- Nawet przy dowolnej zamianie pędów na sześcianie każdy gwarantowany
brak wzrostu energii przy zerowych pędach wymaga stałych ram. -/
theorem cube_hamiltonian_iff (c : Couplings) (g : Gauge cube) (Φ : Scalar cube)
    (Ψ : DoubletField cube) :
    (∀ A, ∃ B r, Lifts (-1) g A B ∧
      total (-1) c B (moveHiggs g Φ) (moveSpin g Ψ) r ≤ total (-1) c A Φ Ψ 0) ↔
      ∀ x, g.val x = g.val 0 := by
  rw [total_nonincrease_iff]
  exact preserves_two_axes (a := 0) (b := 1) (by norm_num) (by decide)
    (by decide) (by decide) g

theorem cube_any_nonconstant (g : Gauge cube) (h : ¬ ∀ x, g.val x = g.val 0) :
    ∃ (f : Sites cube → Color) (k m : Gauge cube) (d : ℝ), 0 < d ∧
      ∀ q : ℝ, q ≠ 0 → let A := gradient (q⁻¹ • f)
        energy A = 0 ∧ Lifts q k 0 A ∧ (∃ B, Lifts q g A B) ∧
        ∀ B, Lifts q g A B → Lifts q m 0 B ∧ d ≤ q^2 * energy B := by
  obtain ⟨f,k,m,d,hd,_,hf⟩ := uniform_full_flat (a := 0) (b := 1)
    (by decide) (by decide) (by decide) h
  refine ⟨f,k,m,d,hd,?_⟩
  intro q hq A
  obtain ⟨he,hk,hex,hgap⟩ := hf q hq
  exact ⟨he,hk,hex,fun B hB => ⟨(hgap B hB).1,(hgap B hB).2.1⟩⟩

theorem zero_charge_wall : ¬ Preserves 0 (wall (n := cube) 0 minus_one_su2) := by
  intro h
  have he := neutral_constant h.keepsZero (after 0 0)
  apply one_ne_minus
  simpa [wall,coord_ne (n := cube) (a := 0) (by decide)] using he.symm

def sheet (i : Fin 3) : ℕ := if i = 2 then 1 else 2

local instance sheet_ne (i : Fin 3) : NeZero (sheet i) :=
  ⟨by unfold sheet; split <;> decide⟩

def checker : Gauge sheet :=
  ⟨fun x => if (x 0 = 0 ↔ x 1 = 0) then 1 else -1, by
    intro x
    dsimp only
    split
    · simp [IsSU2Mat]
    · exact minus_one_su2⟩

theorem checker_central : CentralJumps checker := by
  intro i x
  simp only [jump,checker]
  split_ifs <;> simp

theorem checker_jump : jump checker 0 0 = -1 := by
  have he : after 0 (0 : Sites sheet) 1 = 0 := by simp [after]
  have hn := coord_ne (n := sheet) (a := 0) (by decide)
  have hc : checker.val (after 0 0) = -1 := by
    change (if (after 0 (0 : Sites sheet) 0 = 0 ↔ after 0 (0 : Sites sheet) 1 = 0)
      then (1:Mat2) else -1) = _
    exact ite_eq_right (fun h => hn (h.mpr he))
  have hz : checker.val 0 = 1 := by
    change (if ((0 : Sites sheet) 0 = 0 ↔ (0 : Sites sheet) 1 = 0) then (1:Mat2) else -1) = _
    exact ite_eq_left ⟨fun _ => rfl,fun _ => rfl⟩
  rw [jump,hc,hz,conjTranspose_neg,conjTranspose_one,Matrix.one_mul]

/-- Znaki zmieniają się na wszystkich czterech bokach. Oba końce
mają wszystkie zwarte plakietki jednostkowe, przy każdym q ≠ 0. -/
theorem checker_gap (q : ℝ) (hq : q ≠ 0) :
    let A : Potential sheet := gradient (Mirror.labels q 0 1 0)
    energy A = 0 ∧ (∀ i j x, plaquette (project q A) i j x = 1) ∧
      (∃ B, Lifts q checker A B) ∧ ∀ B, Lifts q checker A B →
        (∀ i j x, plaquette (project q B) i j x = 1) ∧ Real.pi^2/18 ≤ q^2 * energy B := by
  intro A
  obtain ⟨k,hk⟩ := Mirror.pure_projection (n := sheet) (a := 0) (b := 1) hq (by decide) 0
  refine ⟨gradient_zero _,lift_pure_plaquette hk,lift_exists hq _ _,?_⟩
  intro B hB
  obtain ⟨m,hm⟩ := pure_after hk hB
  exact ⟨lift_pure_plaquette hm,Mirror.signed_flat_bound hq checker_central
    (a := 0) (b := 1) (by decide) (by decide) (by decide) checker_jump hB⟩

theorem strip_every_flat (g : Gauge strip) : FlatTest 1 g :=
  flat_thin one_ne_zero strip_thin g

theorem radial_agreement (c : Couplings) (A E : LinkArray cube) (f : Sites cube → ℝ)
    (P : Scalar cube) (Ψ : DoubletField cube) :
    let Φ : Scalar cube := fun x => f x • fromSeed tilt
    axialGauss tilt 1 0 Φ P Ψ A E = jrGauss tilt 1 0 (Ψ,A,E) ∧
      axisForce tilt 1 c A Φ Ψ = magnetic A -
        SeedCore.L5_JRCurrent.jrChargeCurrent tilt c.r 1 (project 1 (axialField tilt A)) Ψ := by
  intro Φ
  have hs (x : Sites cube) : Commute (blochHiggs tilt) (Φ x).val :=
    (Commute.refl (blochHiggs tilt)).smul_right (f x)
  exact ⟨gauss_radial _ _ _ _ _ _ _ _ hs,axisForce_radial tilt_unit _ _ _ _ _ hs⟩

theorem cube_neutral_iff (g : Gauge cube) (c : Couplings) (Φ : Scalar cube) :
    (∀ A Ψ, energy A = 0 → NeutralCurrent 1 A Ψ → ∃ B r, Lifts 1 g A B ∧
      total 1 c B (moveHiggs g Φ) (moveSpin g Ψ) r ≤ total 1 c A Φ Ψ 0) ↔
      ∀ x, g.val x = g.val 0 :=
  constrained_iff (a := 0) (b := 1) one_ne_zero (by decide) (by decide) (by decide) _ _ _

theorem cube_neutral_plate {B : Potential cube}
    (hB : Lifts 1 (plateGauge 0 1 (Real.pi / 4)) 0 B) :
    let Ψ := population (identityGauge cube)
    let g : Gauge cube := plateGauge 0 1 (Real.pi / 4)
    NeutralCurrent 1 0 Ψ ∧ NeutralCurrent 1 B (moveSpin g Ψ) ∧
      ∀ (c : Couplings) (Φ : Scalar cube) (r : Mom cube),
        144 * Real.pi ^ 2 / 625 ≤ total 1 c B (moveHiggs g Φ) (moveSpin g Ψ) r -
          total 1 c 0 Φ Ψ 0 := by
  intro Ψ g
  obtain ⟨h₁,h₂,he⟩ := neutral_layered (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by positivity)
    (by linarith [Real.pi_pos]) hB
  refine ⟨h₁,h₂,?_⟩
  intro c Φ r
  have hh := he c Φ r
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring,Real.sin_pi_div_two,one_pow,one_mul] at hh
  norm_num [cube] at hh
  unfold g Ψ
  linarith

theorem cube_symplectic (z Y Z : Axis.State cube) (h : Sites cube → ℝ) (c : Couplings) :
    let g := axialGauge tilt_unit (-1) h
    Axis.form (Axis.push g Y) (Axis.push g Z) = Axis.form Y Z ∧
      Axis.hamiltonian tilt (-1) c (Axis.act tilt_unit (-1) h z) = Axis.hamiltonian tilt (-1) c z ∧
      Axis.constraint tilt (-1) 0 (Axis.act tilt_unit (-1) h z) = Axis.constraint tilt (-1) 0 z :=
  ⟨Axis.form_preserved _ _ _,Axis.act_energy _ _ _ _ _,Axis.act_constraint _ _ _ _ _⟩

theorem cube_moment (z Y : Axis.State cube) (h : Sites cube → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ x, h x * Axis.constraint tilt (-1) 0 (z + t • Y) x)
      (Axis.form (Axis.generator tilt (-1) h z) Y) 0 := by
  simpa only [zero_smul,add_zero] using Axis.moment_rate tilt (-1) h 0
    (SeedCore.V5.B1Restrict.affine_derivative z Y 0)

theorem cube_noether (z : ℝ → Axis.State cube) (c : Couplings)
    (hh : ∀ t, ∃ Z, HasDerivAt z Z t ∧ Axis.HamiltonAt (Axis.hamiltonian tilt (-1) c) (z t) Z)
    (hg : Axis.constraint tilt (-1) 0 (z 0) = 0) (t : ℝ) :
    Axis.constraint tilt (-1) 0 (z t) = 0 :=
  (Axis.noether_conserved tilt_unit (-1) c 0 hh t 0).trans hg

theorem cube_first_class (z : Axis.State cube) (h k : Sites cube → ℝ) :
    Axis.HamiltonAt (Axis.moment tilt (-1) h 0) z (Axis.generator tilt (-1) h z) ∧
      Axis.form (Axis.generator tilt (-1) h z) (Axis.generator tilt (-1) k z) = 0 :=
  ⟨Axis.moment_hamiltonian _ _ _ _ _,Axis.first_class tilt_unit _ _ _ _⟩

/-- Nawet dla cechowania stałego zachowanie energii i zachowanie
strumienia ze zwrotem to dwa różne wymagania na ustalonej osi. -/
theorem sheet_weyl :
    let g : Gauge sheet := weylGauge tilt_unit
    (∀ A : LinkArray sheet, Lifts (-1) g (axialField tilt A) (axialField tilt (-A)) ∧
      energy (axialField tilt (-A)) = energy (axialField tilt A)) ∧
    ¬ ∀ A : LinkArray sheet, ∃ B, Lifts (-1) g (axialField tilt A) (axialField tilt B) ∧
      flux B = flux A := by
  intro g
  refine ⟨fun A => ?_,weyl_changes_flux tilt_unit (by norm_num) (b := 1) (by decide)⟩
  have he := weyl_lift tilt_unit (-1) A
  exact ⟨he.1,he.2.2⟩

theorem cube_axis_classes (g : Gauge cube) :
    ((∀ A : LinkArray cube, ∃ B, Lifts 1 g (axialField north A) (axialField north B) ∧
      energy (axialField north B) = energy (axialField north A)) ↔
      ∃ s : ℝ, s^2 = 1 ∧ AxisSign north g s) ∧
    ((∀ A : LinkArray cube, ∃ B, Lifts 1 g (axialField north A) (axialField north B) ∧
      flux B = flux A) ↔ ∃ h, axialGauge north_unit 1 h = g) :=
  ⟨normalizer_iff north_unit one_ne_zero g,
    oriented_iff north_unit one_ne_zero (b := 0) (by decide) g⟩

theorem strip_continuous (g : Gauge strip) (F : LinkArray strip → LinkArray strip)
    (hc : Continuous F)
    (hl : ∀ A, Lifts 1 g (axialField tilt A) (axialField tilt (F A)))
    (hf : flux (F 0) = 0) :
    ∃ s : ℝ, s^2 = 1 ∧ ∀ A, F A = s • A + F 0 ∧ flux (F A) = s • flux A := by
  obtain ⟨s,hs,_,he,hflu,_⟩ := continuous_normalizer tilt_unit one_ne_zero hc hl
  exact ⟨s,hs,fun A => ⟨he A,by rw [hflu,hf,add_zero]⟩⟩

theorem cube_reflected_constraint (z : Axis.State cube) (h : Sites cube → ℝ) :
    Axis.constraint tilt (-1) 0 (Axis.signedAct (weylGauge tilt_unit) (-1) h z) =
      -Axis.constraint tilt (-1) 0 z := by
  simpa only [neg_one_smul ℝ,neg_zero] using
    Axis.signed_constraint (by norm_num) (weyl_sign tilt_unit) (-1) h 0 z

theorem cube_equivariance (c : Couplings) (z Z : Axis.State cube) (h : Sites cube → ℝ) :
    Axis.HamiltonAt (Axis.hamiltonian tilt (-1) c) (Axis.act tilt_unit (-1) h z)
      (Axis.push (axialGauge tilt_unit (-1) h) Z) ↔
      Axis.HamiltonAt (Axis.hamiltonian tilt (-1) c) z Z :=
  Axis.hamilton_iff tilt_unit (-1) h c z Z

theorem cube_record_product (g k : Sites cube → Circle) (p : Axis.Records cube tilt 1)
    (c : Couplings) (b : Sites cube → ℝ) :
    Axis.turn tilt_unit one_ne_zero (g*k) p =
      Axis.turn tilt_unit one_ne_zero g (Axis.turn tilt_unit one_ne_zero k p) ∧
    (Axis.turn tilt_unit one_ne_zero (g*k) p).1.1.val.2 = p.1.1.val.2 ∧
    Axis.recordedEnergy c (Axis.turn tilt_unit one_ne_zero (g*k) p) = Axis.recordedEnergy c p ∧
    Axis.recordedConstraint b (Axis.turn tilt_unit one_ne_zero (g*k) p) =
      Axis.recordedConstraint b p :=
  ⟨Axis.turn_product _ _ _ _ _,Axis.record_invariance _ _ _ _ _ _⟩

theorem cube_record_real (h : Sites cube → ℝ) (z : Axis.State cube) :
    Axis.turn tilt_unit one_ne_zero (phase 1 h) (Axis.observed tilt 1 z) =
      Axis.observed tilt 1 (Axis.act tilt_unit 1 h z) :=
  Axis.turn_observed _ _ _ _

theorem cube_cost : Orthogonal.minimumCost cube = 3 * Real.pi^2 := by
  norm_num [Orthogonal.minimumCost,cube]
  ring

/-- Zmieniamy wyłącznie logarytmy tych samych łączy.
Żaden wybór nie przywróci energii wyjściowej równej zero. -/
theorem cube_orthogonal_spectrum (q : ℝ) (hq : q ≠ 0) :
    {r : ℝ | ∃ P : Potential cube, Lifts q (Orthogonal.frames cube) 0 P ∧ q^2 * energy P = r} =
      Set.Ici (3 * Real.pi^2) := by
  rw [Orthogonal.spectrum (by decide) (by decide) hq,cube_cost]

theorem sheet_exact_min :
    let P := Orthogonal.minimizer sheet (-1)
    Lifts (-1) (Orthogonal.frames sheet) 0 P ∧
      (∀ i j x, plaquette (project (-1) P) i j x = 1) ∧ energy P = 3 * Real.pi^2 / 2 := by
  intro P
  have hh : Lifts (-1) (Orthogonal.frames sheet) 0 P := Orthogonal.minimizer_lifts (by norm_num)
  refine ⟨hh,lift_pure_plaquette hh,?_⟩
  have h := Orthogonal.minimizer_cost (n := sheet) (q := -1) (by decide) (by decide) (by norm_num)
  norm_num [Orthogonal.minimumCost,sheet] at h
  exact h

theorem cube_orthogonal_many :
    ∃ F : ℝ → Potential cube, Function.Injective F ∧
      ∀ a, Lifts 1 (Orthogonal.frames cube) 0 (F a) ∧ energy (F a) = 3 * Real.pi^2 := by
  obtain ⟨F,hi,hF⟩ := Orthogonal.family (by decide) (by decide) one_ne_zero cube_cost.le
  exact ⟨F,hi,fun a => ⟨(hF a).1,by simpa only [one_pow,one_mul] using (hF a).2⟩⟩

theorem cube_orthogonal_total {P : Potential cube} (hl : Lifts 1 (Orthogonal.frames cube) 0 P)
    (c : Couplings) (Φ : Scalar cube) (Ψ : DoubletField cube) (r : Mom cube) :
    let g := Orthogonal.frames cube
    let δ := total 1 c P (moveHiggs g Φ) (moveSpin g Ψ) r - total 1 c 0 Φ Ψ 0
    3 * Real.pi^2 ≤ δ ∧
      (δ = 3 * Real.pi^2 ↔ curl P = curl (Orthogonal.minimizer cube 1) ∧ r = 0) := by
  have h := Orthogonal.total_sharp (by decide) (by decide) one_ne_zero hl c Φ Ψ r
  simpa only [cube_cost,one_pow,one_mul] using h

/-- Ściśle powyżej minimum, z tym samym niezerowym dubletem
i zerowym więzem w obu zwartych rzutach. -/
theorem cube_orthogonal_four :
    let g := Orthogonal.frames cube
    let Ψ := population (identityGauge cube)
    NeutralCurrent 1 0 Ψ ∧ ∃ P : Potential cube, Lifts 1 g 0 P ∧
      NeutralCurrent 1 P (moveSpin g Ψ) ∧ energy P = 4 * Real.pi^2 := by
  have hr : Orthogonal.minimumCost cube ≤ 4 * Real.pi^2 := by
    rw [cube_cost]
    linarith [sq_nonneg Real.pi]
  obtain ⟨hn,F,_,hF⟩ :=
    (Orthogonal.full_spectrum (n := cube) (by decide) (by decide) one_ne_zero _).mp hr
  obtain ⟨hL,_,hN,hE,_⟩ := hF 0
  exact ⟨hn,F 0,hL,hN,by simpa only [one_pow,one_mul] using hE⟩

open Displacement (probe TangentAt shiftSq)
open Mirror (X Y X_spec Y_spec)
open Filter

theorem cube_probes (q : ℝ) (hq : q ≠ 0) :
    ∀ u ∈ ({X,Y} : Set SeedPair), energy (probe cube q u) = 0 ∧
      ∀ i x, link q (probe cube q u i x) = 1 ∧
        q^2 * lengthSq (probe cube q u i x) ≤ 16 * Real.pi^2 := by
  intro u h
  have hu : normSq u = 1 := by
    rcases (show u = X ∨ u = Y from h) with rfl | rfl
    · exact X_spec.1
    · exact Y_spec.1
  exact ⟨Displacement.probe_zero _ _ _,fun i x =>
    ⟨Displacement.probe_link hu hq i x,Displacement.probe_bound hu hq i x⟩⟩

theorem strip_displacement (g : Gauge strip) (hg : ¬ ∀ x, g.val x = g.val 0)
    {A B : Potential strip} (ha : Lifts 1 g (probe strip 1 X) A)
    (hb : Lifts 1 g (probe strip 1 Y) B) :
    ∃ i x, Real.pi^2 ≤ shiftSq 1 X A i x ∨ Real.pi^2 ≤ shiftSq 1 Y B i x :=
  Displacement.pair_gap one_ne_zero hg ha hb

theorem checker_exact_shift (q : ℝ) (hq : q ≠ 0) :
    let A := Displacement.adjusted checker q X
    let B := Displacement.adjusted checker q Y
    Lifts q checker (probe sheet q X) A ∧ Lifts q checker (probe sheet q Y) B ∧
    energy A = 0 ∧ energy B = 0 ∧
      shiftSq q X A 0 0 = Real.pi^2 ∧ shiftSq q Y B 0 0 = Real.pi^2 :=
  ⟨Displacement.adjusted_lifts X_spec.1 hq checker_central,
    Displacement.adjusted_lifts Y_spec.1 hq checker_central,gradient_zero _,gradient_zero _,
    Displacement.adjusted_eq X_spec.1 hq checker_central checker_jump,
    Displacement.adjusted_eq Y_spec.1 hq checker_central checker_jump⟩

def rowGenerator (x : Sites sheet) : Color := if x 0 = 0 then fromSeed X else 0

theorem row_difference :
    rowGenerator 0 - rowGenerator (after 0 0) = fromSeed X := by
  simp [rowGenerator,coord_ne (n := sheet) (a := 0) (by decide)]

theorem row_generator_ne : ¬ ∀ x, rowGenerator x = rowGenerator 0 := by
  intro h
  have he := row_difference
  rw [h (after 0 0),sub_self] at he
  have hx := Displacement.axis_unit X_spec.1
  rw [← he] at hx
  simp [trPair] at hx

/-- Sam warunek na pochodną rzutowanych łączy już zawodzi.
Cechowanie jest lokalnym obrotem wokół X, a test leży na osi Y. -/
theorem sheet_transverse_tangent {q : ℝ} (hq : q ≠ 0) :
    ¬ TangentAt q rowGenerator (probe sheet q Y) := by
  intro h
  have he := Displacement.tangent_probe Y_spec.1 hq h 0 0
  rw [row_difference] at he
  have hz := Displacement.common_axis (Commute.refl _) he
  have hx := Displacement.axis_unit X_spec.1
  rw [hz] at hx
  simp [trPair] at hx

theorem sheet_neutral_tangent : ¬ ∀ A, TangentAt 0 rowGenerator A :=
  fun h => row_generator_ne ((Displacement.tangent_iff 0 rowGenerator).mp h)

theorem sheet_local_path :
    ¬ ∃ P Q : ℝ → Potential sheet, Tendsto P (𝓝 0) (𝓝 (probe sheet 1 X)) ∧
      Tendsto Q (𝓝 0) (𝓝 (probe sheet 1 Y)) ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      Lifts 1 (Displacement.expFrame rowGenerator t) (probe sheet 1 X) (P t) ∧
      Lifts 1 (Displacement.expFrame rowGenerator t) (probe sheet 1 Y) (Q t) :=
  fun h => row_generator_ne ((Displacement.two_generator_iff one_ne_zero rowGenerator).mp h)

theorem cube_global_tangent (q : ℝ) (Z : Color) (A : Potential cube) :
    TangentAt q (fun _ => Z) A := Displacement.tangent_rotation (fun _ => rfl) q A

theorem cube_unique_rotation {F : Potential cube → Potential cube}
    (hc : Continuous F) (hl : ∀ A, Lifts (-1) (weylGauge tilt_unit) A (F A)) :
    F = Displacement.rotate (weylGauge tilt_unit) :=
  (ContinuousLift.lattice (by norm_num) hc hl).2

/-- Przy zerowym ładunku projekcja nie odróżnia ciągłych
podniesień jedynki, w tym identyczności i funkcji zerowej. -/
theorem cube_neutral_many :
    ¬ ∃! F : Potential cube → Potential cube,
      Continuous F ∧ ∀ A, Lifts 0 (identityGauge cube) A (F A) := by
  intro h
  have hh (A B : Potential cube) : Lifts 0 (identityGauge cube) A B := by
    funext i x
    simp [project,link_neutral,nonAbelianGaugeTransform,identityGauge]
  have he : (fun A : Potential cube => A) = (fun _ => 0) :=
    h.unique ⟨continuous_id,fun A => hh A A⟩ ⟨continuous_const,fun A => hh A 0⟩
  have hz : fromSeed X = 0 := congrFun (congrFun (congrFun he (fun _ _ => fromSeed X)) 0) 0
  have hx := Displacement.axis_unit X_spec.1
  rw [hz] at hx
  simp [trPair] at hx

theorem strip_abstract_signs :
    AbstractLift.HasAction 1 {g : Gauge strip | CentralJumps g} energy ∧
      ¬ ContinuousLift.Accepts 1 {g : Gauge strip | CentralJumps g} :=
  AbstractLift.thin_contrast one_ne_zero strip_thin (b := 0) (by decide)

theorem cube_abstract_signs :
    AbstractLift.HasAction 1 {g : Gauge cube | CentralJumps g} (fun _ => 0) ∧
      ¬ AbstractLift.HasAction 1 {g : Gauge cube | CentralJumps g} energy := by
  refine ⟨AbstractLift.signed_action cube one_ne_zero,?_⟩
  intro ha
  have hs := AbstractLift.laws_of_contains (ContinuousLift.signed_subgroup cube)
  have he := (AbstractLift.magnetic_iff hs 1).mp ha _ (central_wall cube)
  rcases he with h | ⟨_,ht,_⟩
  · have hh := h (after 0 0)
    apply one_ne_minus
    simpa [wall,coord_ne (n := cube) (a := 0) (by decide)] using hh.symm
  · exact (by decide : (0 : Fin 3) ≠ 1) (ht 0 1 (by decide) (by decide))

theorem point_full_group (q : ℝ) :
    ContinuousLift.Accepts q (Set.univ : Set (Gauge point)) := by
  have he : (Set.univ : Set (Gauge point)) = ContinuousLift.globalSet point := by
    ext g
    exact ⟨fun _ x => congrArg g.val (single_site (fun _ => rfl) x),fun _ => Set.mem_univ _⟩
  rw [he]
  exact ContinuousLift.global_action _ _

theorem strip_weak_test (g : Gauge strip) : NearFlat 1 g ∧ ¬ UniformWitness g :=
  ⟨(near_flat_iff 1 g).mpr (strip_every_flat g),
    fun h => ((uniform_witness_iff g).mp h).1 strip_thin⟩

/-- Ta sama zmiana ramy na sześcianie zachowuje także duży
strumień na osi, a poza osią ma świadka z dodatnią luką. -/
theorem cube_axis_and_full (z : Axis.State cube) (c : Couplings) :
    let h := winding (n := cube) 0 1 Real.pi
    let g := axialGauge north_unit (-1) h
    let A := spike 0 (0 : Sites cube) (8 * Real.pi)
    Lifts (-1) g (axialField north A) (axialField north (gaugeLinks h A)) ∧
    energy (axialField north (gaugeLinks h A)) = energy (axialField north A) ∧
    curl (axialField north (gaugeLinks h A)) 0 1 0 = (8 * Real.pi) • fromSeed north ∧
    Axis.hamiltonian north (-1) c (Axis.act north_unit (-1) h z) = Axis.hamiltonian north (-1) c z ∧
    Axis.constraint north (-1) 0 (Axis.act north_unit (-1) h z) = Axis.constraint north (-1) 0 z ∧
    UniformWitness g ∧ ¬ NearFlat (-1) g := by
  intro h g A
  have hn : ¬ ∀ x, g.val x = g.val 0 := by
    intro ht
    have hh := ht (after 0 0)
    apply one_ne_minus
    simpa [g,h,axialGauge,SeedCore.L5_HopfEmbedding.residual,winding,hopfRot,
      coord_ne (n := cube) (a := 0) (by decide)] using hh.symm
  obtain ⟨ha,hs,hw⟩ := axial_and_full_gap (a := 0) (b := 1) north_unit (-1) h
    (by decide) (by decide) (by decide) hn
  exact ⟨(ha A).1,(ha A).2.2,arbitrary_flux north (by decide) (by decide) _ _,
    (hs z c 0).1,(hs z c 0).2,hw,hw.not_near (by norm_num)⟩

theorem point_all (q : ℝ) (g : Gauge point) : Preserves q g :=
  (energy_lift_iff q).mpr (fun _ => rfl) g

end Tests

end SeedCore.V5.BchA
