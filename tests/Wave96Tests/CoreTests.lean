import SeedCore.V5.Unification.B1Unification_probe
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Tests

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset SeedCore.V5.Synthesis SeedCore.V5.PullGrid
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

open SeedCore.V5.Polynomial (Passes launch_jets obstruction_low_order)
open SeedCore.V5.Response.Bands (AllTestsFreeze)

def chiralTest : Couplings := ⟨0,0,-2,3,1,by norm_num⟩
theorem test_vacuum : vacuum chiralTest := Or.inr (by norm_num [chiralTest])
theorem test_yukawa : chiralTest.gY ≠ 0 := by norm_num [chiralTest]

theorem strong_yukawa_field (b : Mode) :
    ∃ r, Counterflow.BalancedWave chiralTest b (-3) box_even 0 17 r ∧
      (∀ t, (r t).2.2.1 = 1 ∧ (r t).2.2.2 = 0) ∧
      Outside (-3) (r (pi/4)).2.1.1 ∧
      |(-3) * flux (r (pi/4)).2.1.1 2 0 0| = 51 ∧
      Jet (fun s => moment b ((r s).1.1 0) - 4) 2
        (if b = .scalar then 408 else -408) := by
  obtain ⟨r,h,_⟩ := (initial_data_unification.sector box).balanced_pulse box_even chiralTest b
    (-3) rfl rfl test_vacuum 0 17
  refine ⟨r,h,h.higgs,h.beyond (by norm_num) ?_,?_,?_⟩
  · norm_num
    linarith [Real.pi_lt_four]
  · rw [h.magnetic, show 2 * (pi/4) = pi/2 by ring,Real.sin_pi_div_two]
    norm_num
  · have hh := h.response rfl
    cases b <;> norm_num at hh ⊢ <;> exact hh

theorem three_tests_do_not_freeze (b : Mode) (u : SeedPair) (hu : normSq u = 1) :
    ¬ AllTestsFreeze chiralTest b (-3) u :=
  mt ((initial_data_unification.sector box).yukawa chiralTest b (-3) test_vacuum
    (by norm_num) u hu).mp test_yukawa

theorem late_signal (b : Mode) :
    Law (quartet chiralTest b (-3)) (toWorld launch) ∧ Passes chiralTest b (-3) 4 launch ∧
    ¬ Passes chiralTest b (-3) 5 launch := by
  obtain ⟨h,h₄,h₅,_⟩ := obstruction_low_order chiralTest b (-3) rfl rfl
    test_vacuum test_yukawa (by norm_num)
  exact ⟨h,h₄,h₅⟩

theorem first_jet (b : Mode) :
    ((JetFinite.along (system chiralTest b (-3)))^[5] (Polynomial.momentum 0)) launch = 1728 := by
  rw [(launch_jets chiralTest b (-3) rfl rfl test_vacuum).2 0]
  norm_num [chiralTest,LightU.occupied]

theorem zero_net_signed_moment (b : Mode) :
    ∃ P D : ℝ → DiracField box, (∀ t, Law (quartet chiralTest b 5) (frozen (P t) (D t) 0 0)) ∧
      ∀ t x, moment b (P t x) ≠ 0 ∧ moment b (P t x) = moment b (D t x) ∧
        source chiralTest b (P t x) (D t x) = 0 := by
  obtain ⟨P,D,_,hl,h⟩ := Response.constant_example (n := box) test_vacuum test_yukawa b 5
  exact ⟨P,D,hl,fun t x => (h t x).2.2.2⟩

theorem true_positive (b : Mode) :
    AllTestsFreeze specimen b 2 pole :=
  ((initial_data_unification.sector twoSites).yukawa specimen b 2
    (Or.inr (by norm_num [specimen,PairN.params])) (by norm_num) pole pole_unit).mpr rfl

theorem no_one_flavour (d : Model Unit) (s : World box Unit)
    (hg : Law d s) : currentR d s.1 = 0 :=
  (initial_data_unification.geometry box).charges.no_current d s hg.2

theorem only_uniform (g : Gauge box) :
    Geometry.Invariant chiralTest (-1) g ↔ ∀ x, g.val x = g.val 0 :=
  ((initial_data_unification.geometry box).lie chiralTest (-1)).only_constant
    (by norm_num) 0 2 (by decide) (by decide) (by decide) g

theorem constraint_fails (r : FaceB.Side) :
    ∃ z : ℝ → FaceB.Extended box, z 0 = FaceB.datum 0 ∧ FaceB.Equations r chiralTest z ∧
      GaussLaw (z 0).1 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ), gauss (z t).1 0 ≠ 0 :=
  ((initial_data_unification.geometry box).faces chiralTest r).failure 0

def oneSpin (b : Mode) : Model Unit := ⟨chiralTest,b,fun _ => -3,fun _ => 1,1,by norm_num⟩

theorem internal_freedom_is_insufficient (b : Mode) :
    (∃ T : Sites box → ChargeC.Internal,
      ChargeC.PointwiseCommutant (massOp b) 0 0 (-2) T ∧
        (∀ z, ChargeC.HermitianCharge (T z)) ∧ ¬ ChargeC.GlobalScalar T) ∧
    (∀ R : ChargeC.JointAction box Unit,
      ChargeC.JointGaugeTest (oneSpin b) R ↔ R = ChargeC.jointPhase (oneSpin b)) := by
  have he : ¬ CliffordRigid box b 0 0 (-2) := by
    simp only [CliffordRigid,ite_true]
    intro h
    cases b
    · have h' := h 0 3 (by decide)
      simp [ChargeC.ActiveGamma,box] at h'
      obtain ⟨k,hk⟩ := h'
      omega
    · have h' := h 0 4 (by decide)
      simp [ChargeC.ActiveGamma,box] at h'
      obtain ⟨k,hk⟩ := h'
      omega
  simpa [oneSpin,Model.y,chiralTest] using operator_vs_gauge (oneSpin b) (box_separated 0 0).1
    (by simpa [oneSpin,Model.y,chiralTest] using he)

theorem two_can_encode_but_not_lift (b : Mode) (U : Links box) (Φ : Scalar box)
    (A : LinkArray box) :
    let d := coprimePair chiralTest b (-3)
    (∃ F : State2 box → World box (Fin 2), ChargeC.StateCode d (-3) F) ∧
      (∀ i, d.Q i ≠ -3 ∧ d.Q i ≠ 3) ∧ ¬ ∃ R F, ChargeC.CovariantLift d (-3) U Φ A R F := by
  simpa only [neg_neg] using (initial_data_unification.geometry box).charges.separation
    chiralTest b (-3) (by norm_num) _ _ (box_separated 0 0).1 U Φ A

theorem two_can_excite_but_not_lift (b : Mode) (U : Links box) (Φ : Scalar box)
    (A : LinkArray box) :
    ¬ ∃ R F, ChargeC.CovariantLift (duo specimen b 1) 1 U Φ A R F := by
  rintro ⟨R,F,h⟩
  have he := (box_separated 0 0).1
  have hh := h.four_le one_ne_zero he
  norm_num at hh

section TwistChecks

variable {a : SeedPair} (ha : normSq a = 1) (b : Mode)

theorem weak_both :
    ∃! z, Twist.Induced ha specimen b (pi/4) (1/2) z ∧ CapMatch a (pi/4) specimen z :=
  (initial_data_unification.self_driven _ ha b).1

theorem filled_strong :
    ∃! z, Twist.Induced ha specimen b (pi/4) 4 z ∧ Twist.Filled a specimen z :=
  (initial_data_unification.self_driven _ ha b).2

theorem filled_values :
    ∃ z, Twist.Induced ha specimen b (pi/4) 4 z ∧
      (z 0).1.2.1 = 0 ∧ (z 0).2.2 = 0 ∧
      currentR (quartet specimen b (pi/4)) (z 0).1 2 0 = 4*pi ∧
      (∀ t, particles (quartet specimen b (pi/4)) (z t) = 1152) ∧
      (∀ t, energy (quartet specimen b (pi/4)) (z t) = 576 * Real.sqrt 3) ∧
      Onset.Jet (fun t => field (z t)) 2 (4*pi) := by
  obtain ⟨z,⟨hz,_⟩,_⟩ := filled_strong ha b
  refine ⟨z,hz,hz.full.empty_fields.1,hz.full.empty_fields.2,?_,?_,?_,?_⟩
  · rw [hz.full.initial_current]
    simp [Twist.stripe]
    ring
  · intro t
    rw [hz.full.particles]
    norm_num
  · intro t
    rw [hz.full.energy,Twist.sin_pitch]
    ring
  · rw [show 4*pi = (pi/4)*4^2 by ring]
    exact hz.sharp.jet

theorem sharp_limit :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃! z, Twist.Induced ha specimen b (-2) C z ∧
        ∃ t : ℝ, 0 < t ∧ 10*pi/3 < |(-2)*field (z t)| := by
  exact mt ((initial_data_unification.witnesses box).winding_envelope _ ha b (-2)
    (by norm_num) 1 1 (by norm_num) (Or.inr (by norm_num)) (10*pi/3) (by positivity)).mp
      (lt_irrefl _)

theorem just_below :
    ∃ C : ℝ, 0 < C ∧ ∃! z, Twist.Induced ha specimen b (-2) C z ∧
        ∃ t : ℝ, 0 < t ∧ 333*pi/100 < |(-2)*field (z t)| := by
  exact ((initial_data_unification.witnesses box).winding_envelope _ ha b (-2)
    (by norm_num) 1 1 (by norm_num) (Or.inr (by norm_num)) (333*pi/100)
    (by positivity)).mpr (by linarith [Real.pi_pos])

end TwistChecks

section Detection

open SeedCore.V5.Recovery

theorem four_from_magnetism (b : Mode) :
    IsLeast (admissibleSizes boxFaces specimen b (-2)) 4 :=
  (initial_data_unification.geometry box).charges.measured boxFaces specimen b (-2)
    (by norm_num) rfl (Or.inr (by norm_num [specimen,PairN.params]))

theorem two_can_prepare (b : Mode) (Φ : Scalar box) :
    Prepared (duo specimen b 2) 2 Φ (twoDensities box) := duo_prepared _ _ _ _

theorem two_fail_on_flux (b : Mode) (Φ : Scalar box) :
    ∃ B : Finset ℝ, B.card ≤ 7 ∧ ∃ (P D : DiracField box) (E : LinkArray box),
      twoSpeciesGauss 2 D P E = 0 ∧ ∃ a x, ∃ v ∈ B,
        Mismatch boxFaces (duo specimen b 2) 2 Φ (twoDensities box) P D E a x v := by
  obtain ⟨B,_,hB,h⟩ := (initial_data_unification.geometry box).charges.discrepancy boxFaces
    (Fin 2) (duo specimen b 2) 2 (by norm_num) (by simp)
  exact ⟨B,by simpa using hB,h Φ _ (two_can_prepare b Φ)⟩

theorem two_sites_degenerate : ¬Nonempty (FacesAt twoSites) := by
  rw [(initial_data_unification.geometry twoSites).charges.faces]
  rintro ⟨a,k,hak,ha,hk⟩
  fin_cases a <;> fin_cases k <;> simp_all [twoSites]

theorem returns_at_zero : Returns (fun t => t^3) := by
  intro ε hε
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) hε)] with t ht he
  have hn : t ≠ 0 := ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at he
  rw [show t^3 / t^2 = t by field_simp]
  exact he.le

theorem fails_at_order_two : ¬ Returns (fun t => -7 * t^2) := by
  intro h
  have hj : Jet (fun t : ℝ => -7 * t^2) 2 (-7) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    change (-7:ℝ) = -7*t^2/t^2
    field_simp
  have hh := h.coefficient hj
  norm_num at hh

end Detection

end SeedCore.V5.Tests
