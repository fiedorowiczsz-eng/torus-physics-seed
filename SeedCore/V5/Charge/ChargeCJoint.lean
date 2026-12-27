import SeedCore.V5.Charge.ChargeCJointBond

/-!
# Pełny test lokalny z dopuszczonym mieszaniem Higgsa i fermionów

Jedynymi warunkami są identyczność w parametrze zerowym oraz test
energii na cechowaniu wspartym w pojedynczym węźle. Nie ma założeń
o działaniu grupowym, ekwiwariantności, regularności, zachowaniu
próżni, długości lub liczby. Każda próba dotyczy oryginalnego vEnergy.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ b, NeZero (n b)]
variable {d : Model ι}

theorem JointPinned.identity {F : Sites n → Fibre ι → Fibre ι} (h : JointPinned d F)
    {x y : Sites n} (hxy : x ≠ y) (hf : ∀ z, z ≠ x → ∀ X, F z X = X)
    (X : Fibre ι) : F x X = X := by
  obtain ⟨a,ha⟩ := nonloop_at hxy x
  have hb : before a x ≠ x :=
    fun e => ha ((congrArg (after a) e.symm).trans (after_before _ _))
  have hs : (F x X).2 = X.2 := by
    apply bond_sum_separates (r := d.c.r) (a := a)
    · intro Y
      have he := h.spin a x (fun z => if z = x then X else (0,Y))
      simpa only [ite_true,ite_eq_right ha,hf _ ha] using he
    · intro Y
      have he := h.spin a (before a x) (fun z => if z = x then X else (0,Y))
      simpa only [after_before,ite_true,ite_eq_right hb,hf _ hb] using he
  refine Prod.ext (scalar_gap_detect ?_) hs
  intro G hg
  have he := h.gap a x (Or.inr hg) (fun z => if z = x then X else ((F x X).1 - X.1,0))
  simp only [ite_true,ite_eq_right ha,hf _ ha,fibreGap,hs] at he
  exact add_right_cancel he

abbrev JointAction (n : Fin 3 → ℕ) (ι : Type) := Sites n → ℝ → Fibre ι → Fibre ι

omit [Fintype ι] [∀ b, NeZero (n b)] in
def jointPhase (d : Model ι) : JointAction n ι :=
  fun _ t X => (X.1,fun i => phase (d.Q i) t • X.2 i)

omit [Fintype ι] [∀ b, NeZero (n b)] in
def pulse (x : Sites n) (t : ℝ) (z : Sites n) := if z = x then t else 0

omit [Fintype ι] [∀ b, NeZero (n b)] in
theorem joint_phase_start (d : Model ι) (x : Sites n) (X : Fibre ι) :
    jointPhase d x 0 X = X := by
  exact Prod.ext rfl (funext fun i => by simp [jointPhase,(phase_character _).start])

omit [Fintype ι] [∀ b, NeZero (n b)] in
theorem joint_phase_cancel (d : Model ι) (x : Sites n) (t : ℝ) (X : Fibre ι) :
    jointPhase d x t (jointPhase d x (-t) X) = X := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [jointPhase,smul_smul,← (phase_character (d.Q i)).add,add_neg_cancel,
    (phase_character (d.Q i)).start,one_smul]

theorem joint_phase_energy (d : Model ι) (U : Links n) (A : LinkArray n)
    (χ : Sites n → ℝ) (W : Sites n → Fibre ι) :
    jointEnergy d U (gaugeLinks χ A) (fun z => jointPhase d z (χ z) (W z)) =
      jointEnergy d U A W :=
  local_phase_energy d U (fun x => (W x).1) A χ (fun i x => (W x).2 i)

/-- Dla każdego t wystarczają pola łączy równe I z co najwyżej jedną
zamianą na −I, quarter lub exchange. -/
structure JointGaugeTest (d : Model ι) (R : JointAction n ι) : Prop where
  start : ∀ z X, R z 0 X = X
  energy : ∀ x t U, TrialLinks U → ∀ W : Sites n → Fibre ι,
    jointEnergy d U (gaugeLinks (pulse x t) 0) (fun z => R z (pulse x t z) (W z)) =
      jointEnergy d U 0 W

variable {R : JointAction n ι}

theorem JointGaugeTest.unique (h : JointGaugeTest d R) {x y : Sites n} (hxy : x ≠ y) :
    R = jointPhase d := by
  funext z t X
  obtain ⟨u,hu⟩ : ∃ u, z ≠ u := by
    by_cases hz : z = x
    · exact ⟨y,hz.symm ▸ hxy⟩
    · exact ⟨x,hz⟩
  let χ := pulse z t
  let F : Sites n → Fibre ι → Fibre ι := fun v Z =>
    jointPhase d v (-(χ v)) (R v (χ v) Z)
  have hf (v : Sites n) (hv : v ≠ z) (Z : Fibre ι) : F v Z = Z := by
    simp only [F,χ,pulse,ite_eq_right hv,neg_zero,h.start,joint_phase_start]
  have hp : JointPinned d F := by
    intro U ht W
    rw [← joint_phase_energy d U 0 χ (fun v => F v (W v))]
    simp only [F,joint_phase_cancel]
    exact h.energy z t U ht W
  have he := congrArg (jointPhase d z t) (hp.identity hu hf X)
  simpa only [F,χ,pulse,ite_true,joint_phase_cancel] using he

theorem joint_gauge_iff {x y : Sites n} (hxy : x ≠ y) :
    JointGaugeTest d R ↔ R = jointPhase d := by
  refine ⟨fun h => h.unique hxy,fun he => ?_⟩
  rw [he]
  exact ⟨joint_phase_start d,fun _ _ _ _ => joint_phase_energy d _ _ _⟩

/-- Od próby na pojedynczym węźle i skończonym zbiorze pól U do
dowolnych parametrów i dowolnego potencjału rzeczywistego. -/
theorem JointGaugeTest.full (h : JointGaugeTest d R) {x y : Sites n} (hxy : x ≠ y)
    (U : Links n) (A : LinkArray n) (χ : Sites n → ℝ) (W : Sites n → Fibre ι) :
    jointEnergy d U (gaugeLinks χ A) (fun z => R z (χ z) (W z)) = jointEnergy d U A W := by
  rw [h.unique hxy]
  exact joint_phase_energy d _ _ _ _

end SeedCore.V5.ChargeC
