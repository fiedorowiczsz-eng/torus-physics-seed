import SeedCore.V5.YangMills.B1YMBounds
import SeedCore.V5.YangMills.B1YMCovariance
import SeedCore.V5.YangMills.B1YMNoether
import SeedCore.V5.YangMills.B1YMSources

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Publiczny przepływ Hamiltonianu YM–Higgs–JR. Położenie czasu
początkowego jest dowolne. Zbiór danych nie zawiera warunku Gaussa. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem shift_velocity {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X} {z : ℝ → X} (hd : ∀ t, HasDerivAt z (F (z t)) t) (u t : ℝ) :
    HasDerivAt (fun r => z (r + u)) (F (z (t + u))) t :=
  ((hd (t+u)).scomp t ((hasDerivAt_id' t).add_const u)).congr_deriv (one_smul ℝ _)

theorem Evolves.shift {c : Couplings} {z : ℝ → Phase n} (hd : Evolves c z) (u : ℝ) :
    Evolves c (fun t => z (t + u)) :=
  shift_velocity (F := rhs c) (z := z) hd u

theorem global_Cauchy_at (c : Couplings) (t₀ : ℝ) (s₀ : Phase n) (h₀ : Physical s₀) :
    ∃! z : ℝ → Phase n, z t₀ = s₀ ∧ Evolves c z := by
  obtain ⟨z,⟨hz,hd⟩,he⟩ := global_Cauchy c s₀ h₀
  refine ⟨fun t => z (t + -t₀),⟨by simpa only [add_neg_cancel] using hz,hd.shift _⟩,?_⟩
  rintro y ⟨hy,hdy⟩
  have hh := he (fun t => y (t+t₀)) ⟨by simpa only [zero_add] using hy,hdy.shift _⟩
  funext t
  simpa only [neg_add_cancel_right] using congrFun hh (t + -t₀)

abbrev Data (n : Fin 3 → ℕ) := {s : Phase n // Physical s}

def trajectory (c : Couplings) (s : Data n) : ℝ → Phase n :=
  (global_Cauchy c s.val s.property).exists.choose

theorem trajectory_spec (c : Couplings) (s : Data n) :
    trajectory c s 0 = s.val ∧ Evolves c (trajectory c s) :=
  (global_Cauchy c s.val s.property).exists.choose_spec

theorem initial_physical (c : Couplings) (s : Data n) : Physical (trajectory c s 0) := by
  rw [(trajectory_spec c s).1]
  exact s.property

/-- Przepływ bez ograniczeń w czasie. -/
def flow (c : Couplings) (t : ℝ) (s : Data n) : Data n :=
  ⟨trajectory c s t, (trajectory_spec c s).2.physical (initial_physical c s) t⟩

theorem flow_zero (c : Couplings) (s : Data n) : flow c 0 s = s :=
  Subtype.ext (trajectory_spec c s).1

theorem flow_equation (c : Couplings) (s : Data n) (t : ℝ) :
    HasDerivAt (fun u => (flow c u s).val) (rhs c (flow c t s).val) t :=
  (trajectory_spec c s).2 t

theorem flow_add (c : Couplings) (s : Data n) (t u : ℝ) :
    flow c (t+u) s = flow c t (flow c u s) := by
  have h : (fun r => trajectory c s (r+u)) = trajectory c (flow c u s) :=
    (global_Cauchy c (flow c u s).val (flow c u s).property).unique
      ⟨by rw [zero_add]; rfl,(trajectory_spec c s).2.shift u⟩
      (trajectory_spec c (flow c u s))
  exact Subtype.ext (congrFun h t)

theorem flow_reverse (c : Couplings) (s : Data n) (t : ℝ) :
    flow c (-t) (flow c t s) = s := by
  rw [← flow_add, neg_add_cancel, flow_zero]

def transform (g : Gauge n) (s : Data n) : Data n :=
  ⟨gauge g s.val, Physical.gauge s.property g⟩

theorem flow_gauge (c : Couplings) (s : Data n) (g : Gauge n) (t : ℝ) :
    flow c t (transform g s) = transform g (flow c t s) := by
  have h : trajectory c (transform g s) = fun r => gauge g (trajectory c s r) :=
    (global_Cauchy c (transform g s).val (transform g s).property).unique
      (trajectory_spec c (transform g s))
      ⟨congrArg (gauge g) (trajectory_spec c s).1,(trajectory_spec c s).2.gauge_transform g⟩
  exact Subtype.ext (congrFun h t)

theorem flow_invariants (c : Couplings) (s : Data n) (t : ℝ) :
    hamiltonian c (flow c t s).val = hamiltonian c s.val ∧
    number (flow c t s).val.1.2.2 = number s.val.1.2.2 ∧
    ∀ x, gauss (flow c t s).val x = gauss s.val x := by
  have hd := (trajectory_spec c s).2
  have he := hd.energy t 0
  have hn := hd.number t 0
  have hg := hd.gauss_conserved (initial_physical c s) t 0
  rw [(trajectory_spec c s).1] at he hn hg
  exact ⟨he, hn, hg⟩

theorem flow_gauss_law (c : Couplings) (s : Data n) (t : ℝ) :
    GaussLaw (flow c t s).val ↔ GaussLaw s.val := by
  unfold GaussLaw
  exact forall_congr' fun x => iff_of_eq (congrArg (· = 0) ((flow_invariants c s t).2.2 x))

/-- Jedno twierdzenie o rozwiązaniu Cauchy'ego. Jedyność dotyczy wszystkich
rozwiązań równań, także bez postulatów o zachowaniu wielkości fizycznych. -/
theorem full_dynamics (c : Couplings) (t₀ : ℝ) (s₀ : Phase n) (h₀ : Physical s₀) :
    ∃ z : ℝ → Phase n, z t₀ = s₀ ∧ Evolves c z ∧
      (∀ y : ℝ → Phase n, y t₀ = s₀ → Evolves c y → y = z) ∧
      (∀ t, Physical (z t)) ∧
      (∀ t, hamiltonian c (z t) = hamiltonian c s₀) ∧
      (∀ t, number (z t).1.2.2 = number s₀.1.2.2) ∧
      (∀ t x, gauss (z t) x = gauss s₀ x) ∧
      (∀ g : Gauge n, Evolves c (fun t => gauge g (z t))) := by
  obtain ⟨z,⟨hz,hd⟩,he⟩ := global_Cauchy_at c t₀ s₀ h₀
  have hp (t : ℝ) : Physical (z t) := by
    have hh : Physical (z (0+t₀)) := by rw [zero_add,hz]; exact h₀
    have h := (hd.shift t₀).physical hh (t + -t₀)
    simpa only [neg_add_cancel_right] using h
  refine ⟨z,hz,hd,fun y hy hy' => he y ⟨hy,hy'⟩,hp,?_,?_,?_,hd.gauge_transform⟩
  · intro t
    rw [← hz]
    exact hd.energy t t₀
  · intro t
    rw [← hz]
    exact hd.number t t₀
  · intro t x
    rw [← hz]
    exact hd.gauss_conserved (hp 0) t t₀ x

end SeedCore.V5.B1YM
