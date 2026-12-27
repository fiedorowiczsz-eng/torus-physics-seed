import SeedCore.V5.YangMills.B1YMHomeomorph
import SeedCore.V5.YangMills.B1YMFeedback
import SeedCore.V5.YangMills.B1YMHomogeneous
import SeedCore.V5.YangMills.B1YMMomentumMap
import SeedCore.V5.YangMills.B1YMFrame
import SeedCore.V5.YangMills.B1YMTilt
import SeedCore.V5.YangMills.B1YMCoercive
import SeedCore.V5.YangMills.B1YMProjection

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

/-! Punkty wejścia dla opisu lokalnego i opisu kanonicznego.
Jedyność wynika z samych pięciu równań z danymi początkowymi.
Własności trajektorii i kowariancja są odrębnymi wnioskami. -/

variable {n : Fin 3 → ℕ}

def fermionNorm (ψ : DoubletField n) : ℝ := Real.sqrt (number ψ)

theorem fermionNorm_sq (ψ : DoubletField n) : fermionNorm ψ ^ 2 = number ψ :=
  Real.sq_sqrt (number_nonneg ψ)

variable [∀ a, NeZero (n a)]

theorem global_local_Cauchy_at (c : Couplings) (t₀ : ℝ) (s₀ : Phase n) (h₀ : Physical s₀) :
    ∃! z : ℝ → Phase n, z t₀ = s₀ ∧ LocalDynamics c z := by
  simp only [local_dynamics_iff]
  exact global_Cauchy_at c t₀ s₀ h₀

theorem LocalDynamics.consequences {c : Couplings} {z : ℝ → Phase n}
    (hd : LocalDynamics c z) {t₀ : ℝ} (h₀ : Physical (z t₀)) :
    (∀ t, Physical (z t)) ∧
    (∀ t, hamiltonian c (z t) = hamiltonian c (z t₀)) ∧
    (∀ t, fermionNorm (z t).1.2.2 = fermionNorm (z t₀).1.2.2) ∧
    (∀ t x, gauss (z t) x = gauss (z t₀) x) ∧
    (∀ g : Gauge n, LocalDynamics c (fun t => gauge g (z t))) := by
  have he := (local_dynamics_iff c z).mp hd
  obtain ⟨y,_,_,hy,hp,hH,hn,hG,hg⟩ := full_dynamics c t₀ (z t₀) h₀
  have hyz := hy z rfl he
  subst y
  exact ⟨hp,hH,fun t => congrArg Real.sqrt (hn t),hG,
    fun g => (local_dynamics_iff _ _).mpr (hg g)⟩

theorem flow_local (c : Couplings) (s : Data n) :
    LocalDynamics c (fun t => (flow c t s).val) :=
  (local_dynamics_iff _ _).mpr (trajectory_spec c s).2

theorem flow_hamilton (c : Couplings) (s : Data n) (t : ℝ) :
    ∃! X : Variation n, HamiltonEquation c (flow c t s).val X ∧
      HasDerivAt (fun u => (flow c u s).val) (velocity (flow c t s).val X) t := by
  have he := hamilton_equation_iff c (flow c t s).property
  refine ⟨dynamicsVector c (flow c t s).val,⟨(he _).mpr rfl,?_⟩,fun X h => (he X).mp h.1⟩
  rw [dynamics_velocity]
  exact flow_equation c s t

theorem flow_bounded (c : Couplings) (hc : 0 < c.lam) (s : Data n) :
    ∃ R : ℝ, ∀ t, ‖(flow c t s).val‖ ≤ R :=
  (trajectory_spec c s).2.uniform_bound hc (initial_physical c s)

theorem flow_transformed_gauss (c : Couplings) (s : Data n) (g : Gauge n) (t : ℝ)
    (x : Sites n) :
    gauss (flow c t (transform g s)).val x = g.val x * gauss s.val x * (g.val x)ᴴ := by
  rw [(flow_invariants c (transform g s) t).2.2 x]
  exact gauss_gauge g s.val x

/-- Dla λ = 0 istnieją rozwiązania spełniające więz Gaussa, z zerowym
polem elektrycznym i liniowo rosnącą amplitudą Higgsa. -/
theorem free_higgs_flow (c : Couplings) (hc : c.lam = 0) (A : Color) (t : ℝ) :
    (flow c t ⟨Homogeneous.state n A 0 1, Homogeneous.physical n A 0 1⟩).val =
      Homogeneous.state n A t 1 := by
  let s : Data n := ⟨Homogeneous.state n A 0 1,Homogeneous.physical n A 0 1⟩
  have he : trajectory c s = fun u => Homogeneous.state n A u 1 :=
    (global_Cauchy c s.val s.property).unique (trajectory_spec c s) ⟨rfl,Homogeneous.free c hc A⟩
  exact congrFun he t

theorem bounded_orbits_iff (c : Couplings) :
    (∀ s : Data n, GaussLaw s.val → ∃ R : ℝ, ∀ t, ‖(flow c t s).val‖ ≤ R) ↔ 0 < c.lam := by
  constructor
  · intro hb
    by_contra hn
    have hc := le_antisymm (not_lt.mp hn) c.lam_nonneg
    let s : Data n := ⟨Homogeneous.state n Balanced.axis 0 1,
      Homogeneous.physical n Balanced.axis 0 1⟩
    obtain ⟨R,hR⟩ := hb s (Homogeneous.law Balanced.axis 0 1)
    have ha : Balanced.axis ≠ 0 := by
      intro he
      have hh := Balanced.axis_sq
      rw [he,Submodule.coe_zero,Matrix.zero_mul] at hh
      exact zero_ne_one hh
    obtain ⟨t,ht⟩ := Homogeneous.unlimited (n := n) Balanced.axis ha R
    exact ht.not_ge ((congrArg norm (free_higgs_flow (n := n) c hc Balanced.axis t).symm).trans_le
      (hR t))
  · exact fun hc s _ => flow_bounded c hc s

end SeedCore.V5.B1YM
