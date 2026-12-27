import SeedCore.V5.LiePotential.LieAGlobal

/-!
# Przepływ bez ograniczeń w czasie i danych

Ustalamy początek w t = 0. Dowód odwracalności nie zakłada odwracalności
odwzorowania A ↦ U. Prawa zachowania są konsekwencją pięciu równań.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {q : ℝ}

def orbit (c : Couplings) (q : ℝ) (s : Space n) : ℝ → Space n :=
  (global_unique c q s).exists.choose

theorem orbit_spec (c : Couplings) (q : ℝ) (s : Space n) :
    orbit c q s 0 = s ∧ Dynamics c q (orbit c q s) :=
  (global_unique c q s).exists.choose_spec

theorem Dynamics.eq_orbit {z : ℝ → Space n} (hd : Dynamics c q z) {s : Space n}
    (h₀ : z 0 = s) : z = orbit c q s :=
  (global_unique c q s).unique ⟨h₀,hd⟩ (orbit_spec c q s)

theorem orbit_zero (c : Couplings) (q : ℝ) (s : Space n) : orbit c q s 0 = s :=
  (orbit_spec c q s).1

theorem orbit_add (c : Couplings) (q : ℝ) (s : Space n) (t u : ℝ) :
    orbit c q s (t + u) = orbit c q (orbit c q s u) t := by
  have he := ((orbit_spec c q s).2.shift u).eq_orbit (s := orbit c q s u)
    (by rw [zero_add])
  exact congrFun he t

theorem orbit_reverse (c : Couplings) (q : ℝ) (s : Space n) (t : ℝ) :
    orbit c q (orbit c q s t) (-t) = s := by
  rw [← orbit_add, neg_add_cancel, orbit_zero]

theorem orbit_invariants (c : Couplings) (q : ℝ) (s : Space n) (t : ℝ) :
    energy c q (orbit c q s t) = energy c q s ∧
      number (orbit c q s t).1.2 = number s.1.2 ∧
      spinNorm (orbit c q s t).1.2 = spinNorm s.1.2 := by
  obtain ⟨h0,hd⟩ := orbit_spec c q s
  have he := hd.energy_eq t 0
  have hn := hd.number_eq t 0
  have hr := hd.norm_eq t 0
  rw [h0] at he hn hr
  exact ⟨he, hn, hr⟩

/-- Punkt wejścia globalnego dla Architektury I. Żadna hipoteza o
osi, więzach, normie, wielkości energii lub znaku q nie jest potrzebna. -/
theorem hamilton_global_conservation (c : Couplings) (q t₀ : ℝ) (s₀ : Space n) :
    ∃ z : ℝ → Space n, z t₀ = s₀ ∧ HamiltonTrajectory c q z ∧ Dynamics c q z ∧
      (∀ y : ℝ → Space n, y t₀ = s₀ → HamiltonTrajectory c q y → y = z) ∧
      (∀ t, energy c q (z t) = energy c q s₀) ∧
      (∀ t, number (z t).1.2 = number s₀.1.2) ∧
      (∀ t, spinNorm (z t).1.2 = spinNorm s₀.1.2) ∧
      (∀ t a x, IsSU2Mat (links q (z t).1.1.1 a x)) ∧
      jrEvolution c.m c.r c.gY (fun t => links q (z t).1.1.1)
        (fun t => asMatrices (z t).1.1.2) (fun t => (z t).1.2) := by
  obtain ⟨z,⟨hz,hh⟩,he⟩ := global_hamilton c q t₀ s₀
  have hd := (hamiltonTrajectory_iff _ _ _).mp hh
  refine ⟨z,hz,hh,hd,fun y hy h => he y ⟨hy,h⟩,?_,?_,?_,fun _ => links_su2 _ _,hd.jr⟩
  · intro t
    rw [← hz]
    exact hd.energy_eq t t₀
  · intro t
    rw [← hz]
    exact hd.number_eq t t₀
  · intro t
    rw [← hz]
    exact hd.norm_eq t t₀

end SeedCore.V5.LieA
