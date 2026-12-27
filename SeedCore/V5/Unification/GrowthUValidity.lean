import SeedCore.V5.Unification.UniData
import SeedCore.V5.YangMills.B1YMConservation

/-!
Physicality follows from the link equation itself.  The common scalar
multiplier in the cut-off problem need not be continuous or positive.
The two supplied differential identities are used only for the energy
and the fermionic populations.
-/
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
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

open Set

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {d : Model ι} {z : ℝ → World n ι} {t η : ℝ}

theorem scaled_link_rate (h : HasDerivAt z (η • speed d (z t)) t) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun u => (z u).1.1.1 a x)
      (linkSpeed ((z t).1.1.1 a x) (η • (z t).2.1.1 a x)) t := by
  rw [linkSpeed_smul]
  have hw := ((derivative_prod_iff _ _ _).mp h).1
  have hy := ((derivative_prod_iff _ _ _).mp hw).1
  have hu := ((derivative_prod_iff _ _ _).mp hy).1
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) x

/-- Projections with potentially unbounded displacements. -/
def position (s : World n ι) : Scalar n × LinkArray n := (s.1.1.2, s.1.2.1)

def velocity (s : World n ι) : Scalar n × LinkArray n := (s.2.1.2, -s.2.2)

theorem position_rate (h : HasDerivAt z (η • speed d (z t)) t) :
    HasDerivAt (fun u => position (z u)) (η • velocity (z t)) t := by
  have hw := ((derivative_prod_iff _ _ _).mp h).1
  obtain ⟨hy,hf⟩ := (derivative_prod_iff _ _ _).mp hw
  exact (((derivative_prod_iff _ _ _).mp hy).2).prodMk (((derivative_prod_iff _ _ _).mp hf).1)

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem velocity_bound (s : World n ι) : ‖velocity s‖ ≤ ‖s.2‖ := by
  rw [velocity, Prod.norm_def, norm_neg, Prod.norm_def]
  exact max_le_max (norm_snd_le _) le_rfl

theorem scaled_valid {a b u : ℝ} {μ : ℝ → ℝ}
    (hd : ∀ r ∈ Icc a b, HasDerivAt z (μ r • speed d (z r)) r)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) (h : valid (z u)) : valid (z t) := by
  intro i x
  have hg := fixed_on_interval (f := fun r => ((z r).1.1.1 i x)ᴴ * (z r).1.1.1 i x)
    (fun r hr => gram_rate (scaled_link_rate (hd r hr) i x)) ht hu
  have he := fixed_on_interval (f := fun r => ((z r).1.1.1 i x).det)
    (fun r hr => det_rate (scaled_link_rate (hd r hr) i x)) ht hu
  have hl := hg.trans (h i x).1
  exact ⟨hl, mul_eq_one_comm.mp hl, he.trans (h i x).2.2⟩

theorem motion_rate (hz : Motion d z) (u : ℝ) :
    HasDerivAt z ((1 : ℝ) • speed d (z u)) u := by
  rw [one_smul]
  exact hz u

/-- Every solution, with initial time chosen anywhere on the real line. -/
theorem motion_valid (hz : Motion d z) {u : ℝ} (h : valid (z u)) (v : ℝ) :
    valid (z v) :=
  scaled_valid (a := min u v) (b := max u v) (μ := fun _ => 1) (d := d)
    (fun r _ => motion_rate hz r) ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩ h

theorem motion_valid_iff (hz : Motion d z) (u v : ℝ) :
    valid (z u) ↔ valid (z v) :=
  ⟨fun h => motion_valid hz h v, fun h => motion_valid hz h u⟩

theorem motion_energy
    (he : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
      HasDerivAt (fun u => energy d (z u)) 0 t)
    (hz : Motion d z) (u v : ℝ) :
    energy d (z u) = energy d (z v) :=
  fixed_on_line (f := fun r => energy d (z r)) (fun r => he (motion_rate hz r)) u v

theorem motion_number
    (hn : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
      ∀ i, HasDerivAt (fun u => number ((z u).1.2.2 i)) 0 t)
    (hz : Motion d z) (u v : ℝ) (i : ι) :
    number ((z u).1.2.2 i) = number ((z v).1.2.2 i) :=
  fixed_on_line (f := fun r => number ((z r).1.2.2 i))
    (fun r => hn (motion_rate hz r) i) u v

omit [∀ a, NeZero (n a)] in
theorem particles_eq {s w : World n ι}
    (h : ∀ i, number (s.1.2.2 i) = number (w.1.2.2 i)) :
    particles d s = particles d w :=
  congrArg (d.weight * ·) (Finset.sum_congr rfl fun i _ => h i)

theorem motion_particles
    (hn : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
      ∀ i, HasDerivAt (fun u => number ((z u).1.2.2 i)) 0 t)
    (hz : Motion d z) (u v : ℝ) :
    particles d (z u) = particles d (z v) :=
  particles_eq (motion_number hn hz u v)

end SeedCore.V5.GrowthU
