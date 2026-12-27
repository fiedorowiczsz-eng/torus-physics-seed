import SeedCore.V5.Unification.UniFrames
import SeedCore.V5.Unification.UniChanging
import SeedCore.V5.Unification.UniFrameOrigin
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

open SeedCore.V5.GaugeU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

variable {g : ℝ → Gauge n} {h : ℝ → Sites n → ℝ}
  {K : ℝ → Scalar n} {p : ℝ → Sites n → ℝ}

omit [∀ a, NeZero (n a)] in
theorem Rates.relative (r : Rates g h K p) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun u => (gComp (g (t+u)) (g t).dagger).val x)
      (Complex.I • (K t x).val) 0 := by
  have he := (shift_rate_at_zero.mpr (r.su t x)).mul_const ((g t).val x)ᴴ
  refine he.congr_deriv ?_
  simp only [Matrix.smul_mul,Matrix.mul_assoc,((g t).unitary x).2,Matrix.mul_one]

theorem Rates.orbit (r : Rates g h K p) (d : Model ι) {s : World n ι}
    (hs : valid s) (t : ℝ) :
    HasDerivAt (fun u => transform d (g u) (h u) s)
      (embedDir (transform d (g t) (h t) s)
        (vertical d (valid_transform d (g t) (h t) hs) (K t) (p t))) t := by
  have hd := origin_rate d (valid_transform d (g t) (h t) hs)
    (fun u => gComp (g (t+u)) (g t).dagger) (fun u => h (t+u) - h t)
    (by rw [add_zero,gComp_dagger]) (by rw [add_zero,sub_self])
    (r.relative t) ((shift_rate_at_zero.mpr (r.abelian t)).sub_const (h t))
  apply shift_rate_at_zero.mp
  simp only [transform_comp,gComp_assoc,dagger_gComp,gComp_unit,sub_add_cancel] at hd
  exact hd

def change (d : Model ι) (g : ℝ → Gauge n) (h : ℝ → Sites n → ℝ)
    (z : ℝ → World n ι) (t : ℝ) := transform d (g t) (h t) (z t)

def unchange (d : Model ι) (g : ℝ → Gauge n) (h : ℝ → Sites n → ℝ)
    (z : ℝ → World n ι) (t : ℝ) := transform d (g t).dagger (-h t) (z t)

omit [Fintype ι] in
theorem change_cancel (d : Model ι) (z : ℝ → World n ι) :
    unchange d g h (change d g h z) = z :=
  funext fun _ => transform_inverse _ _ _ _

omit [Fintype ι] in
theorem unchange_cancel (d : Model ι) (z : ℝ → World n ι) :
    change d g h (unchange d g h z) = z :=
  funext fun _ => transform_inverse_right _ _ _ _

/-- In a prescribed moving gauge the extra term is exactly the
Hamiltonian vector field of the negative pairing with the two Gauss laws. -/
def FrameMotion (d : Model ι) (K : ℝ → Scalar n) (p : ℝ → Sites n → ℝ)
    (y : ℝ → World n ι) :=
  ∀ t, ∃ hy : valid (y t), HasDerivAt y
    (speed d (y t) + embedDir (y t) (vertical d hy (K t) (p t))) t

theorem Rates.in_frame (r : Rates g h K p) (d : Model ι) (z : ℝ → World n ι) :
    FrameMotion d K p (change d g h z) ↔ (∀ t, valid (z t)) ∧ Motion d z := by
  obtain ⟨hl,hr⟩ := r.continuous d
  have he (t : ℝ) (h₀ : valid (z t)) :
      HasDerivAt (change d g h z) (speed d (change d g h z t) +
        embedDir (change d g h z t) (vertical d (valid_transform d (g t) (h t) h₀)
          (K t) (p t))) t ↔ HasDerivAt z (speed d (z t)) t := by
    unfold change
    rw [speed_covariant d (vEnergy_smooth d)]
    exact derivative_in_frame (M := fun u => linearWorld d (g u) (h u))
      (N := fun u => linearWorld d (g u).dagger (-h u))
      (T := fun u => transform d (g u) (h u))
      (fun _ => transform_sub _ _ _) (fun _ => linear_inverse _ _ _)
      hl.continuousAt hr.continuousAt (r.orbit d h₀ t) _
  constructor
  · intro hm
    have hu (t : ℝ) := (valid_iff d (g t) (h t) (z t)).mp (hm t).choose
    exact ⟨hu,fun t => (he t (hu t)).mp (hm t).choose_spec⟩
  · rintro ⟨hu,hm⟩ t
    exact ⟨valid_transform _ _ _ (hu t),(he t (hu t)).mpr (hm t)⟩

end SeedCore.V5.Product
