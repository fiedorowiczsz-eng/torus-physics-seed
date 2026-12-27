import SeedCore.V5.Unification.UniGaugeGen
import SeedCore.V5.Unification.UniCanonicalAction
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def testMoment (d : Model ι) (s : World n ι) (K : Scalar n) (h : Sites n → ℝ) :=
  colourPair d s K + electricPair d s h

def vertical (d : Model ι) {s : World n ι} (hs : valid s) (K : Scalar n) (h : Sites n → ℝ) :=
  suAxis hs K + realAxis d s h

theorem differential_moment (d : Model ι) {z : ℝ → World n ι} {X : Dir n ι} {t : ℝ}
    (hu : ∀ u, valid (z u)) (hd : HasDerivAt z (embedDir (z t) X) t)
    (K : Scalar n) (h : Sites n → ℝ) :
    HasDerivAt (fun u => testMoment d (z u) K h)
      (form d (z t) X (vertical d (hu t) K h)) t := by
  rw [vertical,form_add_right]
  exact (su_moment d hu hd K).add (real_moment d hd h)

theorem noether_identity (d : Model ι) {s : World n ι} (hs : valid s)
    {X : Dir n ι} (he : Canonical d s X) (K : Scalar n) (h : Sites n → ℝ) :
    form d s X (vertical d hs K h) = 0 := by
  rw [vertical,form_add_right,noether_work_su d hs he,noether_work_real d hs he,zero_add]

theorem noether (d : Model ι) {z : ℝ → World n ι} (hz : HamiltonPath d z)
    (K : Scalar n) (h : Sites n → ℝ) (t u : ℝ) :
    testMoment d (z t) K h = testMoment d (z u) K h := by
  refine fixed_on_line (f := fun a => testMoment d (z a) K h) (fun a => ?_) t u
  obtain ⟨X,hx,hd⟩ := hz.2 a
  exact (differential_moment d hz.1 hd K h).congr_deriv (noether_identity d (hz.1 a) hx K h)

def withPotential (d : Model ι) (K : Scalar n) (h : Sites n → ℝ) (s : World n ι) :=
  energy d s - testMoment d s K h

/-- Adding a time component of the local gauge field adds a vertical
velocity and no other term. The signs match U' = -iEU and A' = -E. -/
theorem hamilton_with_potential (d : Model ι) (K : Scalar n) (h : Sites n → ℝ)
    {s : World n ι} (hs : valid s) (X : Dir n ι) :
    (∀ (Y : Dir n ι) (z : ℝ → World n ι), z 0 = s → (∀ u, valid (z u)) →
      HasDerivAt z (embedDir s Y) 0 →
      HasDerivAt (withPotential d K h ∘ z) (form d s X Y) 0)
      ↔ X = generator d s + vertical d hs K h := by
  have he (Y : Dir n ι) (z : ℝ → World n ι) (hz : z 0 = s)
      (hu : ∀ u, valid (z u)) (hd : HasDerivAt z (embedDir s Y) 0) :
      HasDerivAt (withPotential d K h ∘ z)
        (form d s (generator d s + vertical d hs K h) Y) 0 := by
    subst s
    refine ((directional_energy d hd).sub (differential_moment d hu hd K h)).congr_deriv ?_
    rw [form_skew _ _ (_ + _) Y,form_add_right,form_skew _ _ Y (generator _ _)]
    ring
  constructor
  · intro hm
    apply form_nondegenerate (s := s) (d := d)
    intro Y
    obtain ⟨z,hz,hu,hd⟩ := admissible_curve hs Y
    exact (hm Y z hz hu hd).unique (he Y z hz hu hd)
  · rintro rfl
    exact he

end SeedCore.V5.Product
