import SeedCore.V5.Unification.GaugeUForce
import SeedCore.V5.Unification.GaugeUGauss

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
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.GaugeU

/-!
Kowariancja całego układu w cechowaniu czasowym. Nie ma założeń o
redukcji, rozwiązaniu równania Gaussa, wartościach strumienia ani
o unitarności argumentu pola prędkości. Jedyny warunek analityczny
na energię konfiguracyjną to regularność C¹.
-/

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def linearWorld (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) :
    World n ι →L[ℝ] World n ι :=
  (linearConfig d g h).prodMap ((gaugeMom g).prodMap (ContinuousLinearMap.id ℝ (LinkArray n)))

theorem transform_affine (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) :
    transform d g h = fun s => linearWorld d g h s + (configShift ι h, 0) := by
  funext s
  exact Prod.ext (congrFun (transformConfig_affine d g h) s.1) (add_zero _).symm

theorem transform_hasFDerivAt (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (s : World n ι) : HasFDerivAt (transform d g h) (linearWorld d g h) s := by
  rw [transform_affine]
  exact (linearWorld d g h).hasFDerivAt.add_const _

theorem speed_covariant (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d))
    (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) :
    speed d (transform d g h s) = linearWorld d g h (speed d s) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl ?_))
    (Prod.ext (forceU_covariant d hV g h s.1) ?_)
  · funext a x
    exact linkSpeed_gauge (g.unitary x) _ _ _
  · funext i x
    change (-Complex.I) • spinH d (transformConfig d g h s.1) i x =
      isoActSpinor (matterFrame (d.Q i) g h x) ((-Complex.I) • spinH d s.1 i x)
    rw [spinH_covariant, isoAct_complex]
  · change magnetic (gaugeLinks h s.1.2.1) - currentR d (transformConfig d g h s.1) =
      magnetic s.1.2.1 - currentR d s.1
    rw [magnetic_gauge_invariant, currentR_invariant]

/-- Pełna lokalna symetria przestrzenna w cechowaniu czasowym, dla obu trybów Yukawy. -/
theorem motion_covariant (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d))
    (g : Gauge n) (h : Sites n → ℝ) {z : ℝ → World n ι} (hz : Motion d z) :
    Motion d (fun t => transform d g h (z t)) := by
  intro t
  rw [speed_covariant d hV]
  exact (transform_hasFDerivAt d g h (z t)).comp_hasDerivAt t (hz t)

theorem motion_iff (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d))
    (g : Gauge n) (h : Sites n → ℝ) (z : ℝ → World n ι) :
    Motion d (fun t => transform d g h (z t)) ↔ Motion d z := by
  refine ⟨fun hz => ?_, motion_covariant d hV g h⟩
  have he := motion_covariant d hV g.dagger (-h) hz
  simpa only [transform_inverse] using he

/-- Równoważność problemów Cauchy'ego z więzami zadanymi w chwili początkowej. -/
theorem initial_problem_iff (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d))
    (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) (z : ℝ → World n ι) :
    (Motion d (fun t => transform d g h (z t)) ∧ transform d g h (z 0) = transform d g h s ∧
      valid (transform d g h s) ∧ Law d (transform d g h s)) ↔
    (Motion d z ∧ z 0 = s ∧ valid s ∧ Law d s) := by
  have hi : Function.Injective (transform d g h) := (transformEquiv d g h).injective
  rw [motion_iff d hV, hi.eq_iff, valid_iff, law_iff]

/-- Jednoznaczność w całej przestrzeni trajektorii przechodzi na każdą
ramę. Nie zawężamy klasy konkurentów do trajektorii spełniających więzy. -/
theorem unique_motion_transform (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d))
    (g : Gauge n) (h : Sites n → ℝ) {s : World n ι}
    (hu : ∃! z, Motion d z ∧ z 0 = s) :
    ∃! z, Motion d z ∧ z 0 = transform d g h s := by
  obtain ⟨z, ⟨hz, h0⟩, huniq⟩ := hu
  refine ⟨fun t => transform d g h (z t),
    ⟨motion_covariant d hV g h hz, congrArg (transform d g h) h0⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  have he := huniq (fun t => transform d g.dagger (-h) (y t))
    ⟨motion_covariant d hV g.dagger (-h) hy,
      (congrArg (transform d g.dagger (-h)) hy0).trans (transform_inverse d g h s)⟩
  funext t
  exact (transform_inverse_right d g h (y t)).symm.trans
    (congrArg (transform d g h) (congrFun he t))

theorem unique_motion_iff (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d))
    (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) :
    (∃! z, Motion d z ∧ z 0 = transform d g h s) ↔ (∃! z, Motion d z ∧ z 0 = s) := by
  refine ⟨fun hu => ?_, unique_motion_transform d hV g h⟩
  have he := unique_motion_transform d hV g.dagger (-h) hu
  rwa [transform_inverse] at he

end SeedCore.V5.GaugeU
