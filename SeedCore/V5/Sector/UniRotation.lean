import SeedCore.V5.Unification.UniGauge
import SeedCore.V5.Unification.UniMaxwell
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

open SeedCore.V5.GaugeU SeedCore.V5.LockU SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {ι : Type} [Fintype ι]

/-- A spatially varying choice of the measured Hopf axis. -/
def axisGauge {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1) : Gauge n :=
  ⟨fun x => frame (u x),fun x => frame_su2 (hu x)⟩

omit [∀ a, NeZero (n a)] in
theorem adj_pole {u : SeedPair} (hu : normSq u = 1) (r : ℝ) :
    adj (adjoint_unitary (frame_su2 hu)) (r • fromSeed pole) = r • fromSeed u := by
  let L := adjMap (adjoint_unitary (frame_su2 hu))
  have he : L (fromSeed pole) = fromSeed u := by
    apply Subtype.ext
    have hh := blochHiggs_su2_adjoint_covariant (frame_su2 hu) pole
    rw [frame_pole_act] at hh
    exact hh.symm
  exact (map_smul L r _).trans (congrArg (r • ·) he)

def rotate (d : Model ι) {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1) :
    World n ι ≃ World n ι := transformEquiv d (axisGauge hu) 0

def fluxFreeLinks (u : Sites n → SeedPair) : NonAbelianLinks n 2 :=
  fun a x => frame (u x) * (frame (u (after a x)))ᴴ

theorem constant_links {u : SeedPair} (hu : normSq u = 1) :
    fluxFreeLinks (n := n) (fun _ => u) = (fun _ _ => 1) := by
  funext a x
  exact (frame_su2 hu).2.1

def rotatedBox (u : Sites n → SeedPair) (φ : Sites n → ℝ) : Scalar n :=
  fun x => φ x • fromSeed (u x)

omit [Fintype ι] in
theorem rotated_bosons (d : Model ι) {u : Sites n → SeedPair}
    (hu : ∀ x, normSq (u x) = 1) (s : World n ι) (φ πh : Sites n → ℝ)
    (hU : s.1.1.1 = fun _ _ => 1) (hφ : s.1.1.2 = radialField φ)
    (hE : s.2.1.1 = 0) (hπ : s.2.1.2 = radialField πh) :
    let w := rotate d hu s
    w.1.1.1 = fluxFreeLinks u ∧ w.1.1.2 = rotatedBox u φ ∧
    w.2.1.1 = 0 ∧ w.2.1.2 = rotatedBox u πh ∧
    w.1.2.1 = s.1.2.1 ∧ w.2.2 = s.2.2 := by
  change nonAbelianGaugeTransform (axisGauge hu).val s.1.1.1 = _ ∧
    (fun x => adj ((axisGauge hu).unitary x) (s.1.1.2 x)) = _ ∧
    (fun a x => adj ((axisGauge hu).unitary x) (s.2.1.1 a x)) = 0 ∧
    (fun x => adj ((axisGauge hu).unitary x) (s.2.1.2 x)) = _ ∧
    gaugeLinks 0 s.1.2.1 = s.1.2.1 ∧ s.2.2 = s.2.2
  rw [hU,hφ,hE,hπ]
  refine ⟨?_,funext fun x => adj_pole (hu x) (φ x),?_,
    funext fun x => adj_pole (hu x) (πh x),?_,rfl⟩
  · funext a x
    simp [nonAbelianGaugeTransform,axisGauge,fluxFreeLinks]
  · funext a x
    exact map_zero (adjMap ((axisGauge hu).unitary x))
  · funext a x
    simp [gaugeLinks]

omit [Fintype ι] in
theorem rotated_spin (d : Model ι) {u : Sites n → SeedPair}
    (hu : ∀ x, normSq (u x) = 1) (s : World n ι) (i : ι) (x : Sites n) :
    (rotate d hu s).1.2.2 i x = isoActSpinor (frame (u x)) (s.1.2.2 i x) := by
  change isoActSpinor (matterFrame (d.Q i) (axisGauge hu) 0 x) _ = _
  rw [matterFrame_zero]
  rfl

/-- Two distinct charged rows with orthogonal colour axes reconstruct
    the doublet read by the frozen L5 observer. -/
def detector (s : World n Four) : DoubletField n :=
  fun x => s.1.2.2 (0,0) x + s.1.2.2 (1,1) x

theorem rotated_detector (d : Model Four) {u : Sites n → SeedPair}
    (hu : ∀ x, normSq (u x) = 1) (s : RadialState n) :
    detector (rotate d hu (toWorld s)) = localJoin u s.1.1 s.1.2 := by
  funext x
  change (rotate d hu (toWorld s)).1.2.2 (0,0) x +
    (rotate d hu (toWorld s)).1.2.2 (1,1) x = mix (u x) _ _
  rw [rotated_spin,rotated_spin,mix_as_iso]
  funext i
  simp [toWorld,lock,lockSpin,isoActSpinor,isoActPair,Fin.sum_univ_two]

end SeedCore.V5.Product
