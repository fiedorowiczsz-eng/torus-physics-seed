import SeedCore.V5.Unification.UniFrameRate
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

theorem potential_on_law (d : Model ι) {s : World n ι} (hs : Law d s)
    (L : Scalar n) (a : Sites n → ℝ) :
    withPotential d L a s = energy d s := by
  simp [withPotential,testMoment,colourPair,electricPair,hs.1,hs.2,trPair]

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem embedDir_add (s : World n ι) (V W : Dir n ι) :
    embedDir s (V+W) = embedDir s V + embedDir s W := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
  funext a x
  change linkSpeed (s.1.1.1 a x) (V.1.1.1 a x + W.1.1.1 a x) =
    linkSpeed (s.1.1.1 a x) (V.1.1.1 a x) + linkSpeed (s.1.1.1 a x) (W.1.1.1 a x)
  simp [linkSpeed,Matrix.add_mul,smul_add]

/-- At each time vary the state with both time components held fixed.
These components can depend on position as well as time. -/
def FramePath (d : Model ι) (K : ℝ → Scalar n) (p : ℝ → Sites n → ℝ)
    (z : ℝ → World n ι) : Prop :=
  (∀ t, valid (z t)) ∧ ∀ t, ∃ X : Dir n ι, HasDerivAt z (embedDir (z t) X) t ∧
    ∀ (Y : Dir n ι) (w : ℝ → World n ι), w 0 = z t → (∀ u, valid (w u)) →
      HasDerivAt w (embedDir (z t) Y) 0 →
      HasDerivAt (withPotential d (K t) (p t) ∘ w) (form d (z t) X Y) 0

theorem frame_path_iff (d : Model ι) (z : ℝ → World n ι) :
    FramePath d K p z ↔ FrameMotion d K p z := by
  constructor
  · intro h t
    obtain ⟨X,hd,he⟩ := h.2 t
    rw [(hamilton_with_potential d (K t) (p t) (h.1 t) X).mp he,
      embedDir_add,realized] at hd
    exact ⟨h.1 t,hd⟩
  · intro h
    refine ⟨fun t => (h t).choose,?_⟩
    intro t
    obtain ⟨hu,hd⟩ := h t
    refine ⟨generator d (z t) + vertical d hu (K t) (p t),?_,
      (hamilton_with_potential d _ _ hu _).mpr rfl⟩
    rw [embedDir_add,realized]
    exact hd

theorem Rates.path_iff (r : Rates g h K p) (d : Model ι) (z : ℝ → World n ι) :
    FramePath d K p (change d g h z) ↔ HamiltonPath d z := by
  rw [canonical_path,frame_path_iff,r.in_frame]

theorem Rates.cauchy (r : Rates g h K p) (d : Model ι)
    (s : World n ι) (hs : valid s) (u : ℝ) :
    ∃! y, y u = s ∧ FramePath d K p y := by
  let w := transform d (g u).dagger (-h u) s
  obtain ⟨z,hc,_⟩ := certified_cauchy d w (valid_transform _ _ _ hs) u
  refine ⟨change d g h z,⟨?_,(r.path_iff d z).mpr hc.variational⟩,?_⟩
  · rw [change,hc.start]
    exact transform_inverse_right _ _ _ _
  · rintro y ⟨hi,hy⟩
    have hu := (r.path_iff d (unchange d g h y)).mp (by rwa [unchange_cancel])
    have he := hc.unique (unchange d g h y) (by rw [unchange,hi])
      ((canonical_path _ _).mp hu).2
    rw [← he,unchange_cancel]

end SeedCore.V5.Product
