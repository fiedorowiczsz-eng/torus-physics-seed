import SeedCore.V5.Sector.UniRotation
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

variable {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)

/-- Conjugate the two colour–flavour involutions by a gauge change.
    They act on the whole configuration and momentum space. -/
def reflected (d : Model Four) (k : Mirror) (s : World n Four) :=
  rotate d hu (symmetry k ((rotate d hu).symm s))

theorem reflected_rotate (d : Model Four) (k : Mirror) (s : World n Four) :
    reflected hu d k (rotate d hu s) = rotate d hu (symmetry k s) := by
  rw [reflected,Equiv.symm_apply_apply]

theorem reflected_involutive (d : Model Four) (k : Mirror) :
    Function.Involutive (reflected hu d k) := by
  intro w
  obtain ⟨s,rfl⟩ := (rotate d hu).surjective w
  rw [reflected_rotate,reflected_rotate,symmetry_involutive k s]

theorem reflected_fixed (d : Model Four) (s : World n Four) :
    (∀ k, reflected hu d k (rotate d hu s) = rotate d hu s) ↔ Fixed s := by
  unfold Fixed
  simp only [reflected_rotate,Equiv.apply_eq_iff_eq]

theorem rotate_energy (d : Model ι) (s : World n ι) : energy d (rotate d hu s) = energy d s :=
  GaugeU.energy_invariant d (axisGauge hu) 0 s

theorem reflected_energy (c : Couplings) (b : Mode) (q : ℝ) (k : Mirror) (s : World n Four) :
    energy (quartet c b q) (reflected hu (quartet c b q) k s) = energy (quartet c b q) s := by
  obtain ⟨p,rfl⟩ := (rotate (quartet c b q) hu).surjective s
  rw [reflected_rotate,rotate_energy,rotate_energy,LockU.energy_invariant]

theorem rotated_motion (d : Model ι) (z : ℝ → World n ι) :
    Motion d ((rotate d hu) ∘ z) ↔ Motion d z :=
  GaugeU.motion_iff d (vEnergy_smooth d) (axisGauge hu) 0 z

theorem conjugate_property {X : Type} (P : (ℝ → X) → Prop) (e : X ≃ X) (T : X → X)
    (he : ∀ z, P (e ∘ z) ↔ P z) (ht : ∀ z, P z → P (fun t => T (z t)))
    (z : ℝ → X) (hz : P z) : P ((fun x => e (T (e.symm x))) ∘ z) := by
  apply (he (fun t => T (e.symm (z t)))).mpr
  apply ht (e.symm ∘ z)
  rw [← he (e.symm ∘ z)]
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using hz

theorem reflected_motion {c : Couplings} {b : Mode} {q : ℝ} (k : Mirror)
    {z : ℝ → World n Four} (hz : Motion (quartet c b q) z) :
    Motion (quartet c b q) (reflected hu (quartet c b q) k ∘ z) :=
  conjugate_property (Motion (quartet c b q)) (rotate (quartet c b q) hu) (symmetry k)
    (rotated_motion hu (quartet c b q)) (fun _ hw => motion_transform k hw) z hz

theorem reflected_initial {c : Couplings} {b : Mode} {q : ℝ}
    {z : ℝ → World n Four} (hz : Motion (quartet c b q) z) (t₀ : ℝ) :
    (∀ k, reflected hu (quartet c b q) k (z t₀) = z t₀) ↔
    (∀ t k, reflected hu (quartet c b q) k (z t) = z t) := by
  refine ⟨fun h t k => ?_,fun h => h _⟩
  exact (initial_fixed hz (fun _ hw => reflected_motion hu k hw) t₀).mp (h k) t

theorem rotated_certificate {c : Couplings} {b : Mode} {q t₀ : ℝ} {w : RadialState n}
    {r : ℝ → RadialState n} (hr : Solves c b q r) (hi : r t₀ = w) :
    let d := quartet c b q
    Certified d (rotate d hu (toWorld w)) t₀ (rotate d hu ∘ toWorld ∘ r) :=
  gauge_certified _ (axisGauge hu) 0 (radial_certificate hr hi)

theorem rotated_radial (c : Couplings) (b : Mode) (q : ℝ) (w : RadialState n) (t₀ : ℝ) :
    let d := quartet c b q
    ∃! z : ℝ → World n Four, Certified d (rotate d hu (toWorld w)) t₀ z ∧
      ∃ r : ℝ → RadialState n, r t₀ = w ∧ Solves c b q r ∧
        ∀ t, z t = rotate d hu (toWorld (r t)) ∧ (∀ k, reflected hu d k (z t) = z t) ∧
         (z t).1.1.1 = fluxFreeLinks u ∧ (z t).1.1.2 = rotatedBox u (r t).2.2.1 ∧
         (z t).2.1.1 = 0 ∧ (z t).2.1.2 = rotatedBox u (r t).2.2.2 ∧
         (z t).1.2.1 = (r t).2.1.1 ∧ (z t).2.2 = (r t).2.1.2 ∧
         detector (z t) = localJoin u (r t).1.1 (r t).1.2 := by
  let d := quartet c b q
  obtain ⟨r,⟨hi,hr⟩,_⟩ := radial_global c b q w t₀
  have hc := rotated_certificate hu hr hi
  refine ⟨_,⟨hc,r,hi,hr,?_⟩,fun y h => hc.unique y h.1.start h.1.evolves⟩
  intro t
  obtain ⟨hU,hφ,hE,hπ,ha,he⟩ := rotated_bosons d hu (toWorld (r t))
    (r t).2.2.1 (r t).2.2.2 rfl rfl rfl rfl
  exact ⟨rfl,(reflected_fixed hu d _).mpr (lock_in_fix _),hU,hφ,hE,hπ,ha,he,
    rotated_detector d hu (r t)⟩

end SeedCore.V5.Product
