import SeedCore.V5.Sector.UniLockedFix
import SeedCore.V5.Unification.UniTrajectories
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

end SeedCore.V5.Product

namespace SeedCore.V5.QuartetForm

open SeedCore.V5.Product SeedCore.V5.LockU

variable {n : Fin 3 → ℕ} {s : World n Four} {X Y : Dir n Four}

variable [∀ a, NeZero (n a)]

/-- Test the energy derivative only along physical curves contained in
the simultaneous fixed set. No equations for transverse variations. -/
def Restricted (d : Model Four) (s : World n Four) (X : Dir n Four) : Prop :=
  ∀ (Y : Dir n Four) (z : ℝ → World n Four), z 0 = s → (∀ t, valid (z t)) →
    (∀ t, Fixed (z t)) → HasDerivAt z (embedDir s Y) 0 →
    HasDerivAt (fun t => energy d (z t)) (form d s X Y) 0

theorem generator_fixed (hs : Fixed s) (hv : valid s) (c : Couplings) (b : Mode) (q : ℝ) :
    Invariant (generator (quartet c b q) s) := by
  apply (tangent_iff hs hv).mpr
  intro k
  rw [realized,← speed_transform,hs k]

/-- At fixed data the stationary equation along fixed variations is
equivalent, for a fixed velocity, to the full Hamilton equation. -/
theorem symmetric_criticality (c : Couplings) (b : Mode) (q : ℝ)
    (hs : Fixed s) (hv : valid s) (hX : Invariant X) :
    Restricted (quartet c b q) s X ↔ Canonical (quartet c b q) s X := by
  constructor
  · intro test
    apply (canonical_iff _ hv _).mpr
    apply restricted_nondegenerate hs hX (generator_fixed hs hv c b q) (quartet c b q)
    intro Y hY
    obtain ⟨z,hz,hu,hf,hd⟩ := fixed_curve hs hv hY
    exact (test Y z hz hu hf hd).unique
      (((canonical_iff (quartet c b q) hv _).mpr rfl) Y z hz hu hd)
  · intro h Y z hz hu _ hd
    exact h Y z hz hu hd

def RestrictedPath (d : Model Four) (z : ℝ → World n Four) : Prop :=
  (∀ t, valid (z t)) ∧ (∀ t, Fixed (z t)) ∧
  ∀ t, ∃ X : Dir n Four, Restricted d (z t) X ∧ HasDerivAt z (embedDir (z t) X) t

theorem admits_iff (c : Couplings) (b : Mode) (q : ℝ) (z : ℝ → World n Four) :
    RestrictedPath (quartet c b q) z ↔
      (∀ t, Fixed (z t)) ∧ HamiltonPath (quartet c b q) z := by
  constructor
  · rintro ⟨hv,hs,h⟩
    refine ⟨hs,hv,fun t => ?_⟩
    obtain ⟨X,hX,hd⟩ := h t
    have hi := fixed_derivative hs (hv t) hd
    exact ⟨X,(symmetric_criticality c b q (hs t) (hv t) hi).mp hX,hd⟩
  · rintro ⟨hs,hv,h⟩
    refine ⟨hv,hs,fun t => ?_⟩
    obtain ⟨X,hX,hd⟩ := h t
    exact ⟨X,fun Y w hw hu _ hd => hX Y w hw hu hd,hd⟩

/-- Only the single starting state is assumed fixed. This holds even
for nonconstant central signs, outside the Maxwell branch U = I. -/
theorem initial_variational_iff (c : Couplings) (b : Mode) (q : ℝ)
    (z : ℝ → World n Four) (a : ℝ) (hv : valid (z a)) (hi : Fixed (z a)) :
    Motion (quartet c b q) z ↔ RestrictedPath (quartet c b q) z := by
  rw [admits_iff,canonical_path]
  constructor
  · intro hm
    have hu : ∀ y, y a = z a → Motion (quartet c b q) y → y = z :=
      fun _ he hy => hy.equality hm he
    refine ⟨fixed_propagates hm hu hi,?_,hm⟩
    intro t j x
    rw [fixed_links_constant hm hu hi]
    exact hv j x
  · exact fun hz => hz.2.2

end SeedCore.V5.QuartetForm
