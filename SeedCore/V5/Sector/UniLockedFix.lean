import SeedCore.V5.Sector.UniLockedForm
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

def symmetrize (Y : Dir n Four) :=
  let Z := Y + turn .x Y
  Z + turn .z Z

theorem symmetrized (Y : Dir n Four) : Invariant (symmetrize Y) := by
  let Z := Y + turn .x Y
  have h : turn .x Z = Z := by
    unfold Z
    rw [map_add, turn_twice, add_comm]
  intro k
  change turn k (Z + turn .z Z) = Z + turn .z Z
  cases k
  · rw [map_add, turn_twice, add_comm]
  · rw [map_add, ← turn_comm, h]

theorem tests_invariant (hs : Fixed s) (hX : Invariant X) (d : Model Four)
    (k : Mirror) (Y : Dir n Four) : form d s X (turn k Y) = form d s X Y := by
  simpa only [hs k,hX k] using symplectic k d s X Y

theorem symmetrized_test (hs : Fixed s) (hX : Invariant X) (d : Model Four)
    (Y : Dir n Four) : form d s X (symmetrize Y) = 4 * form d s X Y := by
  unfold symmetrize
  rw [form_add_right,tests_invariant hs hX,form_add_right,tests_invariant hs hX]
  ring

/-- The restriction to the common fixed directions is nondegenerate. -/
theorem restricted_nondegenerate (hs : Fixed s) (hX : Invariant X) (hY : Invariant Y)
    (d : Model Four) (he : ∀ Z, Invariant Z → form d s X Z = form d s Y Z) : X = Y := by
  apply form_nondegenerate (d := d) (s := s)
  intro Z
  have hh := he _ (symmetrized Z)
  rw [symmetrized_test hs hX,symmetrized_test hs hY] at hh
  linarith

theorem tangent_iff (hs : Fixed s) (hv : valid s) :
    Invariant X ↔ Fixed (embedDir s X) := by
  have he (k : Mirror) : embedDir s (turn k X) = symmetry k (embedDir s X) := by
    simpa only [hs k] using turn_tangent k s X
  constructor
  · intro h k
    rw [← he k,h k]
  · intro h k
    exact embedDir_injective hv ((he k).trans (h k))

/-- The fixed links are discrete. Every fixed tangent vector integrates
to an affine line in the physical fixed set, even at mixed central signs. -/
theorem fixed_curve (hs : Fixed s) (hv : valid s) (hX : Invariant X) :
    ∃ z : ℝ → World n Four, z 0 = s ∧ (∀ t, valid (z t)) ∧ (∀ t, Fixed (z t)) ∧
        HasDerivAt z (embedDir s X) 0 := by
  let z := fun t : ℝ => s + t • embedDir s X
  refine ⟨z,by simp [z],?_,?_,affine_path_rate _ _⟩
  · intro t a x
    have hu : (z t).1.1.1 a x = s.1.1.1 a x := by
      simp [z,embedDir,linkSpeed,link_zero hX]
    rw [hu]
    exact hv a x
  · intro t k
    unfold z
    rw [map_add,map_smul,hs k,(tangent_iff hs hv).mp hX k]

theorem fixed_derivative {z : ℝ → World n Four} {t : ℝ}
    (hs : ∀ u, Fixed (z u)) (hv : valid (z t))
    (hd : HasDerivAt z (embedDir (z t) X) t) : Invariant X := by
  apply (tangent_iff (hs t) hv).mpr
  intro k
  have eq : symmetry k ∘ z = z := funext fun u => hs u k
  have dh := (symmetry (n := n) k).hasFDerivAt.comp_hasDerivAt t hd
  rw [eq] at dh
  exact dh.unique hd

end SeedCore.V5.QuartetForm
