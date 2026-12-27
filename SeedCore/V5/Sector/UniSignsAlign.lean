import SeedCore.V5.Sector.UniSignsCurrent
import SeedCore.V5.Witness.PairNAlignment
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

namespace SeedCore.V5.SignLock

open SeedCore.V5.Product SeedCore.V5.Product.Flavour SeedCore.V5.SpinU SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (axis currentAligned densityAligned scalarBalanced)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q : ℝ}

variable {s : Duo n}

theorem cancel_two (x y r : ℝ) (h : 2 * r * y = x + x) : x = r * y := by linarith

theorem aligned_of_sign (i : Fin 2) {L : Links n} {X : DoubletField n}
    (hu : reflLinks L = L) (hx : sign i • reflSpin X = X) :
    currentAligned pole 0 L X := by
  intro a x K hK
  have he : jrCurrent (reflect K) 0 L X = jrCurrent K 0 L X := by
    have hg := refl_current K 0 L X
    rw [neg_zero,hu] at hg
    exact (congrArg (jrCurrent (reflect K) 0 L) hx.symm).trans
      ((scalar_current i _ _ _ _).trans hg)
  have h₁ := congrFun (congrFun (jrCurrent_linear K (reflect K) 1 1 0 L X) a) x
  have h₂ := congrFun (congrFun (jrCurrent_linear Z K (2 * axis pole K) 0 0 L X) a) x
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h₁ h₂
  rw [reflect_sum hK, h₂, he] at h₁
  change jrCurrent K 0 L X a x = axis pole K * jrCurrent Z 0 L X a x
  exact cancel_two _ _ _ h₁

theorem Shape.current (h : Shape s) (d : Model (Fin 2)) (hr : d.c.r = 0) (i : Fin 2) :
    currentAligned pole d.c.r (linksAt d s.1 i) (s.1.2.2 i) := by
  rw [hr]
  apply aligned_of_sign i
  · funext a x
    change reflect (star (gridLink (d.Q i) s.1.2.1 a x) • s.1.1.1 a x) =
      star (gridLink (d.Q i) s.1.2.1 a x) • s.1.1.1 a x
    rw [reflect_smul,(reflect_iff _).mpr (h.links a x)]
  · exact funext (h.signs i)

theorem Shape.aligned (h : Shape s) {d : Model (Fin 2)} (hr : d.c.r = 0) :
    SpinU.Aligned d s :=
  fun i => ⟨h.current d hr i,h.density i,h.orthogonal i⟩

omit [∀ a, NeZero (n a)] in
theorem Shape.branches (h : Shape s) : PairN.Split (readP s) (readD s) :=
  ⟨fun x => (h.left x).1,fun x => (h.right x).1⟩

/-- All flavours individually and also the two entries of the L5 readout.
    The input is the algebraic fixed-point condition at one time. -/
theorem propagates {d : Model (Fin 2)} (hm : d.c.m = 0) (hr : d.c.r = 0)
    (hy : d.c.gY = 0) (hv : RadialU.vacuum d.c)
    {z : ℝ → Duo n} (hz : Motion d z) (hi : mirror (z 0) = z 0) (t : ℝ) :
    Shape (z t) ∧ SpinU.Aligned d (z t) ∧
    (∀ i, scalarBalanced pole d.c.lam d.c.v (d.y i) ((z t).1.2.2 i)) ∧
    ∀ q : ℝ, ∀ u, normSq u = 1 →
      let X := join u (readP (z t)) (readD (z t))
      currentAligned u 0 (embed u q (z t).1.2.1) X ∧ densityAligned u X ∧
      scalarBalanced u d.c.lam d.c.v 0 X := by
  have h := (fixed (z t)).mp (invariant_set hm hr hy hz hi t)
  exact ⟨h,h.aligned hr,fun i => scalar_balanced hy hv _ i,
    fun q _ hu => ⟨h.branches.current hu q _,h.branches.density hu,
      (SeedCore.V5.B1Restrict.scalarBalanced_zero hu _ _ _).mpr hv⟩⟩

end SeedCore.V5.SignLock
