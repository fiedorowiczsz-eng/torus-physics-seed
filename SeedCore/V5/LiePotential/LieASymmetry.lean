import SeedCore.V5.LiePotential.LieAUniform
import SeedCore.V5.LiePotential.LieAGrading
import SeedCore.V5.LiePotential.LieAProjection
import SeedCore.V5.LiePotential.LieAFlow

/-!
# Inwolucja pełnej przestrzeni fazowej

Półobrót koloru sprzęgamy z inwolucją spinu. Obie operacje są kanoniczne
i pozostawiają energię bez zmian. Punkty stałe mają osiowe A, E, Φ, Π.
Stała wartość Higgsa wymaga jeszcze bilansu źródeł.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (axis axis_square algebra_centralizer)

variable {n : Fin 3 → ℕ} {u : SeedPair} {c : Couplings} {q : ℝ}

theorem halfTurn_involutive (hu : normSq u = 1) (K : Color) :
    adj (seed_unitary hu) (adj (seed_unitary hu) K) = K := by
  apply Subtype.ext
  change blochHiggs u * (blochHiggs u * K.val * (blochHiggs u)ᴴ) * (blochHiggs u)ᴴ = _
  rw [blochHiggs_hermitian, ← Matrix.mul_assoc, ← Matrix.mul_assoc, axis_square hu,
    Matrix.one_mul, Matrix.mul_assoc, axis_square hu, Matrix.mul_one]

theorem halfTurn_fixed_iff (hu : normSq u = 1) (K : Color) :
    adj (seed_unitary hu) K = K ↔ K = axis u K.val • fromSeed u := by
  constructor
  · intro h
    have hc : K.val * blochHiggs u = blochHiggs u * K.val := by
      have hh := congrArg (fun D : Color => D.val * blochHiggs u) h
      change blochHiggs u * K.val * (blochHiggs u)ᴴ * blochHiggs u = _ at hh
      rw [blochHiggs_hermitian, Matrix.mul_assoc (blochHiggs u * K.val), axis_square hu,
        Matrix.mul_one] at hh
      exact hh.symm
    have he := (algebra_centralizer hu K.property).mp hc
    rw [Complex.coe_smul] at he
    exact Subtype.ext he
  · intro h
    exact (congrArg (adj (seed_unitary hu)) h).trans ((halfTurn_fixed hu _).trans h.symm)

def AxialPair (u : SeedPair) (p : Mom n) : Prop :=
  (∀ a x, p.1 a x = axis u (p.1 a x).val • fromSeed u) ∧
  ∀ x, p.2 x = axis u (p.2 x).val • fromSeed u

theorem rotateMom_fixed_iff (hu : normSq u = 1) (p : Mom n) :
    rotateMom (seed_unitary hu) p = p ↔ AxialPair u p := by
  simp only [rotateMom_apply, Prod.ext_iff, funext_iff, halfTurn_fixed_iff hu,
    AxialPair]

variable [∀ a, NeZero (n a)]

theorem orbit_equivariant (L : Space n →L[ℝ] Space n)
    (h : ∀ s, L (vector c q s) = vector c q (L s)) (s : Space n) (t : ℝ) :
    orbit c q (L s) t = L (orbit c q s t) := by
  have hh : Dynamics c q (fun a => L (orbit c q s a)) := fun a =>
    (L.hasFDerivAt.comp_hasDerivAt a ((orbit_spec c q s).2 a)).congr_deriv (h _)
  exact congrFun (hh.eq_orbit (s := L s) (by rw [orbit_zero])).symm t

theorem orbit_rotate {G : Mat2} (h : IsUnitaryMat G) (c : Couplings) (q : ℝ)
    (s : Space n) (t : ℝ) :
    orbit c q (rotate h s) t = rotate h (orbit c q s t) :=
  orbit_equivariant _ (vector_rotate h c q) s t

namespace Grading

variable (T : Grading n c)

def spinMap : DoubletField n →L[ℝ] DoubletField n :=
  LinearMap.toContinuousLinearMap
    { toFun := T.spinChange
      map_add' := fun X Y => funext fun x => map_add (T.atSite x) (X x) (Y x)
      map_smul' := fun t X => funext fun x =>
        map_smul ((T.atSite x).restrictScalars ℝ) t (X x) }

def spinSymmetry (u : SeedPair) : DoubletField n →L[ℝ] DoubletField n :=
  (rotateSpin (blochHiggs u)).comp T.spinMap

theorem spin_apply (u : SeedPair) (Ψ : DoubletField n) (x : Sites n) :
    T.spinSymmetry u Ψ x = isoActSpinor (blochHiggs u) (T.atSite x (Ψ x)) := rfl

theorem spin_involution (hu : normSq u = 1) (Ψ : DoubletField n) :
    T.spinSymmetry u (T.spinSymmetry u Ψ) = Ψ := by
  funext x
  rw [spin_apply, spin_apply, isospin, ← actSpinor_mul, axis_square hu, actSpinor_one]
  exact congrFun (T.twice Ψ) x

theorem spin_inner (hu : normSq u = 1) (Ψ X : DoubletField n) (x : Sites n) :
    jrInner (T.spinSymmetry u Ψ x) (T.spinSymmetry u X x) = jrInner (Ψ x) (X x) := by
  rw [spin_apply, spin_apply, jrInner_unitary (seed_unitary hu), T.inner]

def symmetry (hu : normSq u = 1) : Space n →L[ℝ] Space n :=
  ((rotateMom (seed_unitary hu)).prodMap (T.spinSymmetry u)).prodMap (rotateMom (seed_unitary hu))

theorem symmetry_apply (hu : normSq u = 1) (s : Space n) :
    T.symmetry hu s = ((rotateMom (seed_unitary hu) s.1.1, T.spinSymmetry u s.1.2),
      rotateMom (seed_unitary hu) s.2) := rfl

theorem involution (hu : normSq u = 1) : Function.Involutive (T.symmetry hu) := by
  have h (p : Mom n) :
      rotateMom (seed_unitary hu) (rotateMom (seed_unitary hu) p) = p :=
    Prod.ext (funext fun a => funext fun x => halfTurn_involutive hu (p.1 a x))
      (funext fun x => halfTurn_involutive hu (p.2 x))
  intro s
  exact Prod.ext (Prod.ext (h _) (T.spin_involution hu _)) (h _)

theorem fixed_iff (hu : normSq u = 1) (s : Space n) :
    T.symmetry hu s = s ↔
      (AxialPair u s.1.1 ∧ T.spinSymmetry u s.1.2 = s.1.2) ∧ AxialPair u s.2 := by
  rw [symmetry_apply, Prod.ext_iff, Prod.ext_iff]
  exact and_congr (and_congr (rotateMom_fixed_iff hu _) Iff.rfl) (rotateMom_fixed_iff hu _)

theorem preserves_symp (hu : normSq u = 1) (X Y : Space n) :
    symp (T.symmetry hu X) (T.symmetry hu Y) = symp X Y := by
  simp only [symp, symmetry_apply, metric_rotate, spinArea_apply, spin_inner T hu]

theorem preserves_energy (hu : normSq u = 1) (q : ℝ) (s : Space n) :
    energy c q (T.symmetry hu s) = energy c q s := by
  change energy c q (rotate (seed_unitary hu) ((s.1.1,T.spinChange s.1.2),s.2)) = _
  rw [energy_rotate]
  exact congrArg (fun d => kinetic s.2 + (magEnergy s.1.1.1 +
    (spatial (links q s.1.1.1) s.1.1.2 + quartic c s.1.1.2 + d)))
      (T.matter_eq (bundled q s.1))

theorem orbit_symmetry (hu : normSq u = 1) (q : ℝ) (s : Space n) (t : ℝ) :
    orbit c q (T.symmetry hu s) t = T.symmetry hu (orbit c q s t) :=
  orbit_equivariant _ (vector_equivariant _ (T.preserves_symp hu) (T.preserves_energy hu q)) s t

theorem fixed_orbit (hu : normSq u = 1) (q : ℝ) {s : Space n}
    (hs : T.symmetry hu s = s) (t : ℝ) :
    T.symmetry hu (orbit c q s t) = orbit c q s t := by
  rw [← T.orbit_symmetry, hs]

end Grading
end SeedCore.V5.LieA
