import SeedCore.V5.LiePotential.LieAHamilton
import SeedCore.V5.LiePotential.LieADifferential
import SeedCore.V5.YangMills.B1YMGauge

/-!
# Globalna symetria koloru

Jeden wspólny obrót unitarny działa na całym liniowym układzie.
Nie wymaga wyboru logarytmu ani małości krzywizny. Obejmuje SU(2)
i półobrót Hᵤ używany w konstrukcji podprzestrzeni niezmienniczych.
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

variable {n : Fin 3 → ℕ} {G : Mat2}

def rotateMom (h : IsUnitaryMat G) : Mom n →L[ℝ] Mom n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (fun a x => adjMap h (p.1 a x), fun x => adjMap h (p.2 x))
      map_add' := fun p d => Prod.ext (funext fun a => funext fun x =>
        map_add (adjMap h) (p.1 a x) (d.1 a x)) (funext fun x =>
          map_add (adjMap h) (p.2 x) (d.2 x))
      map_smul' := fun t p => Prod.ext (funext fun a => funext fun x =>
        map_smul (adjMap h) t (p.1 a x)) (funext fun x => map_smul (adjMap h) t (p.2 x)) }

def rotateSpin (G : Mat2) : DoubletField n →L[ℝ] DoubletField n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Ψ x => isoTensor G (Ψ x)
      map_add' := fun Ψ X => funext fun x => map_add (isoTensor G) (Ψ x) (X x)
      map_smul' := fun t Ψ => funext fun x => map_smul (isoTensor G) t (Ψ x) }

def rotate (h : IsUnitaryMat G) : Space n →L[ℝ] Space n :=
  ((rotateMom h).prodMap (rotateSpin G)).prodMap (rotateMom h)

theorem rotateMom_apply (h : IsUnitaryMat G) (p : Mom n) :
    rotateMom h p = (fun a x => adj h (p.1 a x), fun x => adj h (p.2 x)) := rfl

theorem rotateSpin_apply (G : Mat2) (Ψ : DoubletField n) (x : Sites n) :
    rotateSpin G Ψ x = isoActSpinor G (Ψ x) := rfl

theorem rotate_apply (h : IsUnitaryMat G) (s : Space n) :
    rotate h s = ((rotateMom h s.1.1, rotateSpin G s.1.2), rotateMom h s.2) := rfl

theorem rotate_inverse (h : IsUnitaryMat G) (s : Space n) :
    rotate (isUnitaryMat_conjTranspose h) (rotate h s) = s := by
  have hp (p : Mom n) : rotateMom (isUnitaryMat_conjTranspose h) (rotateMom h p) = p :=
    Prod.ext (funext fun a => funext fun x => adj_inverse h (p.1 a x))
      (funext fun x => adj_inverse h (p.2 x))
  refine Prod.ext (Prod.ext (hp _) ?_) (hp _)
  change rotateSpin Gᴴ (rotateSpin G s.1.2) = s.1.2
  funext x
  rw [rotateSpin_apply, rotateSpin_apply, ← actSpinor_mul, h.1, actSpinor_one]

theorem metric_rotate (h : IsUnitaryMat G) (p d : Mom n) :
    metric (rotateMom h p) (rotateMom h d) = metric p d := by
  simp only [metric_apply, momentumForm, rotateMom_apply, adj, trPair_conjugate h]

theorem symp_rotate (h : IsUnitaryMat G) (X Y : Space n) :
    symp (rotate h X) (rotate h Y) = symp X Y := by
  simp only [symp, rotate_apply, metric_rotate, spinArea_apply, rotateSpin_apply,
    jrInner_unitary h]

variable [∀ a, NeZero (n a)]

theorem links_rotate (h : IsUnitaryMat G) (q : ℝ) (p : Mom n) :
    links q (rotateMom h p).1 =
      nonAbelianGaugeTransform (fun _ => G) (links q p.1) :=
  funext fun a => funext fun x => transport_adj h q (p.1 a x)

theorem fieldFlux_rotate (h : IsUnitaryMat G) (p : Mom n) (a b : Fin 3) (x : Sites n) :
    fieldFlux (rotateMom h p).1 a b x = adj h (fieldFlux p.1 a b x) := by
  change fieldFlux (fun i y => adjMap h (p.1 i y)) a b x = adjMap h (fieldFlux p.1 a b x)
  simp only [fieldFlux, map_sub, map_add]

theorem magEnergy_rotate (h : IsUnitaryMat G) (p : Mom n) :
    magEnergy (rotateMom h p).1 = magEnergy p.1 := by
  simp only [magEnergy, fieldFlux_rotate, colorMetric_apply, adj, trPair_conjugate h]

theorem coupling_rotate (h : IsUnitaryMat G) (c : Couplings) (q : ℝ) (w : Config n) :
    couplingEnergy c (bundled q (rotateMom h w.1, rotateSpin G w.2)) =
      couplingEnergy c (bundled q w) := by
  let W := bundled q (rotateMom h w.1, rotateSpin G w.2)
  have he : W.1 = nonAbelianGaugeTransform (fun _ => G) (links q w.1.1) :=
    links_rotate h q _
  have hs : spatial W.1 W.2.1 = spatial (links q w.1.1) w.1.2 := by
    have H (a : Fin 3) (x : Sites n) :
        covariantDiff W.1 W.2.1 a x = G * covariantDiff (links q w.1.1) w.1.2 a x * Gᴴ := by
      rw [he]
      simp only [W, bundled, rotateMom_apply, covariantDiff, nonAbelianGaugeTransform, adj,
        conjugate_dagger, conjugate_product h, conjugate_difference]
    simp only [spatial, H, conjugate_dagger, trPair_conjugate h]
  have hv : quartic c W.2.1 = quartic c w.1.2 := by
    simp only [W, bundled, rotateMom_apply, quartic, adj, trPair_conjugate h]
  have hm : matter c W = matter c (bundled q w) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hd : dirac c W x = isoActSpinor G (dirac c (bundled q w) x) := by
      rw [dirac, he]
      exact jrDiracH_su2_gauge_covariant c.m c.r c.gY (fun _ => G) (fun _ => h)
        (links q w.1.1) (asMatrices w.1.2) w.2 x
    change (jrInner (isoActSpinor G (w.2 x)) (dirac c W x)).re = _
    rw [hd, jrInner_unitary h]
    rfl
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hs hv) hm

theorem energy_rotate (h : IsUnitaryMat G) (c : Couplings) (q : ℝ) (s : Space n) :
    energy c q (rotate h s) = energy c q s := by
  simp only [energy, potentialEnergy, kinetic, rotate_apply, metric_rotate, magEnergy_rotate,
    coupling_rotate h c q s.1]

/-- Kryterium symetrii liniowej. Zachowanie formy na przestrzeni o tym
samym skończonym wymiarze zapewnia odwracalność automatycznie. -/
theorem vector_equivariant {c : Couplings} {q : ℝ} (L : Space n →L[ℝ] Space n)
    (hω : ∀ X Y, symp (L X) (L Y) = symp X Y)
    (hH : ∀ s, energy c q (L s) = energy c q s) (s : Space n) :
    L (vector c q s) = vector c q (L s) := by
  have hi : Function.Injective L := by
    intro X Y e
    apply symp_nondegenerate
    intro Z
    rw [← hω, ← hω Y, e]
  have hi' : Function.Injective L.toLinearMap := hi
  have hs : Function.Surjective L := LinearMap.surjective_of_injective hi'
  apply (hamilton_iff _ _ _ _).mp
  intro Z
  obtain ⟨Y,rfl⟩ := hs Z
  have he := (hamilton_iff c q s _).mpr rfl Y
  rw [hω]
  simpa only [map_add, map_smul] using
    (show HasDerivAt (fun a : ℝ => energy c q (L (s + a • Y))) (symp (vector c q s) Y) 0 from
      by simp only [hH]; exact he)

theorem vector_rotate (h : IsUnitaryMat G) (c : Couplings) (q : ℝ) (s : Space n) :
    rotate h (vector c q s) = vector c q (rotate h s) :=
  vector_equivariant (rotate h) (symp_rotate h) (energy_rotate h c q) s

end SeedCore.V5.LieA
