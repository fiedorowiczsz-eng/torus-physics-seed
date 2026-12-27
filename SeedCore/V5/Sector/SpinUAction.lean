import SeedCore.V5.Sector.SpinUAlgebra

/-!
# Działanie na pełnej przestrzeni fazowej SU(2) × ℝ

W szczególności zachowane są iloczyn pędów, nawias ramy, pole powierzchni
spinowej i liczba cząstek. Więz nieabelowy przekształca się przez sprzężenie.
-/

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
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

variable {ι : Type} {n : Fin 3 → ℕ}

/-- Zmiana znaków oddziaływań zmieniających chiralność.
Ładunki abelowe, orientacje i wagi pozostają bez zmian. -/
def reverseModel (d : Model ι) : Model ι :=
  { d with c := { d.c with m := -d.c.m, r := -d.c.r, gY := -d.c.gY } }

theorem reverse_y (d : Model ι) (i : ι) : (reverseModel d).y i = -d.y i :=
  neg_mul _ _

theorem reverse_sq (d : Model ι) : reverseModel (reverseModel d) = d := by
  simp [reverseModel]

theorem reverse_eq {d : Model ι} (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0) :
    reverseModel d = d := by
  unfold reverseModel
  rw [show -d.c.m = d.c.m by simp [hm], show -d.c.r = d.c.r by simp [hr],
    show -d.c.gY = d.c.gY by simp [hy]]

def reflLinks (U : Links n) : Links n := fun a x => reflect (U a x)

def reflScalar (Φ : Scalar n) : Scalar n := fun x => reflectC (Φ x)

def reflSpin (X : DoubletField n) : DoubletField n := fun x => twist (X x)

theorem reflSpin_sq (X : DoubletField n) : reflSpin (reflSpin X) = X :=
  funext fun _ => twist_sq _

theorem reflSpin_area (X Y : DoubletField n) : spinArea (reflSpin X) (reflSpin Y) =
    spinArea X Y := by simp only [spinArea_apply, reflSpin, twist_inner]

def reflMom : Mom n →L[ℝ] Mom n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (fun a x => reflectC (p.1 a x), reflScalar p.2)
      map_add' := by
        intro p q
        exact Prod.ext (funext fun a => funext fun x =>
          map_add reflectC (p.1 a x) (q.1 a x))
          (funext fun x => map_add reflectC (p.2 x) (q.2 x))
      map_smul' := by
        intro c p
        exact Prod.ext (funext fun a => funext fun x => map_smul reflectC c (p.1 a x))
          (funext fun x => map_smul reflectC c (p.2 x)) }

theorem reflMom_apply (p : Mom n) : reflMom p =
    (fun a x => reflectC (p.1 a x), reflScalar p.2) := rfl

theorem reflMom_sq (p : Mom n) : reflMom (reflMom p) = p := by
  exact Prod.ext (funext fun a => funext fun x => reflectC_sq (p.1 a x))
    (funext fun x => reflectC_sq (p.2 x))

theorem reflMom_metric (p q : Mom n) : metric (reflMom p) (reflMom q) = metric p q := by
  simp only [metric_apply, momentumForm, reflMom_apply, reflScalar, reflectC_val, reflect_pair]

theorem reflMom_bracket (p q : Mom n) :
    frameBracket (reflMom p) (reflMom q) = reflMom (frameBracket p q) := by
  apply Prod.ext
  · funext a x
    exact bracket_gauge Z_unitary _ _
  · exact funext fun _ => (map_zero reflectC).symm

variable [Fintype ι]

def reflConfig : Config n ι →L[ℝ] Config n ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ((reflLinks w.1.1, reflScalar w.1.2), w.2.1, fun i => reflSpin (w.2.2 i))
      map_add' := by
        intro w v
        refine Prod.ext (Prod.ext ?_ (funext fun x => map_add reflectC (w.1.2 x) (v.1.2 x)))
          (Prod.ext rfl (funext fun i => funext fun x => map_add twist (w.2.2 i x) (v.2.2 i x)))
        funext a x
        change reflect (w.1.1 a x + v.1.1 a x) = reflect (w.1.1 a x) + reflect (v.1.1 a x)
        simp only [reflect, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c w
        refine Prod.ext (Prod.ext ?_ (funext fun x => map_smul reflectC c (w.1.2 x)))
          (Prod.ext rfl (funext fun i => funext fun x => map_smul twist c (w.2.2 i x)))
        funext a x
        change reflect (c • w.1.1 a x) = c • reflect (w.1.1 a x)
        simp only [reflect, Matrix.mul_smul, Matrix.smul_mul] }

theorem reflConfig_apply (w : Config n ι) : reflConfig w =
    ((reflLinks w.1.1, reflScalar w.1.2), w.2.1, fun i => reflSpin (w.2.2 i)) := rfl

theorem reflConfig_sq (w : Config n ι) : reflConfig (reflConfig w) = w := by
  exact Prod.ext
    (Prod.ext (funext fun a => funext fun x => reflect_sq (w.1.1 a x))
      (funext fun x => reflectC_sq (w.1.2 x)))
    (Prod.ext rfl (funext fun i => reflSpin_sq (w.2.2 i)))

/-- Pełna transformacja fazowa. Obie zmienne czynnika ℝ pozostają bez zmian. -/
def sigma : World n ι →L[ℝ] World n ι :=
  reflConfig.prodMap (reflMom.prodMap (ContinuousLinearMap.id ℝ _))

theorem sigma_apply (s : World n ι) : sigma s = (reflConfig s.1, reflMom s.2.1, s.2.2) := rfl

theorem sigma_sq (s : World n ι) : sigma (sigma s) = s := by
  simp only [sigma_apply, reflConfig_sq, reflMom_sq]

theorem involution : Function.Involutive (sigma (n := n) (ι := ι)) := sigma_sq

theorem reflConfig_push (w : Config n ι) (p : Mom n) :
    push (reflConfig w) (reflMom p) = reflConfig (push w p) := by
  exact Prod.ext
    (Prod.ext (funext fun a => funext fun x => reflect_speed (w.1.1 a x) (p.1 a x)) rfl)
    (Prod.ext rfl (funext fun _ => funext fun _ => (map_zero twist).symm))

theorem sigma_valid {s : World n ι} (hs : valid s) : valid (sigma s) := by
  intro a x
  have he := isUnitaryMat_mul (isUnitaryMat_mul Z_unitary (adjoint_unitary (hs a x)))
    (isUnitaryMat_conjTranspose Z_unitary)
  refine ⟨he.1, he.2, ?_⟩
  change Matrix.det (reflect (s.1.1.1 a x)) = 1
  rw [reflect, Matrix.det_mul, Matrix.det_mul, (hs a x).2.2, mul_one, ← Matrix.det_mul,
    Z_unitary.2, Matrix.det_one]

theorem sigma_valid_iff (s : World n ι) : valid (sigma s) ↔ valid s := by
  exact ⟨fun h => sigma_sq s ▸ sigma_valid h, sigma_valid⟩

theorem sigma_particles (d : Model ι) (s : World n ι) :
    particles d (sigma s) = particles d s := by
  simp only [particles, sigma_apply, reflConfig_apply, number, reflSpin, twist_density]

theorem refl_linksAt (d : Model ι) (w : Config n ι) (i : ι) :
    linksAt d (reflConfig w) i = reflLinks (linksAt d w i) := by
  funext a x
  exact (reflect_smul _ _).symm

variable [∀ a, NeZero (n a)]

theorem sigma_gaussR (d : Model ι) (s : World n ι) (x : Sites n) :
    gaussR d (sigma s) x = gaussR d s x := by
  simp only [gaussR, sigma_apply, reflConfig_apply, reflSpin, twist_density]

theorem sigma_gaussSU (d : Model ι) (s : World n ι) (x : Sites n) :
    gaussSU d (sigma s) x = reflect (gaussSU d s x) := by
  have hb (A B : Color) : bracket (reflectC A) (reflectC B) = reflectC (bracket A B) :=
    bracket_gauge Z_unitary A B
  simp only [gaussSU, sigma_apply, reflConfig_apply, reflMom_apply, reflScalar, reflSpin,
    hb, twist_charge, covDivE, reflLinks, reflectC_val, ← reflect_dagger, ← reflect_mul]
  simp only [reflect, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul]

theorem sigma_law {d : Model ι} {s : World n ι} (h : Law d s) : Law d (sigma s) := by
  refine ⟨fun x => ?_, fun x => (sigma_gaussR d s x).trans (h.2 x)⟩
  rw [sigma_gaussSU, h.1 x]
  simp [reflect]

theorem sigma_law_iff (d : Model ι) (s : World n ι) : Law d (sigma s) ↔ Law d s := by
  exact ⟨fun h => sigma_sq s ▸ sigma_law h, sigma_law⟩

end SeedCore.V5.SpinU
