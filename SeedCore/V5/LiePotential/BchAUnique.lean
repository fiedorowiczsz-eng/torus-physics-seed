import SeedCore.V5.LiePotential.BchARebranch
import SeedCore.V5.LiePotential.BchAProbeLocal
import SeedCore.V5.LiePotential.BchABijection

/-!
# Jedyne ciągłe podniesienie stałej zmiany ram

Wynik na danym łączu może zależeć od wszystkich wejść. Po ustaleniu
innych wejść zmieniamy tylko jedną macierz. Ciągłość wyklucza nawet
taką zależność numeru gałęzi od pozostałych łączy.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace ContinuousLift

open Filter
open scoped Topology
open SeedCore.V5.B1Restrict (axis algebra_centralizer)
variable {q : ℝ}

theorem endpoint (hq : q ≠ 0) {G : Mat2} (hu : IsUnitaryMat G)
    {F : Color → Color} (hc : Continuous F)
    (hl : ∀ A, link q (F A) = G * link q A * Gᴴ) (A : Color) : F A = adjMap hu A := by
  let T := adjMap (isUnitaryMat_conjTranspose hu)
  have he (B : Color) : link q (T (F B)) = link q B := by
    change link q (adj (isUnitaryMat_conjTranspose hu) (F B)) = _
    rw [link_conjugate,hl,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hu.1,Matrix.one_mul,Matrix.mul_assoc,hu.1,Matrix.mul_one]
  have h : T (F A) = A := over_identity hq (T.continuous.comp hc) he A
  exact (rotation hu).symm.injective (h.trans (adj_inverse hu A).symm)

variable {n : Fin 3 → ℕ}

def inserted (A : Potential n) (i : Fin 3) (x : Sites n) (B : Color) : Potential n :=
  fun j y => if j = i ∧ y = x then B else A j y

theorem inserted_continuous (A : Potential n) (i : Fin 3) (x : Sites n) :
    Continuous (inserted A i x) := by
  refine continuous_pi fun j => continuous_pi fun y => ?_
  by_cases h : j = i ∧ y = x
  · simp only [inserted,ite_eq_left h]
    exact continuous_id
  · simp only [inserted,ite_eq_right h]
    exact continuous_const

theorem inserted_same (A : Potential n) (i : Fin 3) (x : Sites n) :
    inserted A i x (A i x) = A := by
  funext j y
  by_cases h : j = i ∧ y = x
  · obtain ⟨rfl,rfl⟩ := h
    simp [inserted]
  · simp [inserted,h]

variable [∀ i, NeZero (n i)] {g : Gauge n} {F : Potential n → Potential n}

theorem coordinate (hq : q ≠ 0) (hg : ∀ x, g.val x = g.val 0)
    (hl : ∀ A, Lifts q g A (F A)) (A : Potential n) (i : Fin 3) (x : Sites n)
    (hc : Continuous (fun B => F (inserted A i x B) i x)) :
    F A i x = adjMap (g.unitary 0) (A i x) := by
  have he (B : Color) : link q (F (inserted A i x B) i x) =
      g.val 0 * link q B * (g.val 0)ᴴ := by
    have h := congrFun (congrFun (hl (inserted A i x B)) i) x
    have ins : inserted A i x B i x = B := by simp [inserted]
    simpa only [project,nonAbelianGaugeTransform,ins,hg] using h
  have hh := endpoint hq (g.unitary 0) hc he (A i x)
  rwa [inserted_same] at hh

theorem lattice (hq : q ≠ 0) (hc : Continuous F) (hl : ∀ A, Lifts q g A (F A)) :
    (∀ x, g.val x = g.val 0) ∧ F = Displacement.rotate g := by
  have hg := (continuous_lift_iff q g).mp ⟨F,hc,hl⟩
  refine ⟨hg,?_⟩
  funext A i x
  exact coordinate hq hg hl A i x
    ((continuous_apply x).comp ((continuous_apply i).comp (hc.comp (inserted_continuous A i x))))

theorem unique_iff (hq : q ≠ 0) (g : Gauge n) :
    (∃! F : Potential n → Potential n, Continuous F ∧ ∀ A, Lifts q g A (F A)) ↔
      ∀ x, g.val x = g.val 0 := by
  constructor
  · intro h
    exact (continuous_lift_iff _ _).mp h.exists
  · intro hg
    obtain ⟨F,hc,hl⟩ := (continuous_lift_iff q g).mpr hg
    exact ⟨F,⟨hc,hl⟩,fun T ht => (lattice hq ht.1 ht.2).2.trans (lattice hq hc hl).2.symm⟩

end ContinuousLift

end SeedCore.V5.BchA
