import SeedCore.V5.YangMills.B1RestrictTraceSmooth
import SeedCore.V5.YangMills.B1RestrictCanonical
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Gładkość sprzężeń poza osią

Do argumentu o jednoznaczności używamy przestrzeni wszystkich macierzy.
Ogólne lematy współrzędnościowe nie nakładają równań pól ani warunków SU(2).
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


open scoped Matrix.Norms.Elementwise

namespace Regular

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

theorem matrix {f : X → Mat2} :
    ContDiff ℝ k f ↔ ∀ i j, ContDiff ℝ k (fun x => f x i j) := by
  constructor
  · intro h i j
    let L : Mat2 →ₗ[ℝ] ℂ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact L.toContinuousLinearMap.contDiff.comp h
  · intro h
    let L : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Mat2 :=
      { toFun := fun g => Matrix.of g
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hh : ContDiff ℝ k (fun x i j => f x i j) :=
      contDiff_pi.mpr fun i => contDiff_pi.mpr (h i)
    exact L.toContinuousLinearMap.contDiff.comp hh

theorem matrix_rate {f : ℝ → Mat2} {d : Mat2} {t : ℝ} (h : MRate f d t) :
    HasDerivAt f d t := by
  let L : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Mat2 :=
    { toFun := fun g => Matrix.of g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hh : HasDerivAt (fun x i j => f x i j) (fun i j => d i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh

theorem conj {f : X → ℂ} (h : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x => star (f x)) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h

theorem product {f g : X → Mat2} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x => f x * g x) := by
  refine matrix.mpr fun i j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun a _ => (matrix.mp hf i a).mul (matrix.mp hg a j)

theorem adj {f : X → Mat2} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x => (f x)ᴴ) :=
  matrix.mpr fun i j => conj (matrix.mp hf j i)

theorem colour {f g : X → Mat2} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x => colourPair (f x) (g x)) := by
  have hh := matrix.mp (product hf hg)
  simp only [colourPair, Matrix.trace_fin_two]
  exact (Complex.reCLM.contDiff.comp ((hh 0 0).add (hh 1 1))).div_const 2

theorem pair {f g : X → SeedPair} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x => pairInner (f x) (g x)) :=
  ((conj hf.fst).mul hg.fst).add ((conj hf.snd).mul hg.snd)

theorem inner {f g : X → IsoSpinor} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x => jrInner (f x) (g x)) := by
  refine ContDiff.sum fun i _ => ?_
  have hh := contDiff_pi.mp hf i
  have hi := contDiff_pi.mp hg i
  exact (pair hh.fst hi.fst).add (pair hh.snd hi.snd)

theorem linear {f : X → SeedPair} (hf : ContDiff ℝ k f) (a b c d : ℂ) :
    ContDiff ℝ k (fun x => linearStep a b c d (f x)) :=
  ContDiff.prodMk ((contDiff_const.mul hf.fst).add (contDiff_const.mul hf.snd))
    ((contDiff_const.mul hf.fst).add (contDiff_const.mul hf.snd))

theorem sigma {f : X → SeedPair} (hf : ContDiff ℝ k f) (a : Fin 3) :
    ContDiff ℝ k (fun x => pauli a (f x)) := by
  fin_cases a <;> exact linear hf _ _ _ _

theorem act {f : X → Mat2} {g : X → Fin 2 → SeedPair}
    (hf : ContDiff ℝ k f) (hg : ∀ i, ContDiff ℝ k (fun x => g x i)) (i : Fin 2) :
    ContDiff ℝ k (fun x => isoActPair (f x) (g x) i) := by
  simp only [isoActPair]
  exact ContDiff.prodMk (ContDiff.sum fun j _ => (matrix.mp hf i j).mul (hg j).fst)
    (ContDiff.sum fun j _ => (matrix.mp hf i j).mul (hg j).snd)

end Regular

end SeedCore.V5.B1Restrict
