import SeedCore.V5.YangMills.B1RestrictEscape
import SeedCore.V5.YangMills.B1RestrictTraceSmooth

/-!
# Odtworzenie pędów z trzech składowych słabych równań

Kierunki tworzą rzeczywistą bazę hermitowskich macierzy bezśladowych.
Odtworzenie różniczki pędu nie wymaga założenia jego różniczkowalności.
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

def basis (i : Fin 3) : Mat2 :=
  if i = 0 then !![0,1; 1,0] else
  if i = 1 then !![0,Complex.I; -Complex.I,0] else !![1,0; 0,-1]

theorem basis_alg (i : Fin 3) : IsSu2Alg (basis i) := by
  constructor
  · ext a b : 2
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [basis, Matrix.conjTranspose_apply]
  · fin_cases i <;> simp [basis, Matrix.trace_fin_two]

def packLinear : (Fin 3 → ℝ) →ₗ[ℝ] Mat2 :=
  { toFun := fun v => v 0 • basis 0 + v 1 • basis 1 + v 2 • basis 2
    map_add' := by
      intro v w
      simp only [Pi.add_apply, add_smul]
      abel
    map_smul' := by
      intro c v
      simp only [Pi.smul_apply, smul_add, smul_eq_mul, mul_smul, RingHom.id_apply] }

def pack : (Fin 3 → ℝ) →L[ℝ] Mat2 := packLinear.toContinuousLinearMap

theorem coordinates {M : Mat2} (hM : IsSu2Alg M) :
    colourPair (basis 0) M = (M 0 1).re ∧
    colourPair (basis 1) M = (M 0 1).im ∧
    colourPair (basis 2) M = (M 0 0).re := by
  have hh : M 1 0 = star (M 0 1) := (congrFun (congrFun hM.1 1) 0).symm
  have ht : M 1 1 = -M 0 0 := by
    have he := hM.2
    rw [Matrix.trace_fin_two] at he
    linear_combination he
  refine ⟨?_,?_,?_⟩ <;>
    simp only [colourPair, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [basis, hh, ht]

theorem pack_coordinates {M : Mat2} (hM : IsSu2Alg M) :
    pack (fun i => colourPair (basis i) M) = M := by
  have hh : M 1 0 = star (M 0 1) := (congrFun (congrFun hM.1 1) 0).symm
  have hi : (M 0 0).im = 0 := by
    have hs : star (M 0 0) = M 0 0 := congrFun (congrFun hM.1 0) 0
    have he := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at he
    linarith
  have ht : M 1 1 = -M 0 0 := by
    have he := hM.2
    rw [Matrix.trace_fin_two] at he
    linear_combination he
  obtain ⟨h₀,h₁,h₂⟩ := coordinates hM
  change colourPair (basis 0) M • basis 0 + colourPair (basis 1) M • basis 1 +
    colourPair (basis 2) M • basis 2 = M
  rw [h₀,h₁,h₂]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [basis, Complex.real_smul, hh, ht, hi]

theorem pack_rate {M : ℝ → Mat2} (hM : ∀ t, IsSu2Alg (M t))
    {d : Fin 3 → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => colourPair (basis i) (M s)) (d i) t) :
    HasDerivAt M (pack d) t := by
  have hh : HasDerivAt (fun s i => colourPair (basis i) (M s)) d t := hasDerivAt_pi.mpr h
  have he : M = fun s => pack (fun i => colourPair (basis i) (M s)) :=
    funext fun s => (pack_coordinates (hM s)).symm
  rw [he]
  exact pack.hasFDerivAt.comp_hasDerivAt t hh

variable {n : Fin 3 → ℕ}

theorem site_coordinate (x : Sites n) (K : Mat2) (P : Sites n → Mat2) :
    sitePair (siteTest x K) P = colourPair K (P x) := by
  rw [sitePair, Finset.sum_eq_single x]
  · simp [siteTest]
  · intro y _ hy
    simp [siteTest, hy, colourPair_zero_left]
  · simp

theorem edge_coordinate (a : Fin 3) (x : Sites n) (K : Mat2) (F : NonAbelianLinks n 2) :
    edgePair (edgeTest a x K) F = colourPair K (F a x) := by
  rw [edgePair, Finset.sum_eq_single a]
  · have hh : edgeTest a x K a = siteTest x K := by funext y; simp [edgeTest, siteTest]
    rw [hh,site_coordinate]
  · intro b _ hb
    simp [edgeTest, hb, sitePair, colourPair_zero_left]
  · simp

end Regular

end SeedCore.V5.B1Restrict
