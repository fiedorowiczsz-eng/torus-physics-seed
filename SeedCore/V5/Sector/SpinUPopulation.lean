import SeedCore.V5.Sector.SpinUInitial

/-!
# Oddzielna obsada obu linii w każdym smaku

Rzut na składowe koloru daje dwa prawa ciągłości, ponieważ obie macierze
projekcji są stabilizowane przez rzeczywiste łącza efektywne.
Dodatnia norma całego pola nie wystarczałaby do tego wniosku.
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

/-- Dwa projektory ortogonalne (1 ± σ₃)/2. -/
def lineProbe (j : Fin 2) : Mat2 := (2 : ℝ)⁻¹ • (1 + pol j • Z)

theorem lineProbe_matrix (j : Fin 2) :
    lineProbe j = if j = 0 then diag₂ 1 0 else diag₂ 0 1 := by
  rw [lineProbe, Z_matrix]
  ext u v : 2
  fin_cases j <;> fin_cases u <;> fin_cases v <;>
    norm_num [diag₂, pol, Matrix.one_apply, Complex.real_smul]

theorem lineProbe_herm (j : Fin 2) : (lineProbe j)ᴴ = lineProbe j := by
  simp only [lineProbe, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, star_trivial, Z_herm]

theorem lineProbe_comm (j : Fin 2) {M : Mat2} (he : M * Z = Z * M) :
    M * lineProbe j = lineProbe j * M := by
  simp only [lineProbe, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_one, he]

theorem lineProbe_eval (X : IsoSpinor) (j : Fin 2) :
    (jrInner X (isoActSpinor (lineProbe j) X)).re = diracDensity (X j) := by
  have hn (p : DiracSpinor) : diracInner p 0 = 0 := by simp [diracInner, pairInner]
  fin_cases j <;> simp [lineProbe_matrix, jrInner, Fin.sum_univ_two, diag₂,
    actSpinor_apply, hn, diracInner_self]

variable {n : Fin 3 → ℕ} {ι : Type}

/-- Liczba jednej linii koloru w ustalonym smaku, bez wspólnej wagi. -/
def population (s : World n ι) (i : ι) (j : Fin 2) : ℝ :=
  ∑ x, diracDensity (s.1.2.2 i x j)

theorem effective_unitary {s : World n ι} (hv : valid s) (d : Model ι) (i : ι)
    (a : Fin 3) (x : Sites n) : IsUnitaryMat (linksAt d s.1 i a x) := by
  let z := gridLink (d.Q i) s.1.2.1 a x
  have he : star z * z = 1 := gridLink_unit _ _ _ _
  have hf : z * star z = 1 := (mul_comm _ _).trans he
  change IsUnitaryMat (star z • s.1.1.1 a x)
  simp only [IsUnitaryMat, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, he, hf, one_smul, (hv a x).1, (hv a x).2.1, and_self]

variable [Fintype ι] [∀ a, NeZero (n a)] {d : Model ι} {z : ℝ → World n ι}

/-- Równanie ciągłości dla wybranego koloru i smaku. Osiowość jest
potrzebna tylko w rozpatrywanej chwili. -/
theorem line_continuity (hy : d.c.gY = 0) (hz : Motion d z) (t : ℝ)
    (hv : valid (z t)) (hs : Sector (z t)) (i : ι) (j : Fin 2) (x : Sites n) :
    HasDerivAt (fun u => diracDensity ((z u).1.2.2 i x j))
      (-divergence (jrCurrent (lineProbe j) d.c.r
        (linksAt d (z t).1 i) ((z t).1.2.2 i)) x) t := by
  have hu := effective_unitary hv d i
  have hl (a : Fin 3) (y : Sites n) :
      linksAt d (z t).1 i a y * lineProbe j * (linksAt d (z t).1 i a y)ᴴ = lineProbe j := by
    have hc := (reflect_iff (linksAt d (z t).1 i a y)).mp
      (congrFun (congrFun (hs.effective_links_fixed d i) a) y)
    rw [lineProbe_comm j hc, Matrix.mul_assoc, (hu a y).2, Matrix.mul_one]
  have hc (y : Sites n) :
      lineProbe j * ((z t).1.1.2 y).val = ((z t).1.1.2 y).val * lineProbe j := by
    apply Eq.symm
    apply lineProbe_comm
    exact (reflect_iff _).mp (congrArg Subtype.val ((reflectC_iff _).mpr (hs.higgs y)))
  have hb := ((derivative_prod_iff _ _ _).mp (hz t)).1
  have hf := ((derivative_prod_iff _ _ _).mp hb).2
  have hd := ((derivative_prod_iff _ _ _).mp hf).2
  have hx : HasDerivAt (fun u => (z u).1.2.2 i x) ((-Complex.I) • spinH d (z t).1 i x) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) x
  rw [spinH, op, Pi.add_apply, onsiteY, Model.y, hy, zero_mul, Complex.ofReal_zero,
    zero_smul, add_zero] at hx
  have hr := (iso_deriv_iff.mpr hx).observable (lineProbe_herm j)
  simp only [lineProbe_eval] at hr
  exact hr.congr_deriv (eq_neg_of_add_eq_zero_left
    (jrCurrent_stabilizer_continuity (lineProbe_herm j) d.c.m d.c.r 0 _ hu hl
      (asMatrices (z t).1.1.2) (fun y => herm _) hc ((z t).1.2.2 i) x))

/-- Wniosek wyłącznie z danych początkowych. Obie liczby są zachowane
oddzielnie, także dla zmiennych w czasie faz i dynamicznego Higgsa. -/
theorem population_constant (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (hz : Motion d z) (hv : valid (z 0)) (hs : Sector (z 0)) (i : ι) (j : Fin 2) (t : ℝ) :
    population (z t) i j = population (z 0) i j := by
  refine fixed_on_line (f := fun u => population (z u) i j) (fun u => ?_) t 0
  have he := (aligned_by_initial hm hr hy hz hs u).1
  have hh := valid_from_higgs (higgs_motion hz) hv u
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    line_continuity hy hz u hh he i j x).congr_deriv ?_
  rw [Finset.sum_neg_distrib, divergence_sum, neg_zero]

end SeedCore.V5.SpinU
