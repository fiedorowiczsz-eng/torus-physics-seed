import SeedCore.V5.YangMills.B1YMMetric

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Warstwa JR. Funkcje energii i operatora są dokładnie funkcjami v4.
Lematy o regularności obejmują równoczesną zmienność wszystkich pól.
Różniczka po spinorze zostaje obliczona przy zamrożonym tle. -/

open scoped ENat

def isoTensor : Mat2 →L[ℝ] IsoSpinor →L[ℝ] IsoSpinor :=
  let b := LinearMap.mk₂ ℝ isoActSpinor actSpinor_add
    (by
      intro c M X
      simpa only [Complex.coe_smul] using actSpinor_smul (c : ℂ) M X)
    (by
      intro M X Y
      funext i
      simp only [actSpinor_apply, Pi.add_apply, smul_add]
      abel)
    (by
      intro c M X
      funext i
      simp only [actSpinor_apply, Pi.smul_apply, smul_add, smul_comm c])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

theorem isoTensor_apply (M : Mat2) (X : IsoSpinor) :
    isoTensor M X = isoActSpinor M X := rfl

theorem isoAct_complex (M : Mat2) (X : IsoSpinor) (c : ℂ) :
    isoActSpinor M (c • X) = c • isoActSpinor M X := by
  funext i
  simp only [actSpinor_apply, Pi.smul_apply, smul_add, smul_comm c]

def spinMap {F : DiracSpinor → DiracSpinor} (hF : SpinLinear F) :
    IsoSpinor →L[ℝ] IsoSpinor :=
  LinearMap.toContinuousLinearMap
    { toFun := onSpin F
      map_add' := by
        intro X Y
        funext i
        change F (X i + Y i) = F (X i) + F (Y i)
        simpa only [one_smul] using hF 1 1 (X i) (Y i)
      map_smul' := by
        intro c X
        funext i
        change F (c • X i) = c • F (X i)
        simpa only [zero_smul,add_zero,Complex.coe_smul] using hF (c : ℂ) 0 (X i) (X i) }

def jrReal : IsoSpinor →L[ℝ] IsoSpinor →L[ℝ] ℝ :=
  continuousPair <| LinearMap.mk₂ ℝ (fun X Y : IsoSpinor => (jrInner X Y).re)
    (by
      intro X Y W
      rw [← jrInner_conj W, jrInner_add, star_add, jrInner_conj, jrInner_conj, Complex.add_re])
    (by
      intro c X Y
      rw [← jrInner_conj Y, ← Complex.coe_smul, jrInner_smul, star_mul', jrInner_conj]
      simp)
    (by intro X Y W; rw [jrInner_add, Complex.add_re])
    (by intro c X Y; rw [← Complex.coe_smul, jrInner_smul]; simp)

def daggerMap : Mat2 →L[ℝ] Mat2 :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c M => by rw [conjTranspose_smul, star_trivial, RingHom.id_apply] }

theorem iso_deriv_iff {X : ℝ → IsoSpinor} {v : IsoSpinor} {t : ℝ} :
    IsoDeriv X v t ↔ HasDerivAt X v t :=
  (forall_congr' fun _ => SpinDeriv.iff_vector).trans hasDerivAt_pi.symm

variable {n : Fin 3 → ℕ}

def asMatrices (Φ : Scalar n) : Sites n → Mat2 := fun x => (Φ x).val

def number (Ψ : DoubletField n) : ℝ := ∑ x, jrDensity (Ψ x)

theorem number_nonneg (Ψ : DoubletField n) : 0 ≤ number Ψ :=
  Finset.sum_nonneg fun _ _ => jrDensity_nonneg _

theorem number_bound (Ψ : DoubletField n) : ‖Ψ‖ ≤ Real.sqrt (number Ψ) := by
  have hn (x : Sites n) (i : Fin 2) : 0 ≤ diracDensity (Ψ x i) := by
    unfold diracDensity normSq
    positivity
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun x =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  exact (norm_le_pi_norm (fun y => Ψ y i) x).trans
    ((field_bound (fun y => Ψ y i)).trans (Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun y _ => Finset.single_le_sum (fun j _ => hn y j) (Finset.mem_univ i))))

theorem number_smooth {k : WithTop ℕ∞} :
    ContDiff ℝ k (number (n := n)) := by
  have he (Ψ : DoubletField n) : number Ψ = ∑ x, jrReal (Ψ x) (Ψ x) := by
    unfold number
    exact Finset.sum_congr rfl fun x _ => by
      change jrDensity (Ψ x) = (jrInner (Ψ x) (Ψ x)).re
      rw [jrInner_self, Complex.ofReal_re]
  rw [funext he]
  have hψ (x : Sites n) : ContDiff ℝ k (fun Ψ : DoubletField n => Ψ x) := by fun_prop
  exact ContDiff.sum fun x _ => (jrReal.contDiff.comp (hψ x)).clm_apply (hψ x)

variable [∀ a, NeZero (n a)]

/-- Operator Jackiwa–Rebbiego z SEED. -/
def dirac (c : Couplings) (w : Fields n) : DoubletField n :=
  jrDiracH c.m c.r c.gY w.1 (asMatrices w.2.1) w.2.2

def matter (c : Couplings) (w : Fields n) : ℝ :=
  jrEnergy c.m c.r c.gY w.1 (asMatrices w.2.1) w.2.2

theorem dirac_smooth (c : Couplings) {k : WithTop ℕ∞} :
    ContDiff ℝ k (dirac (n := n) c) := by
  have hu (a : Fin 3) (y : Sites n) : ContDiff ℝ k (fun w : Fields n => w.1 a y) := by
    fun_prop
  have hψ (y : Sites n) : ContDiff ℝ k (fun w : Fields n => w.2.2 y) := by fun_prop
  have hφ (y : Sites n) : ContDiff ℝ k (fun w : Fields n => asMatrices w.2.1 y) :=
    colorSpace.subtypeL.contDiff.comp
      (show ContDiff ℝ k (fun w : Fields n => w.2.1 y) by fun_prop)
  refine contDiff_pi.mpr fun x => ?_
  simp only [dirac, jrDiracH_hopping, onsite]
  refine ContDiff.add (ContDiff.add ?_ ?_) (ContDiff.const_smul ((2 : ℂ)⁻¹) ?_)
  · exact ContDiff.const_smul ((c.m + 3*c.r : ℝ) : ℂ) ((spinMap betaSpin_linear).contDiff.comp (hψ x))
  · exact ContDiff.const_smul (c.gY : ℂ)
      ((isoTensor.contDiff.comp (hφ x)).clm_apply ((spinMap axial_linear).contDiff.comp (hψ x)))
  refine ContDiff.sum fun a _ => ContDiff.add ?_ ?_
  · exact (isoTensor.contDiff.comp (hu a x)).clm_apply
      ((spinMap (hop_linear c.r 1 a)).contDiff.comp (hψ (after a x)))
  · exact (isoTensor.contDiff.comp (daggerMap.contDiff.comp (hu a (before a x)))).clm_apply
      ((spinMap (hop_linear c.r (-1) a)).contDiff.comp (hψ (before a x)))

theorem matter_smooth (c : Couplings) {k : WithTop ℕ∞} :
    ContDiff ℝ k (matter (n := n) c) := by
  change ContDiff ℝ k (fun w : Fields n => ∑ x, jrReal (w.2.2 x) (dirac c w x))
  refine ContDiff.sum fun x _ => ContDiff.clm_apply ?_ (contDiff_pi.mp (dirac_smooth c) x)
  exact jrReal.contDiff.comp (show ContDiff ℝ k (fun w : Fields n => w.2.2 x) by fun_prop)

/-- Pełna różniczka energii fermionów po spinorze. -/
theorem matter_frozen_rate (c : Couplings) (U : Links n) (Φ : Scalar n)
    {Ψ : ℝ → DoubletField n} {v : DoubletField n} {t : ℝ} (hd : HasDerivAt Ψ v t) :
    HasDerivAt (fun s => matter c (U,Φ,Ψ s))
      (2 * ∑ x, (jrInner (v x) (dirac c (U,Φ,Ψ t) x)).re) t := by
  let H := jrDiracH c.m c.r c.gY U (asMatrices Φ)
  have hv : ∀ x, IsoDeriv (fun s => Ψ s x) (v x) t :=
    fun x => iso_deriv_iff.mpr (hasDerivAt_pi.mp hd x)
  have hs : HasDerivAt (fun s => ∑ x, jrInner (Ψ s x) (H (Ψ s) x))
      (∑ x, (jrInner (v x) (H (Ψ t) x) + jrInner (Ψ t x) (H v x))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (hv x).inner (jrDeriv_frozen c.m c.r c.gY U (asMatrices Φ) hv x)
  have hh : (∑ x, jrInner (Ψ t x) (H v x)) = ∑ x, jrInner (H (Ψ t) x) (v x) :=
    jrDiracH_hermitian c.m c.r c.gY U (asMatrices Φ) (fun x => herm (Φ x)) (Ψ t) v
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hs
  rw [Finset.sum_add_distrib, hh] at he
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.add_re, Complex.re_sum] at he
  refine he.congr_deriv ?_
  rw [two_mul]
  refine congrArg₂ (fun x y : ℝ => x+y) rfl ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← jrInner_conj, Complex.star_def, Complex.conj_re]
  rfl

end SeedCore.V5.B1YM
