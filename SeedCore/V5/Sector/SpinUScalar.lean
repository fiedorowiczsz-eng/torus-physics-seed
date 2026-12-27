import SeedCore.V5.Unification.UniLocal
import SeedCore.V5.Unification.UniSmooth

/-!
# Skalarna pochodna energii całego modelu

Zależność energii każdego smaku od Φ jest afiniczna. Liczymy obie postaci
Yukawy jednocześnie, korzystając z wariacji części bozonowej z 36A.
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

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem onsiteY_energy (b : Mode) (y : ℝ) (K : Color) (X : IsoSpinor) :
    (jrInner X (onsiteY b y K X)).re = sourceY b y X K := by
  rw [onsiteY, jrInner_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  rfl

theorem matter_split (d : Model ι) (w : Config n ι) (i : ι) :
    matterTerm d w i =
      jrEnergy d.c.m d.c.r 0 (linksAt d w i) 0 (w.2.2 i) +
      ∑ x, sourceY d.mode (d.y i) (w.2.2 i x) (w.1.2 x) := by
  have he (x : Sites n) : jrDiracH d.c.m d.c.r 0 (linksAt d w i) (asMatrices w.1.2)
      (w.2.2 i) x = jrDiracH d.c.m d.c.r 0 (linksAt d w i) 0 (w.2.2 i) x := by
    simp only [jrDiracH_hopping, onsite, Complex.ofReal_zero, zero_smul]
  simp only [matterTerm, spinH, op, Pi.add_apply, he, jrInner_add, Complex.add_re,
    onsiteY_energy, Finset.sum_add_distrib, jrEnergy]

theorem source_shift (b : Mode) (y : ℝ) (X : IsoSpinor) (A K : Color) (t : ℝ) :
    sourceY b y X (A + t • K) = sourceY b y X A + t * sourceY b y X K := by
  simp only [sourceY, Submodule.coe_add, Submodule.coe_smul, ← Complex.coe_smul t,
    actSpinor_add, actSpinor_smul, jrInner_add, jrInner_smul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

def vary (w : Config n ι) (x : Sites n) (K : Color) (t : ℝ) : Config n ι :=
  ((w.1.1, w.1.2 + t • (scalarTest x K).2), w.2)

omit [∀ a, NeZero (n a)] in
theorem vary_zero (w : Config n ι) (x : Sites n) (K : Color) : vary w x K 0 = w := by
  simp [vary]

theorem vary_matter (d : Model ι) (w : Config n ι) (i : ι) (x : Sites n) (K : Color) (t : ℝ) :
    matterTerm d (vary w x K t) i = matterTerm d w i +
      t * sourceY d.mode (d.y i) (w.2.2 i x) K := by
  have he : (∑ u, sourceY d.mode (d.y i) (w.2.2 i u) ((scalarTest x K).2 u)) =
      sourceY d.mode (d.y i) (w.2.2 i x) K := by
    rw [Finset.sum_eq_single x]
    · simp [scalarTest]
    · intro u _ hu
      simp [scalarTest, hu, sourceY, jrInner, actSpinor_apply, diracInner, pairInner]
    · simp
  simp only [matter_split, vary, linksAt, Pi.add_apply, Pi.smul_apply, source_shift,
    Finset.sum_add_distrib, ← Finset.mul_sum, he, add_assoc]

variable [Fintype ι]

omit [∀ a, NeZero (n a)] in
theorem vary_rate (w : Config n ι) (x : Sites n) (K : Color) :
    HasDerivAt (vary w x K) (push w (scalarTest x K)) 0 := by
  have he : push w (scalarTest x K) = ((0,(scalarTest x K).2),0,0) := by
    simp [push_apply, scalarTest, linkSpeed]
    rfl
  rw [he]
  have h : HasDerivAt (fun t : ℝ => w.1.2 + t • (scalarTest x K).2)
      (scalarTest x K).2 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).smul_const (scalarTest x K).2).const_add w.1.2).congr_deriv ?_
    exact one_smul ℝ _
  exact ((hasDerivAt_const _ _).prodMk h).prodMk (hasDerivAt_const _ _)

/-- Testujemy prawdziwą różniczkę energii w dowolnym kierunku K, nie
ograniczając łączy ani pozostałych pól. -/
theorem scalar_force_pair (d : Model ι) (w : Config n ι) (x : Sites n) (K : Color) :
    trPair ((forceU d w).2 x).val K.val = phiRHS d w x K := by
  have hm : HasDerivAt (fun t => ∑ i, matterTerm d (vary w x K t) i)
      (∑ i, sourceY d.mode (d.y i) (w.2.2 i x) K) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
    simp only [vary_matter]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const
      (sourceY d.mode (d.y i) (w.2.2 i x) K)).const_add (matterTerm d w i))
  have hd := (scalar_bosonic_rate d.c (bare w) x K).add (hm.const_mul d.weight)
  have hv := (vEnergy_deriv d (vary w x K 0)).comp_hasDerivAt 0 (vary_rate w x K)
  have he := hv.unique hd
  rw [vary_zero] at he
  rw [← scalarTest_pair, forceU_pair, phiRHS]
  refine (congrArg (fun a : ℝ => -a) he).trans ?_
  dsimp only [bare]
  ring

/-- Trzy konsekwencje pełnych równań używane przy projekcji radialnej. -/
def HiggsPath (d : Model ι) (z : ℝ → World n ι) : Prop :=
  ∀ t,
    (∀ a x, HasDerivAt (fun u => (z u).1.1.1 a x)
      (linkSpeed ((z t).1.1.1 a x) ((z t).2.1.1 a x)) t) ∧
    (∀ x, HasDerivAt (fun u => (z u).1.1.2 x) ((z t).2.1.2 x) t) ∧
    (∀ x (K : Color), HasDerivAt (fun u => trPair ((z u).2.1.2 x).val K.val)
      (phiRHS d (z t).1 x K) t)

variable {d : Model ι} {z : ℝ → World n ι}

theorem higgs_local (hz : LocalSystem d z) : HiggsPath d z := by
  intro t
  obtain ⟨hu,hφ,_,_,_,hπ,_⟩ := hz t
  exact ⟨hu,hφ,hπ⟩

theorem higgs_motion (hz : Motion d z) : HiggsPath d z := by
  intro t
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp (hz t)
  obtain ⟨hb,_⟩ := (derivative_prod_iff _ _ _).mp hw
  obtain ⟨hu,hφ⟩ := (derivative_prod_iff _ _ _).mp hb
  obtain ⟨hm,_⟩ := (derivative_prod_iff _ _ _).mp hp
  obtain ⟨_,hπ⟩ := (derivative_prod_iff _ _ _).mp hm
  refine ⟨fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a), hasDerivAt_pi.mp hφ, ?_⟩
  intro x K
  rw [← scalar_force_pair]
  exact trPair_deriv_iff.mp (hasDerivAt_pi.mp hπ x) K

end SeedCore.V5.SpinU
