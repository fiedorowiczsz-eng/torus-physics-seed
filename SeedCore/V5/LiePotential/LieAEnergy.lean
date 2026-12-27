import SeedCore.V5.LiePotential.LieALinks
import SeedCore.V5.LiePotential.LieACurl
import SeedCore.V5.YangMills.B1YMRegularity
import SeedCore.V5.YangMills.B1YMHamiltonian

/-!
# Jeden Hamiltonian na liniowej przestrzeni fazowej

Współrzędne stanu to (((A, Φ), Ψ), (−E, Π)). Potencjał rzeczywisty i
Higgs używają tej samej rzeczywistej przestrzeni koloru. Tylko gradient
przestrzenny Higgsa i operator JR korzystają z wykładnika. Energia
magnetyczna odczytuje bezpośrednio rzeczywiste A.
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
open scoped ENat

abbrev Config (n : Fin 3 → ℕ) := Mom n × DoubletField n
abbrev Space (n : Fin 3 → ℕ) := Config n × Mom n

variable {n : Fin 3 → ℕ}

def state (A : Potential n) (Φ : Scalar n) (Ψ : DoubletField n)
    (E : Electric n) (P : Scalar n) : Space n := (((A, Φ), Ψ), (-E, P))

def electric (s : Space n) : Electric n := -s.2.1

theorem electric_state (A : Potential n) (Φ : Scalar n) (Ψ : DoubletField n)
    (E : Electric n) (P : Scalar n) : electric (state A Φ Ψ E P) = E := neg_neg _

def bundled (q : ℝ) (w : Config n) : Fields n := (links q w.1.1, w.1.2, w.2)

theorem bundled_smooth {k : WithTop ℕ∞} (q : ℝ) : ContDiff ℝ k (bundled (n := n) q) :=
  ((links_smooth q).comp (contDiff_fst.comp contDiff_fst)).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)

variable [∀ a, NeZero (n a)]

def couplingEnergy (c : Couplings) (w : Fields n) : ℝ :=
  spatial w.1 w.2.1 + quartic c w.2.1 + matter c w

def potentialEnergy (c : Couplings) (q : ℝ) (w : Config n) : ℝ :=
  magEnergy w.1.1 + couplingEnergy c (bundled q w)

def energy (c : Couplings) (q : ℝ) (s : Space n) : ℝ :=
  kinetic s.2 + potentialEnergy c q s.1

theorem energy_formula (c : Couplings) (q : ℝ) (A : Potential n) (Φ : Scalar n)
    (Ψ : DoubletField n) (E : Electric n) (P : Scalar n) :
    energy c q (state A Φ Ψ E P) =
      kinetic (E, P) + (magEnergy A + (spatial (links q A) Φ + quartic c Φ +
        jrEnergy c.m c.r c.gY (links q A) (asMatrices Φ) Ψ)) := by
  have hk : kinetic (-E, P) = kinetic (E, P) := by
    simp only [kinetic, metric_apply, momentumForm, Pi.neg_apply, Submodule.coe_neg,
      trPair, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact congrArg (· + potentialEnergy c q ((A, Φ), Ψ)) hk

theorem couplingEnergy_smooth (c : Couplings) {k : WithTop ℕ∞} :
    ContDiff ℝ k (couplingEnergy (n := n) c) :=
  (spatial_smooth.add ((quartic_smooth c).comp (contDiff_fst.comp contDiff_snd))).add
    (matter_smooth c)

theorem potentialEnergy_smooth (c : Couplings) (q : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (potentialEnergy (n := n) c q) :=
  (magEnergy_smooth.comp (contDiff_fst.comp contDiff_fst)).add
    ((couplingEnergy_smooth c).comp (bundled_smooth q))

omit [∀ a, NeZero (n a)] in
theorem kinetic_smooth {k : WithTop ℕ∞} :
    ContDiff ℝ k (kinetic (n := n)) := by
  have hp (f : Mom n → Color) (hf : ContDiff ℝ k f) :
      ContDiff ℝ k (fun p => trPair (f p).val (f p).val) :=
    pair_smooth (colorSpace.subtypeL.contDiff.comp hf) (colorSpace.subtypeL.contDiff.comp hf)
  change ContDiff ℝ k (fun p : Mom n => momentumForm p p / 2)
  unfold momentumForm
  refine ContDiff.div_const (ContDiff.add
    (ContDiff.sum fun a _ => ContDiff.sum fun x _ => hp (fun p => p.1 a x) ?_)
    (ContDiff.sum fun x _ => hp (fun p => p.2 x) ?_)) 2
  all_goals fun_prop

theorem energy_smooth (c : Couplings) (q : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (energy (n := n) c q) :=
  (kinetic_smooth.comp contDiff_snd).add
    ((potentialEnergy_smooth c q).comp contDiff_fst)

theorem potentialEnergy_deriv (c : Couplings) (q : ℝ) (w : Config n) :
    HasFDerivAt (potentialEnergy c q) (fderiv ℝ (potentialEnergy c q) w) w :=
  ((potentialEnergy_smooth c q (k := 1)).differentiable one_ne_zero w).hasFDerivAt

/-- Ujemny gradient po obu położeniach przy ustalonym dublecie. -/
def momentumRate (c : Couplings) (q : ℝ) (w : Config n) : Mom n :=
  -momentumDual.symm ((fderiv ℝ (potentialEnergy c q) w).comp
    (ContinuousLinearMap.inl ℝ (Mom n) (DoubletField n)))

theorem momentumRate_pair (c : Couplings) (q : ℝ) (w : Config n) (D : Mom n) :
    metric (momentumRate c q w) D = -fderiv ℝ (potentialEnergy c q) w (D, 0) := by
  change momentumDual (momentumRate c q w) D = _
  rw [momentumRate, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem momentumRate_smooth (c : Couplings) (q : ℝ) :
    ContDiff ℝ 1 (momentumRate (n := n) c q) :=
  differential_force_smooth (X := Config n) (Y := Mom n) momentumDual
    (potentialEnergy_smooth c q) (fun _ => ContinuousLinearMap.inl ℝ (Mom n) (DoubletField n))
    (fun _ => contDiff_const)

def spinRate (c : Couplings) (q : ℝ) (w : Config n) : DoubletField n :=
  (-Complex.I) • dirac c (bundled q w)

/-- Pięć składowych: A' = −E, Φ' = Π, równanie JR oraz (−E', Π'). -/
def vector (c : Couplings) (q : ℝ) (s : Space n) : Space n :=
  ((s.2, spinRate c q s.1), momentumRate c q s.1)

theorem vector_smooth (c : Couplings) (q : ℝ) : ContDiff ℝ 1 (vector (n := n) c q) :=
  (contDiff_snd.prodMk (ContDiff.const_smul (-Complex.I)
    ((dirac_smooth c).comp ((bundled_smooth q).comp contDiff_fst)))).prodMk
    ((momentumRate_smooth c q).comp contDiff_fst)

def Dynamics (c : Couplings) (q : ℝ) (z : ℝ → Space n) : Prop :=
  ∀ t, HasDerivAt z (vector c q (z t)) t

theorem Dynamics.jr {c : Couplings} {q : ℝ} {z : ℝ → Space n} (hd : Dynamics c q z) :
    jrEvolution c.m c.r c.gY (fun t => links q (z t).1.1.1)
      (fun t => asMatrices (z t).1.1.2) (fun t => (z t).1.2) := by
  intro t x
  have h := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (hd t)).1).2
  exact iso_deriv_iff.mpr (hasDerivAt_pi.mp h x)

end SeedCore.V5.LieA
