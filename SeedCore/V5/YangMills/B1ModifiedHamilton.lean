import SeedCore.V5.YangMills.B1Perturbation

/-!
Derivation from the same nondegenerate closed form as the original
system. A gauge invariant correction does no work along gauge generators.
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
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Change

variable {n : Fin 3 → ℕ}

open B1Restrict.Regular (C11 smooth_pair_lip compose_clm_smooth)
open Set Metric
variable [∀ a, NeZero (n a)] {P : Links n → ℝ}

def tangentVector (c : Couplings) (P : Links n → ℝ) (s : Phase n) : Variation n :=
  (s.2,(-Complex.I) • dirac c s.1,force c s.1 + delta P s.1)

theorem speed_eq (c : Couplings) (P : Links n → ℝ) (s : Phase n) :
    velocity s (tangentVector c P s) = vector c P s := by
  rw [vector,fieldsSpeed_split]
  rfl

theorem differential (c : Couplings) (hP : C11 P) {z : ℝ → Phase n} {Y : Variation n} {t : ℝ}
    (hd : HasDerivAt z (velocity (z t) Y) t) :
    HasDerivAt (fun u => energy c P (z u)) (omega (z t) (tangentVector c P (z t)) Y) t := by
  have he := hamiltonian_rate c hd
  rw [velocity_apply] at hd
  have hu := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hd).1).1
  have hf := (hP.derivative (z t).1.1).comp_hasDerivAt t hu
  refine (he.add hf).congr_deriv ?_
  change omega (z t) (dynamicsVector c (z t)) Y + fderiv ℝ P (z t).1.1 (vel (z t).1 Y.1) = _
  simp only [omega,tangentVector,dynamicsVector,map_add,_root_.add_apply,delta_pair]
  ring

def Stationary (c : Couplings) (P : Links n → ℝ) (s : Phase n) (X : Variation n) : Prop :=
  ∀ (Y : Variation n) (z : ℝ → Phase n), z 0 = s → (∀ u, Physical (z u)) →
    HasDerivAt z (velocity s Y) 0 →
    HasDerivAt (fun u => energy c P (z u)) (omega s X Y) 0

theorem stationary_iff (c : Couplings) (hP : C11 P) {s : Phase n} (hs : Physical s)
    (X : Variation n) :
    Stationary c P s X ↔ X = tangentVector c P s := by
  have test (Y : Variation n) (z : ℝ → Phase n) (hz : z 0 = s)
      (hd : HasDerivAt z (velocity s Y) 0) :
      HasDerivAt (fun u => energy c P (z u)) (omega s (tangentVector c P s) Y) 0 := by
    have hh := differential c hP (z := z) (Y := Y) (t := 0) (by rwa [hz])
    rwa [hz] at hh
  constructor
  · intro h
    apply omega_nondegenerate (s := s)
    intro Y
    obtain ⟨z,hz,hu,hd⟩ := velocity_curve hs Y
    exact (h Y z hz hu hd).unique (test Y z hz hd)
  · rintro rfl Y z hz _ hd
    exact test Y z hz hd

def Invariant (P : Links n → ℝ) : Prop :=
  ∀ (g : Gauge n) (U : Links n), P (nonAbelianGaugeTransform g.val U) = P U

theorem gauge_energy (c : Couplings) (hg : Invariant P) (g : Gauge n) (s : Phase n) :
    energy c P (gauge g s) = energy c P s := by
  rw [energy,hamiltonian_gauge,energy]
  exact congrArg (hamiltonian c s + ·) (hg g s.1.1)

theorem gauge_zero (c : Couplings) (hP : C11 P) (hg : Invariant P)
    {s : Phase n} (hu : Physical s) (K : Scalar n) :
    omega s (tangentVector c P s) (gaugeGenerator hu K) = 0 := by
  obtain ⟨g,_,hz,hd⟩ := gauge_generator_path hu K
  have h := (stationary_iff c hP hu _).mpr rfl _ (fun t => gauge (g t) s)
      hz (fun t => hu.gauge (g t)) hd
  have hc : (fun t => energy c P (gauge (g t) s)) = fun _ => energy c P s :=
    funext fun t => gauge_energy c hg (g t) s
  rw [hc] at h
  exact h.unique (hasDerivAt_const _ _)

end SeedCore.V5.B1Change
