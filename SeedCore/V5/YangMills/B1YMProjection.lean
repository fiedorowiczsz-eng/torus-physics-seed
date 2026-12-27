import SeedCore.V5.YangMills.B1YMFlux
import SeedCore.V5.YangMills.B1YMSources

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

/-! Kontrola normalizacji na osi Higgsa. Projekcja to tożsamość
kinematyczna, bez twierdzenia o domknięciu dynamiki w stabilizatorze. -/

variable {n : Fin 3 → ℕ}

def component (K : Scalar n) (E : Electric n) : LinkArray n :=
  fun a x => trPair (E a x).val (K x).val

theorem seed_length {u : SeedPair} (hu : normSq u = 1) :
    trPair (fromSeed u).val (fromSeed u).val = 1 := by
  change (trace (blochHiggs u * blochHiggs u)).re / 2 = 1
  rw [blochHiggs_sq,hu]
  norm_num [Matrix.trace_fin_two]

theorem component_seed {u : SeedPair} (hu : normSq u = 1) (E : LinkArray n) :
    component (fun _ => fromSeed u) (fun a x => E a x • fromSeed u) = E := by
  funext a x
  rw [component,Submodule.coe_smul,trPair_smul_left,seed_length hu,mul_one]

variable [∀ a, NeZero (n a)]

theorem component_divergence (U : Links n) (E : Electric n) (K : Scalar n)
    (h : ∀ a x, U a x * (K (after a x)).val * (U a x)ᴴ = (K x).val) (x : Sites n) :
    trPair (covDivE U E x) (K x).val = divergence (component K E) x := by
  rw [covDivE,trPair_sum,divergence]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := h a (before a x)
  rw [after_before] at he
  rw [trPair_sub_left,trPair_incoming,he]
  rfl

theorem component_gauss (s : Phase n) (K : Scalar n)
    (h : ∀ a x, s.1.1 a x * (K (after a x)).val * (s.1.1 a x)ᴴ = (K x).val)
    (hΦ : ∀ x, bracket (K x) (s.1.2.1 x) = 0) (x : Sites n) :
    trPair (gauss s x) (K x).val =
      divergence (component K s.2.1) x - trPair (charge (s.1.2.2 x)).val (K x).val := by
  rw [gauss,trPair_sub_left,trPair_sub_left,trPair_torque,hΦ,
    component_divergence _ _ _ h]
  simp [trPair]

/-- Dla jednostkowego sprzężenia projekcja na oś ziarna jest dokładnie
wielkością jrGauss z v4 przy zerowym tle. Składowe poprzeczne E oraz
pęd Higgsa nie muszą znikać. -/
theorem gauss_on_seed (s : Phase n) {u : SeedPair} (hu : normSq u = 1)
    (A : LinkArray n) (hU : s.1.1 = embed u 1 A)
    (hΦ : s.1.2.1 = fun _ => fromSeed u) (x : Sites n) :
    trPair (gauss s x) (fromSeed u).val =
      jrGauss u 1 0 (s.1.2.2,A,component (fun _ => fromSeed u) s.2.1) x := by
  let K : Scalar n := fun _ => fromSeed u
  have hp (a : Fin 3) (y : Sites n) :
      s.1.1 a y * (K (after a y)).val * (s.1.1 a y)ᴴ = (K y).val := by
    rw [hU]
    exact (embed_stabilizes hu 1 A a y).2
  have hh (y : Sites n) : bracket (K y) (s.1.2.1 y) = 0 := by
    apply Subtype.ext
    rw [hΦ]
    simp [K,bracket]
  have hc := charge_seed u 1 (s.1.2.2 x)
  rw [one_mul] at hc
  change trPair (gauss s x) (K x).val = _
  rw [component_gauss _ _ hp hh]
  simp only [K,hc,jrGauss,Pi.zero_apply,mul_zero,sub_zero]

theorem electric_on_seed (c : Couplings) {u : SeedPair} (hu : normSq u = 1)
    (w : Fields n) (a : Fin 3) (x : Sites n) :
    trPair ((force c w).1 a x).val (fromSeed u).val =
      -fderiv ℝ (bosonic c) w (tangent w (electricTest a x (fromSeed u))) -
        jrChargeCurrent u c.r 1 w.1 w.2.2 a x := by
  rw [electric_source,jrCharge_eq_axis hu]
  simp [fromSeed]

end SeedCore.V5.B1YM
