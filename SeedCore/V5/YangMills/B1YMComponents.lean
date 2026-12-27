import SeedCore.V5.YangMills.B1YMHiggsForce
import SeedCore.V5.YangMills.B1YMElectricForce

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

/-! Równoważny układ lokalny. Występują w nim tylko skończone działania
na polach oraz pochodne po czasie. Pola E i Π są określone przez
projekcje na każdy kierunek koloru. Regularność składowych wektorowych
wynika z regularności tych projekcji. -/

theorem trPair_deriv_iff {p : ℝ → Color} {v : Color} {t : ℝ} :
    HasDerivAt p v t ↔
      ∀ K : Color, HasDerivAt (fun u => trPair (p u).val K.val) (trPair v.val K.val) t := by
  constructor
  · intro hd K
    have h := trPair_rate (color_deriv_iff.mp hd) (hasDerivAt_const t K.val)
    refine h.congr_deriv ?_
    simp [trPair]
  · intro h
    let e := (Module.finBasis ℝ Color).equivFun.toContinuousLinearEquiv
    have he : HasDerivAt (fun u => e (p u)) (e v) t := by
      refine hasDerivAt_pi.mpr fun i => ?_
      let f : Color →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
      let K := colorDual.symm f
      have hk (A : Color) : trPair A.val K.val = e A i := by
        rw [trPair_comm,← colorDual_apply]
        change colorDual (colorDual.symm f) A = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
        rfl
      have hi := h K
      simp only [hk] at hi
      exact hi
    have hi := e.symm.hasFDerivAt.comp_hasDerivAt t he
    change HasDerivAt (fun u => e.symm (e (p u))) (e.symm (e v)) t at hi
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hi

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def electricRHS (c : Couplings) (w : Fields n) (a : Fin 3) (x : Sites n) (K : Color) : ℝ :=
  magneticForce w.1 a x K + linkResponse w.1 w.2.1 a x K + jrCurrent K.val c.r w.1 w.2.2 a x

def higgsRHS (c : Couplings) (w : Fields n) (x : Sites n) (K : Color) : ℝ :=
  trPair (adjointLaplacian w.1 w.2.1 x) K.val -
    4 * c.lam * (trPair (w.2.1 x).val (w.2.1 x).val - c.v ^ 2) *
      trPair (w.2.1 x).val K.val - yukawaSource c (w.2.2 x) K

theorem electricRHS_eq (c : Couplings) (w : Fields n) (a : Fin 3) (x : Sites n) (K : Color) :
    electricRHS c w a x K = trPair ((force c w).1 a x).val K.val := by
  rw [electric_source,electric_bosonic_slope]
  rfl

theorem higgsRHS_eq (c : Couplings) (w : Fields n) (x : Sites n) (K : Color) :
    higgsRHS c w x K = trPair ((force c w).2 x).val K.val :=
  (scalar_force_local c w x K).symm

/-- Pięć równań lokalnych. Ani równania zachowania, ani ograniczenia
zakresu trajektorii nie stanowią części definicji. -/
def LocalDynamics (c : Couplings) (z : ℝ → Phase n) : Prop :=
  jrEvolution c.m c.r c.gY (fun t => (z t).1.1)
    (fun t => asMatrices (z t).1.2.1) (fun t => (z t).1.2.2) ∧
  ∀ t,
    (∀ a x, HasDerivAt (fun u => (z u).1.1 a x)
      (linkSpeed ((z t).1.1 a x) ((z t).2.1 a x)) t) ∧
    (∀ x, HasDerivAt (fun u => (z u).1.2.1 x) ((z t).2.2 x) t) ∧
    (∀ a x (K : Color), HasDerivAt (fun u => trPair ((z u).2.1 a x).val K.val)
      (electricRHS c (z t).1 a x K) t) ∧
    (∀ x (K : Color), HasDerivAt (fun u => trPair ((z u).2.2 x).val K.val)
      (higgsRHS c (z t).1 x K) t)

theorem local_dynamics_iff (c : Couplings) (z : ℝ → Phase n) :
    LocalDynamics c z ↔ Evolves c z := by
  unfold LocalDynamics
  simp only [electricRHS_eq,higgsRHS_eq,← trPair_deriv_iff]
  constructor
  · rintro ⟨hψ,h⟩ t
    obtain ⟨hU,hΦ,hE,hP⟩ := h t
    refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
    · refine (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_pi.mpr (fun a =>
        hasDerivAt_pi.mpr (hU a)),?_⟩
      exact (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_pi.mpr hΦ,
        hasDerivAt_pi.mpr fun x => iso_deriv_iff.mp (hψ t x)⟩
    · exact (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_pi.mpr (fun a =>
        hasDerivAt_pi.mpr (hE a)),hasDerivAt_pi.mpr hP⟩
  · intro hd
    refine ⟨evolves_jr hd,fun t => ?_⟩
    obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp (hd t)
    obtain ⟨hU,hr⟩ := (derivative_prod_iff _ _ _).mp hw
    obtain ⟨hE,hP⟩ := (derivative_prod_iff _ _ _).mp hp
    exact ⟨fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp hU a),
      hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp hr).1,
      fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp hE a),hasDerivAt_pi.mp hP⟩

end SeedCore.V5.B1YM
