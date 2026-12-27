import SeedCore.V5.Unification.UniNoether
import SeedCore.V5.Unification.UniGauge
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
namespace SeedCore.V5.Product

open SeedCore.V5.GaugeU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem moving_phase {h : ℝ → ℝ} {a : ℝ} (h0 : h 0 = 0) (hd : HasDerivAt h a 0) (q : ℝ) :
    HasDerivAt (fun t => fourierPhase (q * h t)) (Complex.I * (↑(q * a) : ℂ)) 0 := by
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hd.const_mul q)
  refine (hr.mul_const Complex.I).cexp.congr_deriv ?_
  simp [h0,mul_comm]

theorem moving_spin {g : ℝ → Mat2} {h : ℝ → ℝ} {K : Color} {a : ℝ}
    (g0 : g 0 = 1) (gd : HasDerivAt g (Complex.I • K.val) 0)
    (h0 : h 0 = 0) (hd : HasDerivAt h a 0) (q : ℝ) (ψ : IsoSpinor) :
    HasDerivAt (fun t => isoActSpinor (fourierPhase (q * h t) • g t) ψ)
      (Complex.I • isoActSpinor K.val ψ + (Complex.I * (↑(q * a) : ℂ)) • ψ) 0 := by
  simp only [actSpinor_smul]
  refine ((moving_phase h0 hd q).smul (orbit_spin_rate gd ψ)).congr_deriv ?_
  simp [g0,h0,actSpinor_one,fourierPhase]

/-- Joint infinitesimal action in the identity frame. -/
theorem origin_rate (d : Model ι) {s : World n ι} (hs : valid s)
    (g : ℝ → Gauge n) (h : ℝ → Sites n → ℝ) {K : Scalar n} {p : Sites n → ℝ}
    (gu : g 0 = gUnit) (hu : h 0 = 0)
    (gd : ∀ x, HasDerivAt (fun t => (g t).val x) (Complex.I • (K x).val) 0)
    (hd : HasDerivAt h p 0) :
    HasDerivAt (fun t => transform d (g t) (h t) s)
      (embedDir s (vertical d hs K p)) 0 := by
  have g0 (x : Sites n) : (g 0).val x = 1 := by rw [gu]; rfl
  have ha (x : Sites n) (A : Color) :
      HasDerivAt (fun t => adj ((g t).unitary x) A) (bracket (K x) A) 0 :=
    adj_rate (fun t => (g t).unitary x) (g0 x) (gd x) A
  have dh := hasDerivAt_pi.mp hd
  simp only [vertical,suAxis,realAxis,Prod.mk_add_mk,zero_add,add_zero]
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
    · refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
      · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
          orbit_link_rate (g0 x) (g0 (after a x)) (gd x) (gd (after a x))
            (adjoint_unitary (hs a x))
      · exact hasDerivAt_pi.mpr fun x => ha x (s.1.1.2 x)
    · refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
      · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
          ((dh (after a x)).sub (dh x)).const_add (s.1.2.1 a x)
      · exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun x =>
          moving_spin (g0 x) (gd x) (congrFun hu x) (dh x) (d.Q i) (s.1.2.2 i x)
  · refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_const _ _⟩
    exact (derivative_prod_iff _ _ _).mpr
      ⟨hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => ha x (s.2.1.1 a x),
       hasDerivAt_pi.mpr fun x => ha x (s.2.1.2 x)⟩

end SeedCore.V5.Product
