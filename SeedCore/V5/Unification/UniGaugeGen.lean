import SeedCore.V5.Unification.UniMomentSU
import SeedCore.V5.Unification.UniMomentR
import SeedCore.V5.Unification.GaugeUMotion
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

theorem colour_path (d : Model ι) {s : World n ι} (h : valid s) (K : Scalar n) :
    ∃ g : ℝ → Gauge n, g 0 = gUnit ∧
      HasDerivAt (fun t => transform d (g t) 0 s) (embedDir s (suAxis h K)) 0 := by
  choose Γ h0 hu hd using fun x => generator_curve (K x)
  let g : ℝ → Gauge n := fun t => ⟨fun x => Γ x t, fun x => hu x t⟩
  have ha (x : Sites n) (A : Color) :
      HasDerivAt (fun t => adj ((g t).unitary x) A) (bracket (K x) A) 0 :=
    adj_rate (fun t => adjoint_unitary (hu x t)) (h0 x) (hd x) A
  refine ⟨g,Subtype.ext (funext h0),?_⟩
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
    · refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
      · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
          orbit_link_rate (h0 x) (h0 (after a x)) (hd x) (hd (after a x))
            (adjoint_unitary (h a x))
      · exact hasDerivAt_pi.mpr fun x => ha x (s.1.1.2 x)
    · refine (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_const _ _,?_⟩
      simp only [transform,transformConfig,matterFrame_zero]
      exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun x =>
        orbit_spin_rate (hd x) (s.1.2.2 i x)
  · refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_const _ _⟩
    exact (derivative_prod_iff _ _ _).mpr
      ⟨hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => ha x (s.2.1.1 a x),
       hasDerivAt_pi.mpr fun x => ha x (s.2.1.2 x)⟩

theorem additive_phase_rate (q u : ℝ) :
    HasDerivAt (fun t : ℝ => fourierPhase (q * (t * u))) (Complex.I * (↑(q * u) : ℂ)) 0 := by
  have he := ((hasDerivAt_id' (0 : ℝ)).mul_const u).const_mul q
  have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 he
  refine (hr.mul_const Complex.I).cexp.congr_deriv ?_
  simp [mul_comm]

theorem real_path (d : Model ι) (s : World n ι) (h : Sites n → ℝ) :
    HasDerivAt (fun t : ℝ => transform d gUnit (t • h) s)
      (embedDir s (realAxis d s h)) 0 := by
  have hz : (embedDir s (realAxis d s h)).1.1 = 0 := by
    refine Prod.ext ?_ rfl
    funext a x
    simp [embedDir,realAxis,linkSpeed]
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_const _ _⟩
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · rw [hz]
    exact hasDerivAt_const _ _
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => ?_
    have he := ((hasDerivAt_id' (0 : ℝ)).mul_const (h (after a x))).sub
      ((hasDerivAt_id' (0 : ℝ)).mul_const (h x))
    exact (he.const_add (s.1.2.1 a x)).congr_deriv (by
      simp [embedDir,realAxis,gradientR])
  · refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun x => ?_
    simp only [transform,transformConfig,matterFrame,gUnit,actSpinor_smul,actSpinor_one,
      Pi.smul_apply,smul_eq_mul]
    exact (additive_phase_rate (d.Q i) (h x)).smul_const (s.1.2.2 i x)

theorem noether_work_su (d : Model ι) {s : World n ι} (h : valid s)
    {X : Dir n ι} (he : Canonical d s X) (K : Scalar n) :
    form d s X (suAxis h K) = 0 := by
  obtain ⟨g,hg,hd⟩ := colour_path d h K
  have hw := he _ _ (by rw [hg,transform_unit]) (fun t => valid_transform d (g t) 0 h) hd
  simp only [energy_invariant] at hw
  exact hw.unique (hasDerivAt_const _ _)

theorem noether_work_real (d : Model ι) {s : World n ι} (hu : valid s)
    {X : Dir n ι} (he : Canonical d s X) (h : Sites n → ℝ) :
    form d s X (realAxis d s h) = 0 := by
  have hw := he _ _ (by rw [zero_smul,transform_unit])
    (fun t => valid_transform d gUnit (t • h) hu) (real_path d s h)
  simp only [energy_invariant] at hw
  exact hw.unique (hasDerivAt_const _ _)

end SeedCore.V5.Product
