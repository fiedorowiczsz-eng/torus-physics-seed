import SeedCore.V5.FaceFlux.FaceBReduction

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Również w kierunku odwrotnym. Z pełnych równań na osi odzyskujemy
dynamikę rzeczywistych współczynników i oba warunki poprzeczne.
Ciągłość A wyklucza skoki między reprezentantami tego samego łącza.
Nie zakładamy z góry żadnej pochodnej A, E lub F.
-/

open SeedCore.V5

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {ψ : ℝ → DoubletField n} {A E F : ℝ → LinkArray n} {s : Side} {c : Couplings}

theorem projected_force (s : Side) (hu : normSq u = 1) (c : Couplings) (ψ : DoubletField n)
    (A F : LinkArray n) (a : Fin 3) (x : Sites n) :
    electricLocal s c (axialFields u ψ A) (axial u F) a x (fromSeed u) =
      realForce u c ψ A F a x := by
  have he := electric_residual s hu c ψ A F a x (fromSeed u)
  rw [← axis_pair,seed_length hu,one_mul] at he
  have hz : jrCurrent (fromSeed u).val c.r (embed u 1 A) ψ a x -
      jrCurrent (blochHiggs u) c.r (embed u 1 A) ψ a x = 0 := sub_self _
  rw [electricLocal_eq,sub_eq_zero.mp (he.trans hz),axial,Submodule.coe_smul,
    trPair_smul_left,seed_length hu,mul_one]

theorem projected_electric (hu : normSq u = 1)
    (hd : Equations s c (axialPath u ψ A E F)) (t : ℝ) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun v => E v a x) (realForce u c (ψ t) (A t) (F t) a x) t := by
  have he := (hd.2 t).2.2.1 a x (fromSeed u)
  change HasDerivAt (fun v => trPair (axial u (E v) a x).val (fromSeed u).val)
    (electricLocal s c (axialFields u (ψ t) (A t)) (axial u (F t)) a x (fromSeed u)) t at he
  rw [projected_force s hu] at he
  simpa only [axial,Submodule.coe_smul,trPair_smul_left,seed_length hu,mul_one] using he

theorem projected_faraday (hu : normSq u = 1)
    (hd : Equations s c (axialPath u ψ A E F)) (t : ℝ) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun v => F v a x) (-cyclicFlux (E t) a x) t := by
  have he : HasDerivAt (fun v => axial u (F v) a x)
      (-faceCurl s (embed u 1 (A t)) (axial u (E t)) a (a+1) x) t := (hd.2 t).2.2.2.2 a x
  change HasDerivAt _ ((-curl s (embed u 1 (A t)) (axial u (E t))) a x) t at he
  rw [curl_axis s hu,← axial_neg] at he
  simpa only [axial,Pi.neg_apply,Submodule.coe_smul,trPair_smul_left,seed_length hu,mul_one]
    using (trPair_deriv_iff.mp he) (fromSeed u)

theorem project_motion (hu : normSq u = 1) (hc : Continuous A)
    (hd : Equations s c (axialPath u ψ A E F)) : AxialMotion u c ψ A E F := by
  have hE : Continuous E := continuous_pi fun a => continuous_pi fun x =>
    continuous_iff_continuousAt.mpr fun t => (projected_electric hu hd t a x).continuousAt
  have hU : B1Restrict.axialMotion u 1 (fun t => embed u 1 (A t)) E := by
    intro t a x
    apply B1Bridge.mrate.mp
    have he : HasDerivAt (fun v => embed u 1 (A v) a x)
        (linkSpeed (embed u 1 (A t) a x) (axial u (E t) a x)) t := (hd.2 t).1 a x
    refine he.congr_deriv ?_
    simp only [B1Restrict.axisLinks,B1Restrict.axisSite,Complex.ofReal_neg,Complex.ofReal_one,
      neg_one_mul,axial,linkSpeed,Submodule.coe_smul,fromSeed,Complex.coe_smul]
  exact ⟨hd.1,B1Restrict.velocity_of_motion hu one_ne_zero hc hE hU,projected_electric hu hd,
    projected_faraday hu hd⟩

theorem projected_iff (s : Side) (hu : normSq u = 1) (hc : Continuous A) :
    Equations s c (axialPath u ψ A E F) ↔ AxialMotion u c ψ A E F ∧
      (∀ t, B1Restrict.currentAligned u c.r (embed u 1 (A t)) (ψ t)) ∧
      ∀ t, B1Restrict.scalarBalanced u c.lam c.v c.gY (ψ t) := by
  constructor
  · intro hd
    have h := project_motion hu hc hd
    exact ⟨h,(h.lift_iff s hu).mp ((equations_iff s c _).mp hd)⟩
  · rintro ⟨h,hj⟩
    exact (equations_iff s c _).mpr ((h.lift_iff s hu).mpr hj)

theorem AxialMotion.mismatch (hd : AxialMotion u c ψ A E F) (t : ℝ) :
    F t - cyclicFlux (A t) = F 0 - cyclicFlux (A 0) := by
  apply fixed_on_line (f := fun v => F v - cyclicFlux (A v))
  intro v
  have ha : HasDerivAt A (-E v) v :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (hd.2.1 v a)
  have hf : HasDerivAt F (-cyclicFlux (E v)) v :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (hd.2.2.2 v a)
  refine (hf.sub (cyclicFlux_rate ha)).congr_deriv ?_
  funext a x
  simp only [cyclicFlux,SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,
    Pi.neg_apply,Pi.sub_apply,Pi.zero_apply]
  ring

theorem axis_consistent_iff (s : Side) (hu : normSq u = 1) (hc : Continuous A)
    (h0 : F 0 = cyclicFlux (A 0)) :
    Equations s c (axialPath u ψ A E F) ↔
      embeddedJRMaxwell u c.m c.r c.gY 1 ψ A E ∧ (∀ t, F t = cyclicFlux (A t)) ∧
      (∀ t, B1Restrict.currentAligned u c.r (embed u 1 (A t)) (ψ t)) ∧
      ∀ t, B1Restrict.scalarBalanced u c.lam c.v c.gY (ψ t) := by
  rw [projected_iff s hu hc]
  constructor
  · rintro ⟨h,hj⟩
    have hf (t : ℝ) : F t = cyclicFlux (A t) :=
      sub_eq_zero.mp ((h.mismatch t).trans (sub_eq_zero.mpr h0))
    refine ⟨⟨h.1,h.2.1,fun t a x => ?_⟩,hf,hj⟩
    have he := h.2.2.1 t a x
    rw [realForce,hf,cyclicForce_flux] at he
    exact he
  · rintro ⟨h,hf,hj⟩
    rw [funext hf]
    exact ⟨jr_motion (c := c) h,hj⟩

end SeedCore.V5.FaceB
