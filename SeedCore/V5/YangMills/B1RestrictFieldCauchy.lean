import SeedCore.V5.YangMills.B1RestrictField
import SeedCore.V5.YangMills.B1RestrictOneFlow

/-!
# Problem Cauchy'ego z rzeczywistym polem na plakietkach

Jednoznaczność dotyczy samych równań ewolucji. Zachowanie zgodności,
Gaussa, energii i normy wynika z nich dla zgodnych danych początkowych.
Wynik dotyczy dowolnego q, również q = 0.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {m r gY q : ℝ} {z : ℝ → FieldState n} {z₀ : FieldState n}

theorem field_global (hu : normSq u = 1) (m r gY : ℝ) (hv : validField u q z₀) :
    ∃! y : ℝ → FieldState n, y 0 = z₀ ∧ fieldMotion u m r gY q y := by
  obtain ⟨B,hU,hF⟩ := (validField_iff hu q z₀).mp hv
  obtain ⟨s,⟨hs,hd⟩,hs'⟩ := embeddedJRMaxwell_global hu m r gY q (z₀.psi,B,z₀.electric)
  refine ⟨fun t => observe u q (s t),⟨?_,observe_motion hu hd⟩,?_⟩
  · change observe u q (s 0) = z₀
    rw [hs]
    exact FieldState.equal rfl hU rfl hF
  · rintro y ⟨hy,hdy⟩
    obtain ⟨w,⟨hw,hdw,he⟩,_⟩ := field_lift hu hdy (B := B) (by rwa [hy]) (by rwa [hy])
    rw [hy] at hw
    have hh := hs' w ⟨hw,hdw⟩
    rw [← hh]
    exact (funext he).symm

def fieldEnergy (u : SeedPair) (m r gY : ℝ) (y : FieldState n) : ℝ :=
  linkPair y.electric y.electric / 2 + faceSum (fun a b x => y.field a b x ^ 2) / 4 +
    jrEnergy m r gY y.links (fun _ => blochHiggs u) y.psi

def fieldGauss (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (y : FieldState n) : Sites n → ℝ :=
  fun x => divergence y.electric x - (jrChargeDensity u q (y.psi x) - q * b x)

theorem fieldEnergy_observe (u : SeedPair) (m r gY q : ℝ) (s : JRState n) :
    fieldEnergy u m r gY (observe u q s) = jrCoupledEnergy u m r gY q s := by
  rw [jrCoupledEnergy, emEnergy_faces]
  rfl

theorem field_conserved (hu : normSq u = 1) (hd : fieldMotion u m r gY q z)
    (hv : validField u q (z 0)) (b : Sites n → ℝ) (t : ℝ) :
    validField u q (z t) ∧
    fieldGauss u q b (z t) = fieldGauss u q b (z 0) ∧
    (∑ x, jrDensity ((z t).psi x)) = ∑ x, jrDensity ((z 0).psi x) ∧
    (∑ x, jrChargeDensity u q ((z t).psi x)) = ∑ x, jrChargeDensity u q ((z 0).psi x) ∧
    fieldEnergy u m r gY (z t) = fieldEnergy u m r gY (z 0) := by
  obtain ⟨B,hU,hF⟩ := (validField_iff hu q _).mp hv
  obtain ⟨s,⟨_,hs,he⟩,_⟩ := field_lift hu hd hU hF
  rw [← he t,← he 0,fieldEnergy_observe,fieldEnergy_observe]
  exact ⟨valid_observe hu q _,jrGauss_conserved hu hs b t 0,
    jr_norm_conserved m r gY _ _ (fun _ _ => blochHiggs_hermitian u) _ hs.1 t 0,
    jrCharge_conserved hu hs.1 t 0,jrCoupledEnergy_conserved hu hs t 0⟩

/-- Precyzyjny sens minimalności dodatkowego pola. Równoważność
identycznych rzutów w całym czasie dokładnie pokrywa się z równością
rozszerzonych danych początkowych. -/
theorem observe_separates (hu : normSq u = 1) {s w : ℝ → JRState n}
    (hs : follows u m r gY q s) (hw : follows u m r gY q w) :
    (∀ t, projected u q (s t) = projected u q (w t)) ↔
      observe u q (s 0) = observe u q (w 0) := by
  constructor
  · intro h
    obtain ⟨hp,he,hE⟩ := projected_eq.mp (h 0)
    exact FieldState.equal hp he hE ((projected_trajectories_iff hu hs hw (h 0)).mp h)
  · intro h
    have h₀ : projected u q (s 0) = projected u q (w 0) :=
      projected_eq.mpr ⟨congrArg FieldState.psi h,congrArg FieldState.links h,
        congrArg FieldState.electric h⟩
    exact (projected_trajectories_iff hu hs hw h₀).mpr (congrArg FieldState.field h)

/-- Jednoznaczność po stronie zwartej z dodanym strumieniem. Wartość
początkowa A nie jest częścią stanu obserwowanego. -/
theorem plus_field_global (hu : normSq u = 1) (m r q : ℝ) (b : Sites n → ℝ)
    (s₀ : State n) (hg : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃! s : ℝ → State n, oneFlowFields m r q b s₀ s ∧
      ∀ y : ℝ → FieldState n, (y 0 = observe u q (liftState u s₀) ∧
        fieldMotion u m r 0 q y) ↔ y = fun t => observe u q (liftState u (s t)) := by
  obtain ⟨s,⟨hs,_⟩,_⟩ := plus_global hu m r q b s₀ hg
  have hp (w : ℝ → State n) (hw : oneFlowFields m r q b s₀ w) :
      (fun t => observe u q (liftState u (w t))) 0 = observe u q (liftState u s₀) ∧
      fieldMotion u m r 0 q (fun t => observe u q (liftState u (w t))) := by
    refine ⟨by simp only [hw.1],observe_motion hu (s := fun t => liftState u (w t)) ?_⟩
    exact (embedded_single_iff hu m r q (fun t => (w t).2.1) (fun t => (w t).2.2)
      (fun t => (w t).1)).mpr hw.2.1
  refine ⟨s,⟨hs,fun y => ⟨fun hy => (field_global hu m r 0
    (valid_observe hu q (liftState u s₀))).unique hy (hp s hs),?_⟩⟩,?_⟩
  · rintro rfl
    exact hp s hs
  · rintro w ⟨hw,_⟩
    exact (SeedCore.L4_DiracWilsonWellPosed.diracMaxwell_global_well_posed m r q
      s₀.1 s₀.2.1 s₀.2.2).unique ⟨hw.1,hw.2.1⟩ ⟨hs.1,hs.2.1⟩

end SeedCore.V5.B1Restrict
