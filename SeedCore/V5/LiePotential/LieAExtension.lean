import SeedCore.V5.LiePotential.LieAEdges
import SeedCore.V5.LiePotential.LieASymmetry
import SeedCore.L3_LatticeHodge

/-!
# Dokładny zakres rozszerzania lokalnych obrotów osiowych

Zakładamy tylko regułę działania na sektorze, zwykłe sprzężenie E
w początku krawędzi oraz przemienność z przepływem dla wszystkich danych.
Nie nakładamy regularności na rozszerzenie ani nie postulujemy reguły
działania na nieosiowych potencjałach. Przy q ≠ 0 jedynym możliwym
parametrem jest funkcja stała. Przy q = 0 działa dowolny gradient.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings} {q : ℝ}

def ExtendsGauge (c : Couplings) (hu : normSq u = 1) (q : ℝ)
    (h : Sites n → ℝ) (R : Space n → Space n) : Prop :=
  (∀ s, R (axisLift u s) = axisLift u (axisGauge u q h s)) ∧
  (∀ s a x, electric (R s) a x =
    adj (adjoint_unitary (residual_stabilizes hu q h x).1) (electric s a x)) ∧
  ∀ s t, R (orbit c q s t) = orbit c q (R s) t

theorem Dynamics.electric_rate {z : ℝ → Space n} (hd : Dynamics c q z)
    (t : ℝ) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun τ => electric (z τ) a x) (electricRate c q (z t).1 a x) t := by
  have hp := ((derivative_prod_iff _ _ _).mp (hd t)).2
  have he : HasDerivAt (fun s => electric (z s)) (electricRate c q (z t).1) t :=
    (((derivative_prod_iff _ _ _).mp hp).1).neg
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp he a) x

theorem ExtendsGauge.forces {hu : normSq u = 1} {h : Sites n → ℝ} {R : Space n → Space n}
    (hr : ExtendsGauge c hu q h R) (s : Space n) (a : Fin 3) (x : Sites n) :
    electricRate c q (R s).1 a x =
      adj (adjoint_unitary (residual_stabilizes hu q h x).1) (electricRate c q s.1 a x) := by
  have h₁ := (orbit_spec c q (R s)).2.electric_rate 0 a x
  have h₂ := adj_linear_rate (adjoint_unitary (residual_stabilizes hu q h x).1)
    ((orbit_spec c q s).2.electric_rate 0 a x)
  rw [orbit_zero] at h₁ h₂
  have he (t : ℝ) : electric (orbit c q (R s) t) a x =
      adj (adjoint_unitary (residual_stabilizes hu q h x).1)
        (electric (orbit c q s t) a x) := by
    rw [← hr.2.2,hr.2.1]
  simp only [he] at h₁
  exact h₁.unique h₂

theorem ExtendsGauge.constant {hu : normSq u = 1} {h : Sites n → ℝ} {R : Space n → Space n}
    (hr : ExtendsGauge c hu q h R) (hq : q ≠ 0) (x : Sites n) : h x = h 0 := by
  refine SeedCore.L3_LatticeHodge.no_slope h ?_ x
  funext a y
  have hz : h (after a y) - h y = 0 := by
    apply along_forces_rigid hu c hq
    intro s
    rw [← hr.1,hr.forces,along_residual_iff hu]
  change -(h (after a y) - h y) = 0
  rw [hz,neg_zero]

theorem constant_extension (hu : normSq u = 1) (c : Couplings) (q : ℝ) (b : ℝ) :
    ∃ R : Space n → Space n, ExtendsGauge c hu q (fun _ => b) R := by
  let h := fun _ : Sites n => b
  let G := SeedCore.L5_HopfEmbedding.residual u q h 0
  have hG : IsUnitaryMat G := adjoint_unitary (residual_stabilizes hu q h 0).1
  have hs : adj hG (fromSeed u) = fromSeed u :=
    Subtype.ext (residual_stabilizes hu q h 0).2
  have hm (r : ℝ) : adj hG (r • fromSeed u) = r • fromSeed u :=
    (map_smul (adjMap hG) r (fromSeed u)).trans (congrArg (r • ·) hs)
  have hz : adj hG 0 = 0 := map_zero (adjMap hG)
  refine ⟨rotate hG,?_,?_,fun s t => (orbit_rotate hG c q s t).symm⟩
  · intro s
    have ha : gaugeLinks h s.2.1 = s.2.1 := by funext a x; simp [h,gaugeLinks]
    change rotate hG (axisLift u s) = axisLift u (axisGauge u q h s)
    simp only [axisLift,axisState,axisGauge,state,ha,rotate_apply,rotateMom_apply,← paint_neg,
      paint,hm,seedField,hs,Pi.zero_apply,hz]
    rfl
  · intro s a x
    change -(adjMap hG (s.2.1 a x)) = adjMap hG (-(s.2.1 a x))
    exact (map_neg (adjMap hG) _).symm

def gradientShift (u : SeedPair) (h : Sites n → ℝ) : Space n :=
  (((paint u (gaugeLinks h 0),0),0),0)

theorem magEnergy_gradient (u : SeedPair) (h : Sites n → ℝ) (A : Potential n) :
    magEnergy (A + paint u (gaugeLinks h 0)) = magEnergy A := by
  have he (a b : Fin 3) (x : Sites n) :
      fieldFlux (A + paint u (gaugeLinks h 0)) a b x = fieldFlux A a b x := by
    have hz : fieldFlux (paint u (gaugeLinks h 0)) a b x = 0 := by
      rw [fieldFlux_paint,flux_gauge_invariant,flux_zero,zero_smul]
    calc
      _ = fieldFlux A a b x + fieldFlux (paint u (gaugeLinks h 0)) a b x := by
        simp only [fieldFlux,Pi.add_apply]
        abel
      _ = _ := by rw [hz,add_zero]
  simp only [magEnergy,he]

theorem energy_gradient_zero (c : Couplings) (u : SeedPair) (h : Sites n → ℝ) (s : Space n) :
    energy c 0 (s + gradientShift u h) = energy c 0 s := by
  have he (A : Potential n) : links 0 A = links 0 (0 : Potential n) := by
    funext a x
    rw [links,links,transport_zero,transport_zero]
  simp only [energy,potentialEnergy,gradientShift,Prod.fst_add,Prod.snd_add,
    magEnergy_gradient,add_zero,bundled,he]

theorem orbit_translation (c : Couplings) (q : ℝ) (Δ : Space n)
    (he : ∀ s, energy c q (s+Δ) = energy c q s) (s : Space n) (t : ℝ) :
    orbit c q s t + Δ = orbit c q (s+Δ) t := by
  have hv (w : Space n) : vector c q w = vector c q (w+Δ) := by
    apply (hamilton_iff _ _ _ _).mp
    intro Y
    have hh (r : ℝ) : energy c q (w+Δ+r • Y) = energy c q (w+r • Y) := by
      rw [add_right_comm,he]
    rw [funext hh]
    exact (hamilton_iff c q w _).mpr rfl Y
  have hd : Dynamics c q (fun v => orbit c q s v + Δ) :=
    fun v => (((orbit_spec c q s).2 v).add_const Δ).congr_deriv (hv _)
  exact congrFun (hd.eq_orbit (s := s+Δ) (by rw [orbit_zero])) t

theorem uncoupled_extension (hu : normSq u = 1) (c : Couplings) (h : Sites n → ℝ) :
    ∃ R, ExtendsGauge c hu 0 h R := by
  have hg (x : Sites n) : SeedCore.L5_HopfEmbedding.residual u 0 h x = 1 := by
    simp [SeedCore.L5_HopfEmbedding.residual,hopfRot]
  refine ⟨fun s => s + gradientShift u h,?_,?_,
    orbit_translation c 0 _ (energy_gradient_zero c u h)⟩
  · intro s
    have ha : paint u (gaugeLinks h s.2.1) = paint u s.2.1 + paint u (gaugeLinks h 0) := by
      funext a x
      simp only [paint,gaugeLinks,Pi.add_apply,Pi.zero_apply,zero_add,add_smul]
    simp only [axisLift,axisState,state,axisGauge,gradientShift,hg,actSpinor_one,ha]
    simp
  · intro s a x
    apply Subtype.ext
    simp only [electric,gradientShift,Prod.snd_add,add_zero,adj,hg,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

/-- Kryterium dotyczy każdego ustalonego cechowania osobno. Obejmuje
także parametry o różnicach będących całkowitymi okresami wykładnika. -/
theorem full_extension_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ) (h : Sites n → ℝ) :
    (∃ R, ExtendsGauge c hu q h R) ↔ q = 0 ∨ ∀ x, h x = h 0 := by
  constructor
  · rintro ⟨R,hr⟩
    by_cases hq : q = 0
    · exact Or.inl hq
    exact Or.inr (hr.constant hq)
  · rintro (rfl | hc)
    · exact uncoupled_extension hu c h
    have he : h = fun _ => h 0 := funext hc
    rw [he]
    exact constant_extension hu c q _

end SeedCore.V5.LieA
