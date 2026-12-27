import SeedCore.V5.LiePotential.LieAInvariant
import SeedCore.V5.YangMills.B1RestrictNoGo
import SeedCore.V5.YangMills.B1RestrictWitness
import SeedCore.V5.YangMills.B1RestrictDeparture

/-!
# Dlaczego cechowanie na osi nie daje automatycznie symetrii całego ruchu

Badamy start neutralny z 36A, ze zgodnym polem skalarnym, lecz poprzecznym
prądem. Różniczka w A = 0 widzi ten prąd. Przesunięcie gradientem o π/q
na badanej krawędzi zeruje jej odpowiedź poprzeczną. Kierunek elektryczny
badamy w węźle, w którym lokalny obrót jest identycznością.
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
open SeedCore.V5.B1Restrict (crossed transverse transverse_alg transverse_axis
  transverse_current crossed_obstruction after_ne_origin speed_departure
  scalarBalanced gaussLaw axisLinks constantHiggs jrCurrent_zero_gen)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {q : ℝ}

def testDirection : Color := ⟨transverse,transverse_alg⟩

omit [∀ a, NeZero (n a)] in
def crossedData (n : Fin 3 → ℕ) : JRState n := (fun _ => crossed, 0, 0)

def testE (z : Space n) : ℝ := trPair (electric z 0 0).val transverse

theorem Dynamics.testE_rate {z : ℝ → Space n} (hd : Dynamics c q z) (t : ℝ) :
    HasDerivAt (fun s => testE (z s))
      (trPair (electricRate c q (z t).1 0 0).val transverse) t := by
  have hp := ((derivative_prod_iff _ _ _).mp (hd t)).2
  have he : HasDerivAt (fun s => electric (z s)) (electricRate c q (z t).1) t :=
    (((derivative_prod_iff _ _ _).mp hp).1).neg
  exact trPair_deriv_iff.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp he 0) 0) testDirection

theorem crossed_force (c : Couplings) (q : ℝ) :
    trPair (electricRate c q (axisLift pole (crossedData n)).1 0 0).val transverse = q * 2 := by
  change trPair (electricRate c q (axisConfig pole (fun _ : Sites n => crossed) 0)
    0 0).val testDirection.val = _
  rw [electric_axis pole_unit, Pi.zero_apply, Pi.zero_apply, zero_smul, dexp_origin, current_scale]
  change magnetic (0 : LinkArray n) 0 0 * SeedCore.V5.B1Restrict.axis pole transverse +
    q * jrCurrent transverse c.r (embed pole q (0 : LinkArray n)) (fun _ => crossed) 0 0 = _
  rw [transverse_axis, mul_zero, zero_add, transverse_current]

theorem crossed_departure (c : Couplings) (hq : q ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧
      orbit c q (axisLift pole (crossedData n)) t ∉ Set.range (axisLift pole) := by
  let s := axisLift pole (crossedData n)
  have ht := (orbit_spec c q s).2.testE_rate 0
  unfold s at ht
  rw [orbit_zero, crossed_force] at ht
  have he (y : JRState n) : testE (axisLift pole y) = 0 := by
    rw [testE, axisLift, axisState, electric_state]
    change trPair (paint pole y.2.2 0 0).val testDirection.val = _
    rw [paint_pair]
    exact mul_eq_zero.mpr (Or.inr transverse_axis)
  have h0 : testE (orbit c q s 0) = 0 := by rw [orbit_zero]; exact he _
  obtain ⟨t,hp,hl,hn⟩ := speed_departure h0 ht (mul_ne_zero hq two_ne_zero) hε
  refine ⟨t,hp,hl,?_⟩
  rintro ⟨y,hy⟩
  exact hn ((congrArg testE hy).symm.trans (he y))

/-- Jednocześnie pełne testy Gaussa bez tła i zerowy bilans Higgsa nie
wystarczają do zachowania osi w przestrzeni liniowej. -/
theorem neutral_escape (c : Couplings) (hv : c.v = 1) (hq : q ≠ 0) :
    gaussLaw (n := n) q 0 (embed pole q 0) (axisLinks pole 0)
      (constantHiggs pole) 0 (fun _ => crossed) ∧
    scalarBalanced (n := n) pole c.lam c.v c.gY (fun _ => crossed) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧
      orbit c q (axisLift pole (crossedData n)) t ∉ Set.range (axisLift pole) := by
  obtain ⟨hg,hs,_⟩ := crossed_obstruction (n := n) c.lam c.r c.gY q
  rw [hv]
  exact ⟨hg, hs, fun _ h => crossed_departure c hq h⟩

def halfGauge (q : ℝ) (x : Sites n) : ℝ := if x = 0 then 0 else Real.pi / q

theorem halfGauge_origin (q : ℝ) : SeedCore.L5_HopfEmbedding.residual (n := n) pole q (halfGauge q) 0 = 1 := by
  simp [SeedCore.L5_HopfEmbedding.residual, halfGauge, hopfRot]

theorem shifted_force (c : Couplings) (hq : q ≠ 0) (hn : 1 < n 0) (y : JRState n)
    (hy : y.2.1 = 0) :
    trPair (electricRate c q (axisLift pole (axisGauge pole q (halfGauge q) y)).1 0 0).val
      transverse = 0 := by
  let z := axisGauge pole q (halfGauge q) y
  have he : z.2.1 0 0 = Real.pi / q := by
    simp [z, axisGauge, gaugeLinks, hy, halfGauge, after_ne_origin hn]
  have ha : z.2.1 0 0 ≠ 0 := by rw [he]; exact div_ne_zero Real.pi_ne_zero hq
  have hs : Real.sin (q * z.2.1 0 0) = 0 := by
    have hπ : q * (Real.pi / q) = Real.pi := by field_simp
    rw [he, hπ, Real.sin_pi]
  change trPair (electricRate c q (axisConfig pole z.1 z.2.1) 0 0).val testDirection.val = _
  have hx : SeedCore.V5.B1Restrict.axis pole testDirection.val = 0 := transverse_axis
  rw [electric_axis pole_unit, dexp_singular pole_unit ha hs, hx, mul_zero, mul_zero,
    zero_smul, Submodule.coe_zero, jrCurrent_zero_gen]
  simp

/-- Nie istnieje rozszerzenie tej transformacji na symetrię ruchu
z elektrycznością niezmienioną w węźle 0. Dotyczy to również zwykłej
reguły sprzężenia elektryczności w początku krawędzi, bo g(0) = I. -/
theorem no_electric_extension (c : Couplings) (hq : q ≠ 0) (hn : 1 < n 0)
    (R : Space n → Space n)
    (hr : ∀ y, R (axisLift pole y) = axisLift pole (axisGauge pole q (halfGauge q) y))
    (he : ∀ s, electric (R s) 0 0 = electric s 0 0) :
    ¬ Dynamics c q (fun t => R (orbit c q (axisLift pole (crossedData n)) t)) := by
  intro hd
  have h₁ := (orbit_spec c q (axisLift pole (crossedData n))).2.testE_rate 0
  have h₂ := hd.testE_rate 0
  have ht (s : Space n) : testE (R s) = testE s := by rw [testE, he]; rfl
  simp only [ht, orbit_zero, hr, shifted_force c hq hn (crossedData n) rfl] at h₂
  rw [orbit_zero, crossed_force] at h₁
  exact mul_ne_zero hq two_ne_zero (h₁.unique h₂)

end SeedCore.V5.LieA
