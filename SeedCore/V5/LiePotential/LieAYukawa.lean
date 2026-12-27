import SeedCore.V5.LiePotential.LieAStagger
import SeedCore.V5.LiePotential.LieARadialGauss
import SeedCore.V5.LiePotential.LieALayer
import SeedCore.V5.LiePotential.LieATwo
import SeedCore.V5.YangMills.B1RestrictBalanced

/-!
# Ruch Higgsa i granice wniosku

W sektorze naprzemiennym niezerowy dublet nie pozwala na stałe pole
przy gY ≠ 0. Podajemy gaussowsko zgodny przykład, w którym zmienia się
sama amplituda Higgsa. Dla porównania osadzamy również dokładny
niezerowy dublet spoczynkowy 36A ze stałym Higgsem i dowolnym gY.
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
open SeedCore.V5.B1Restrict (stationary_test scalarBalanced gaussLaw axisLinks constantHiggs
  axialFamily axialFamily_solution axialFamily_fixed axial_current_zero axial_neutral
  axialFamily_balance_iff imbalance)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {q : ℝ}

/-- Gdy podane źródło nie jest zrównoważone, nie może pozostać stała nawet
amplituda φ na żadnym dodatnim przedziale od chwili 0. -/
theorem radial_departure (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s : JRState n)
    (hs : ¬ scalarBalanced u c.lam c.v c.gY s.1) {z : ℝ → Radial n}
    (hd : RadialMotion c u q z)
    (hL : orbit c q (axisLift u s) = fun t => radialLift u (z t))
    {ε : ℝ} (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ (z t).2.1 ≠ 1 := by
  obtain ⟨t,ht,hl,hn⟩ := higgs_departure hu c q s hs (half_pos hε)
  rw [hL] at hn
  by_contra! h
  have hp : (z t).2.2 = 0 := by
    funext x
    have hh := (hasDerivAt_pi.mp (hd.2 t).2.1 x).sub_const 1
    apply stationary_test (f := fun a => (z a).2.1 x - 1)
      (show t / 2 < ε / 2 by linarith) ⟨by linarith,hl.le⟩ hh
    rintro a ⟨ha,hb⟩
    rw [h a (by linarith) (by linarith),Pi.one_apply,sub_self]
  apply hn
  change paintSite u (z t).2.2 = 0
  funext x
  rw [hp,paintSite,Pi.zero_apply,zero_smul]
  rfl

theorem chiral_layer_moves (hu : normSq u = 1) (he : ∀ a, Even (n a))
    (hm : c.m + 3*c.r = 0) (hg : c.gY ≠ 0) (q : ℝ) (A : LinkArray n) :
    let s := pairState u (layerState A)
    ∃ z : ℝ → Radial n, z 0 = (s,1,0) ∧ RadialMotion c u q z ∧
      orbit c q (axisLift u s) = (fun t => radialLift u (z t)) ∧
      (∀ t, jrGauss u q 0 (z t).1 = 0 ∧ radialGauss u q 0 (z t)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ (z t).2.1 ≠ 1 := by
  let s := pairState u (layerState A)
  let T := staggered (c := c) he hm
  have hs : T.spinSymmetry u s.1 = s.1 := (T.split_iff hu _ _).mpr (layer_split (c := c) he hm)
  have hG : jrGauss u q 0 s = 0 := by
    rw [show s = pairState u (layerState A) from rfl, pair_gauss hu]
    exact layer_start q
  obtain ⟨z,h0,hd,hL,hg₀⟩ := T.radial_constraints hu q (s,1,0) hs 0 hG
  rw [radial_const] at hL
  have hn : ¬ scalarBalanced u c.lam c.v c.gY s.1 := by
    intro h
    have hr := (stagger_rigidity (c := c) hu he hm hg (layer_split (c := c) he hm)).mp h
    exact layer_nonzero.2 hr.1
  exact ⟨z,h0,hd,hL,hg₀,fun _ hε => radial_departure hu c q s hn hd hL hε⟩

/-- Nie ma ogólnego zakazu stałego Higgsa dla gY ≠ 0. W tym przykładzie
masa jest zerowa i przestrzenne prądy znikają. -/
theorem chiral_rest (hu : normSq u = 1) (hm : c.m = 0) (hv : c.v = 1) (hq : q ≠ 0) :
    let y : ℝ → JRState n := fun t => (axialFamily u c.gY pole (0,1) t,0,0)
    orbit c q (axisLift u (y 0)) = (fun t => axisLift u (y t)) ∧
      (∀ t, gaussLaw q 0 (embed u q (y t).2.1) (axisLinks u (y t).2.2)
        (constantHiggs u) 0 (y t).1) ∧
      ∀ t x, jrDensity ((y t).1 x) = 4 := by
  let y : ℝ → JRState n := fun t => (axialFamily u c.gY pole (0,1) t,0,0)
  have hd : Reduced c u q y := by
    rw [Reduced,hm]
    exact axialFamily_solution hu _ _ _ _ _
  have hx := axial_neutral (n := n) hu hq c.lam c.r c.gY
  refine ⟨hd.lift_orbit hu ?_ ?_ rfl,hx.2⟩
  · intro t a x K _
    have hj := axial_current_zero (axialFamily_fixed (n := n) u c.gY pole (0,1) t)
    dsimp only [y]
    rw [hj,hj,Pi.zero_apply,Pi.zero_apply,mul_zero]
  · intro t
    rw [hv]
    exact (axialFamily_balance_iff hu c.lam 1 c.gY pole (0,1) t).mpr
      (by norm_num [imbalance,pairInner,normSq,pole])

end SeedCore.V5.LieA
