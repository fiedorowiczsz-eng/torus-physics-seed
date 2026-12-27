import SeedCore.V5.FaceFlux.FaceBAxis
import SeedCore.V5.YangMills.B1Windows
import SeedCore.V5.YangMills.B1YMPicard

set_option autoImplicit false
set_option maxHeartbeats 600000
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
Rzeczywiste pola osiowe z niezależnym stanem ścianowym. Dowód
istnienia i jednoznaczności dla układu liniowego jest niezależny
od istnienia rozwiązania nieabelowego. Dla B(0) = dA(0) zgodność
zwykłego Maxwella z potencjałem trwa w obu kierunkach czasu.
-/

open SeedCore.V5
open Set

abbrev RealState (n : Fin 3 → ℕ) := LinkArray n × LinkArray n × LinkArray n

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def maxwell : RealState n →L[ℝ] RealState n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (-y.2.1,cyclicForce y.2.2,-cyclicFlux y.2.1)
      map_add' := by
        intro y z
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [add_comm]
        · funext a x
          simp only [cyclicForce,Prod.snd_add,Prod.fst_add,Pi.add_apply]
          ring
        · funext a x
          simp only [cyclicFlux,SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,
            Prod.snd_add,Prod.fst_add,Pi.add_apply,Pi.neg_apply]
          ring
      map_smul' := by
        intro c y
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · funext a x
          simp only [cyclicForce,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
          ring
        · funext a x
          simp only [cyclicFlux,SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,
            Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,Pi.neg_apply,RingHom.id_apply,smul_eq_mul]
          ring }

def MaxwellPath (y : ℝ → RealState n) : Prop := ∀ t, HasDerivAt y (maxwell (y t)) t

theorem maxwell_global (y₀ : RealState n) :
    ∃! y : ℝ → RealState n, y 0 = y₀ ∧ MaxwellPath y := by
  have hF : ContDiff ℝ 1 (maxwell (n := n)) := maxwell.contDiff
  apply B1Window.global_by_bound hF.locallyLipschitz y₀
  intro T _
  obtain ⟨R,hR⟩ := gronwall_window ‖y₀‖ ‖maxwell (n := n)‖ 0 T
  refine ⟨R,?_⟩
  intro y η h0 hη hd t ht
  have hb (v : ℝ) (_ : v ∈ Icc (-T) T) :
      ‖η v • maxwell (y v)‖ ≤ ‖maxwell (n := n)‖ * ‖y v‖ + 0 := by
    rw [add_zero,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hη v)).trans (maxwell.le_opNorm _)
  have he := symmetric_growth hd hb t ht
  rw [h0] at he
  exact he.trans (hR t ht)

theorem MaxwellPath.parts {y : ℝ → RealState n} (hd : MaxwellPath y) (t : ℝ) :
    HasDerivAt (fun v => (y v).1) (-(y t).2.1) t ∧
    HasDerivAt (fun v => (y v).2.1) (cyclicForce (y t).2.2) t ∧
    HasDerivAt (fun v => (y v).2.2) (-cyclicFlux (y t).2.1) t :=
  ⟨((derivative_prod_iff _ _ _).mp (hd t)).1,
    (derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (hd t)).2⟩

theorem cyclicFlux_rate {A : ℝ → LinkArray n} {V : LinkArray n} {t : ℝ}
    (hd : HasDerivAt A V t) :
    HasDerivAt (fun v => cyclicFlux (A v)) (cyclicFlux V) t := by
  have he (a : Fin 3) (x : Sites n) : HasDerivAt (fun v => A v a x) (V a x) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hd a) x
  exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
    (((he a x).add (he (a+1) (after a x))).sub (he a (after (a+1) x))).sub (he (a+1) x)

theorem MaxwellPath.mismatch {y : ℝ → RealState n} (hd : MaxwellPath y) (t : ℝ) :
    (y t).2.2 - cyclicFlux (y t).1 = (y 0).2.2 - cyclicFlux (y 0).1 := by
  apply fixed_on_line (f := fun v => (y v).2.2 - cyclicFlux (y v).1)
  intro v
  obtain ⟨ha,_,hb⟩ := hd.parts v
  refine (hb.sub (cyclicFlux_rate ha)).congr_deriv ?_
  funext a x
  simp only [cyclicFlux,SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,
    Pi.neg_apply,Pi.sub_apply,Pi.zero_apply]
  ring

theorem MaxwellPath.consistent {y : ℝ → RealState n} (hd : MaxwellPath y)
    (h0 : (y 0).2.2 = cyclicFlux (y 0).1) (t : ℝ) :
    (y t).2.2 = cyclicFlux (y t).1 ∧
    HasDerivAt (fun v => (y v).2.1) (magnetic (y t).1) t := by
  have he := hd.mismatch t
  rw [h0,sub_self] at he
  have hb := sub_eq_zero.mp he
  refine ⟨hb,(hd.parts t).2.1.congr_deriv ?_⟩
  rw [hb,cyclicForce_flux]

end SeedCore.V5.FaceB
