import SeedCore.V5.FaceFlux.FaceBAxisFlow
import SeedCore.V5.YangMills.B1RestrictNoGo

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
Rzeczywista siła o niezerowym wyniku dla dowolnie dużego strumienia
pochodzącego od potencjału z trywialnymi łączami. Na tej samej kracie
siła Wilsona znika. Ten przykład dotyczy próżni fermionowej.
-/

open SeedCore.V5

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

/-- Próg M może przekraczać dowolną liczbę okresów. -/
theorem large_flux (s : Side) (hu : normSq u = 1) (hn : 1 < n 1) (M : ℝ) :
    ∃ A : LinkArray n, M < cyclicFlux A 0 0 ∧
      (∀ a x, embed u 1 A a x = 1) ∧
      (∀ a x K, magneticForce (embed u 1 A) a x K = 0) ∧
      component (fun _ => fromSeed u)
        (curlAdj s (embed u 1 A) (axial u (cyclicFlux A))) = magnetic A ∧
      magnetic A ≠ 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max M 0 / (2 * Real.pi))
  let r : ℝ := 2 * Real.pi * (k : ℝ)
  have hr : max M 0 < r := by
    rw [div_lt_iff₀ (by positivity),mul_comm] at hk
    exact hk
  let A := B1Restrict.spike 0 (0 : Sites n) r
  have he : embed u 1 A = embed u 1 0 :=
    B1Restrict.spike_invisible hu (k := (k : ℤ)) (by simp [r]) _ _
  have hid (a : Fin 3) (x : Sites n) : embed u 1 A a x = 1 := by
    rw [he]
    simp [embed,hopfRot]
  have hf : cyclicFlux A 0 0 = r := B1Restrict.spike_flux (a := 0) (by decide) hn r
  refine ⟨A,(lt_of_le_of_lt (le_max_left _ _) hr).trans_eq hf.symm,hid,magnetic_flat hid,?_,?_⟩
  · rw [ampere_axis s hu]
    exact component_seed hu (magnetic A)
  · intro hm
    have hz := (B1Restrict.magnetic_eq_zero_iff A).mp hm
    have h₀ : cyclicFlux A 0 0 = 0 := congrFun (congrFun (congrFun hz 0) 1) 0
    exact (lt_of_le_of_lt (le_max_right _ _) hr).ne' (hf.symm.trans h₀)

/-- Właściwa trajektoria w sektorze z zerowym tłem i zerowym
początkowym E, z niezerowym przyspieszeniem elektrycznym. -/
theorem large_flux_motion (s : Side) (hu : normSq u = 1) (hn : 1 < n 1)
    (c : Couplings) (hc : c.lam = 0 ∨ c.v^2 = 1) (M : ℝ) :
    ∃ A : LinkArray n, ∃ y : ℝ → RealState n, M < cyclicFlux A 0 0 ∧
      (∀ a x, embed u 1 A a x = 1) ∧ y 0 = (A,0,cyclicFlux A) ∧ MaxwellPath y ∧
      Solves s c (fun t => vacuumState u (y t)) ∧
      (∀ t, GaussLaw (vacuumState u (y t)).1) ∧
      (∀ t, (y t).2.2 = cyclicFlux (y t).1) ∧
      deriv (fun v => (y v).2.1) 0 = magnetic A ∧ magnetic A ≠ 0 := by
  obtain ⟨A,hM,he,_,_,hm⟩ := large_flux s hu hn M
  obtain ⟨y,⟨hy,hd,_,hg⟩,_⟩ := vacuum_reduction s hu c hc (A,0,cyclicFlux A)
  have hf : (y 0).2.2 = cyclicFlux (y 0).1 := by rw [hy]
  refine ⟨A,y,hM,he,hy,hd,hd.vacuum_solves s hu c hc,?_,fun t => (hd.consistent hf t).1,?_,hm⟩
  · intro t x
    rw [hg]
    simp [divergence,diff]
  · rw [(hd.consistent hf 0).2.deriv,hy]

end SeedCore.V5.FaceB
