import SeedCore.V5.YangMills.B1Scale
import SeedCore.V5.YangMills.B1RescaledGauss
import SeedCore.V5.YangMills.B1Lift

/-!
Arbitrary nonzero signed electric coupling. The weak Hamilton equations
are conjugate to the strong vector field with the rescaled parameters.
All matrix components of the Gauss residual, not just its zero set,
are constant in temporal gauge.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Bridge

variable {n : Fin 3 → ℕ}


variable [∀ b, NeZero (n b)] {c : Couplings} {q : ℝ} {z : ℝ → Phase n}

theorem conjugacy (hq : q ≠ 0) :
    motion c q z ↔ (∀ t, Physical (z t)) ∧ Evolves (units q c) (fun t => dilate q (z t)) := by
  rw [scale_iff hq,div_self hq]
  exact canonical_iff (z := fun t => dilate q (z t))

theorem global (hq : q ≠ 0) (c : Couplings) (t₀ : ℝ) (s : Phase n) (hs : Physical s) :
    ∃! z : ℝ → Phase n, z t₀ = s ∧ motion c q z := by
  obtain ⟨y,hy,hd,hu,hp,_⟩ := full_dynamics (units q c) t₀ (dilate q s) hs
  let z := fun t => dilate q⁻¹ (y t)
  have he (t) : dilate q (z t) = y t := by
    simpa only [inv_inv] using dilate_inv (inv_ne_zero hq) (y t)
  have ht : z t₀ = s := by rw [show z t₀ = dilate q⁻¹ (y t₀) by rfl,hy,dilate_inv hq]
  refine ⟨z,⟨ht,(conjugacy hq).mpr ⟨hp,?_⟩⟩,?_⟩
  · simp_rw [he]
    exact hd
  · rintro w ⟨hw,hm⟩
    have hh := hu (fun t => dilate q (w t)) (congrArg (dilate q) hw) ((conjugacy hq).mp hm).2
    funext t
    exact (dilate_bijective hq).injective ((congrFun hh t).trans (he t).symm)

theorem conserved (hq : q ≠ 0) (h : motion c q z) (u v : ℝ) :
    Hq c q (z u) = Hq c q (z v) ∧ number (z u).1.2.2 = number (z v).1.2.2 ∧
    ∀ x, G q (z u) x = G q (z v) x := by
  obtain ⟨hp,hd⟩ := (conjugacy hq).mp h
  refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hq) ?_,mul_left_cancel₀ (pow_ne_zero 2 hq) ?_,?_⟩
  · rw [← scale_hamiltonian hq c (hp u),← scale_hamiltonian hq c (hp v)]
    exact hd.energy u v
  · rw [← scale_number,← scale_number]
    exact hd.number u v
  · intro x
    apply smul_right_injective Mat2 hq
    dsimp only
    rw [← scale_gauss,← scale_gauss]
    exact hd.gauss_conserved (hp 0) u v x

theorem covariant (hq : q ≠ 0) (h : motion c q z) (g : Gauge n) :
    motion c q (fun t => gauge g (z t)) := by
  obtain ⟨hp,hd⟩ := (conjugacy hq).mp h
  refine (conjugacy hq).mpr ⟨fun t => (hp t).gauge g,?_⟩
  simp_rw [← gauge_dilate]
  exact hd.gauge_transform g

theorem full_charged (hq : q ≠ 0) (c : Couplings) (t₀ : ℝ) (s : Phase n) (hs : Physical s) :
    ∃ z : ℝ → Phase n, z t₀ = s ∧ motion c q z ∧
      (∀ y : ℝ → Phase n, y t₀ = s → motion c q y → y = z) ∧
      (∀ t, Hq c q (z t) = Hq c q s) ∧
      (∀ t, number (z t).1.2.2 = number s.1.2.2) ∧
      (∀ t x, G q (z t) x = G q s x) ∧
      (∀ g : Gauge n, motion c q (fun t => gauge g (z t))) := by
  obtain ⟨z,⟨hz,hm⟩,hu⟩ := global hq c t₀ s hs
  have hc (t) := conserved hq hm t t₀
  simp only [hz] at hc
  exact ⟨z,hz,hm,fun y hi hy => hu y ⟨hi,hy⟩,fun t => (hc t).1,fun t => (hc t).2.1,
    fun t => (hc t).2.2,covariant hq hm⟩

end SeedCore.V5.B1Bridge
