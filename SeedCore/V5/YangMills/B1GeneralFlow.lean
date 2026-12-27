import SeedCore.V5.YangMills.B1GeneralEquation
import SeedCore.V5.YangMills.B1GeneralRegular
import SeedCore.V5.YangMills.B1ModifiedSymmetry

/-! The global theorem for gauge invariant C¹,¹ magnetic actions.
All data on the finite periodic lattice are allowed, for arbitrary
electric coupling q ≠ 0, real m, r, gY, v and nonnegative λ.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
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

namespace SeedCore.V5.B1General

variable {n : Fin 3 → ℕ}

open B1Restrict.Regular (C11 smooth_pair_lip compose_clm_smooth)
open Set Metric
variable [∀ a, NeZero (n a)] {W : Links n → ℝ}
open B1Bridge
open B1Change (delta delta_pair vel Solves)

open B1Change (Invariant)
variable {c : Couplings} {q : ℝ} {z : ℝ → Phase n}

theorem shift (hW : C11 W) (hq : q ≠ 0) (h : motion c W q z) (u : ℝ) :
    motion c W q (fun t => z (t + u)) := by
  obtain ⟨hp,hd⟩ := (conjugacy hq (regular_correction hW q)).mp h
  exact (conjugacy hq (regular_correction hW q)).mpr
    ⟨fun t => hp (t+u),shift_velocity (F := B1Change.vector (units q c) (correction (rescale q W)))
      (z := fun t => dilate q (z t)) hd u⟩

theorem global_zero (hW : C11 W) (hq : q ≠ 0) (c : Couplings) (s : Phase n) (hs : Physical s) :
    ∃! z : ℝ → Phase n, z 0 = s ∧ motion c W q z := by
  have hh := regular_correction hW q
  obtain ⟨y,⟨hy,hd⟩,hu⟩ := B1Change.global_Cauchy (units q c) hh (dilate q s) hs
  let z := fun t => dilate q⁻¹ (y t)
  have he (t) : dilate q (z t) = y t := by
    simpa only [inv_inv] using dilate_inv (inv_ne_zero hq) (y t)
  have ht : z 0 = s := by rw [show z 0 = dilate q⁻¹ (y 0) by rfl,hy,dilate_inv hq]
  have hp : Physical (y 0) := by rw [hy]; exact hs
  refine ⟨z,⟨ht,(conjugacy hq hh).mpr ⟨hd.physical hp,?_⟩⟩,?_⟩
  · simp_rw [he]
    exact hd
  · rintro w ⟨hw,hm⟩
    have hu' := hu (fun t => dilate q (w t)) ⟨congrArg (dilate q) hw,((conjugacy hq hh).mp hm).2⟩
    funext t
    exact (dilate_bijective hq).injective ((congrFun hu' t).trans (he t).symm)

theorem global (hW : C11 W) (hq : q ≠ 0) (c : Couplings)
    (t₀ : ℝ) (s : Phase n) (hs : Physical s) :
    ∃! z : ℝ → Phase n, z t₀ = s ∧ motion c W q z := by
  obtain ⟨z,⟨hz,hd⟩,he⟩ := global_zero hW hq c s hs
  refine ⟨fun t => z (t + -t₀),⟨by simpa only [add_neg_cancel] using hz,shift hW hq hd _⟩,?_⟩
  rintro y ⟨hy,hdy⟩
  have hh := he (fun t => y (t+t₀)) ⟨by simpa only [zero_add] using hy,shift hW hq hdy _⟩
  funext t
  simpa only [neg_add_cancel_right] using congrFun hh (t + -t₀)

def total (c : Couplings) (W : Links n → ℝ) (s : Phase n) :=
  H c W s.1.1 (unpack s.2.1) (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2

theorem scale_total (hq : q ≠ 0) (c : Couplings) (W : Links n → ℝ) {s : Phase n}
    (hs : Physical s) :
    B1Change.energy (units q c) (correction (rescale q W)) (dilate q s) = q^2 * total c W s := by
  rw [B1Change.energy,energy_eq _ (dilate q s) hs]
  have he := corrected (rescale q W) (units q c) (dilate q s).1.1 (unpack (dilate q s).2.1)
    (asMatrices (dilate q s).1.2.1) (asMatrices (dilate q s).2.2) (dilate q s).1.2.2
  exact he.symm.trans (unit_full hq W c s.1.1 (unpack s.2.1)
    (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2)

theorem conserved (hW : C11 W) (hg : Invariant W) (hq : q ≠ 0)
    (h : motion c W q z) (u v : ℝ) :
    total c W (z u) = total c W (z v) ∧ number (z u).1.2.2 = number (z v).1.2.2 ∧
    ∀ x, G q (z u) x = G q (z v) x := by
  have hh := regular_correction hW q
  obtain ⟨hp,hd⟩ := (conjugacy hq hh).mp h
  refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hq) ?_,mul_left_cancel₀ (pow_ne_zero 2 hq) ?_,?_⟩
  · rw [← scale_total hq c W (hp u),← scale_total hq c W (hp v)]
    exact (hd.conservation hh u v).1
  · rw [← scale_number,← scale_number]
    exact (hd.conservation hh u v).2
  · intro x
    apply smul_right_injective Mat2 hq
    dsimp only
    rw [← scale_gauss,← scale_gauss]
    exact hd.gauss_conserved hh (invariant_correction hg q) (hp 0) u v x

theorem covariant (hW : C11 W) (hg : Invariant W) (hq : q ≠ 0)
    (h : motion c W q z) (g : Gauge n) :
    motion c W q (fun t => gauge g (z t)) := by
  have hh := regular_correction hW q
  obtain ⟨hp,hd⟩ := (conjugacy hq hh).mp h
  refine (conjugacy hq hh).mpr ⟨fun t => (hp t).gauge g,?_⟩
  simp_rw [← gauge_dilate]
  exact hd.gauge_transform hh (invariant_correction hg q) g

theorem full_dynamics (hW : C11 W) (hg : Invariant W) (hq : q ≠ 0)
    (c : Couplings) (t₀ : ℝ) (s : Phase n) (hs : Physical s) :
    ∃ z : ℝ → Phase n, z t₀ = s ∧ motion c W q z ∧
      (∀ y : ℝ → Phase n, y t₀ = s → motion c W q y → y = z) ∧
      (∀ t, total c W (z t) = total c W s) ∧
      (∀ t, number (z t).1.2.2 = number s.1.2.2) ∧
      (∀ t x, G q (z t) x = G q s x) ∧
      (∀ g : Gauge n, motion c W q (fun t => gauge g (z t))) := by
  obtain ⟨z,⟨hz,hm⟩,hu⟩ := global hW hq c t₀ s hs
  have hc (t) := conserved hW hg hq hm t t₀
  simp only [hz] at hc
  exact ⟨z,hz,hm,fun y hi hy => hu y ⟨hi,hy⟩,fun t => (hc t).1,fun t => (hc t).2.1,
    fun t => (hc t).2.2,covariant hW hg hq hm⟩

end SeedCore.V5.B1General
