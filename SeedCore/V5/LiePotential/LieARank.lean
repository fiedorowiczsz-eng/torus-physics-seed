import SeedCore.V5.LiePotential.LieAProjection

/-!
# Obraz różniczki na osi

Różniczkujemy tożsamość AU = UA. Poza środkowymi wartościami wykładnika
jądro jest zerowe przy q ≠ 0. Nad środkiem, z wyjątkiem A = 0, przetrwa
wyłącznie składowa osiowa. Przy q = 0 cała mapa jest stała.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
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
open SeedCore.V5.B1Restrict (axis algebra_centralizer)
variable {u : SeedPair} {q a : ℝ}

theorem transport_comm (q : ℝ) (K : Color) :
    K.val * transport q K = transport q K * K.val := by
  have h := (transport_rate K q).unique (hasDerivAt_exp_smul_const (Complex.I • K.val) q)
  rw [Matrix.mul_smul, smul_right_inj Complex.I_ne_zero] at h
  exact h

theorem transport_comm_rate (q : ℝ) (A D : Color) :
    D.val * transport q A + A.val * leftSpeed (transport q A) (dexp q A D) =
      leftSpeed (transport q A) (dexp q A D) * A.val + transport q A * D.val := by
  have h := affine_path_rate A D
  have hu := transport_path q h
  have hl := (color_deriv_iff.mp h).mul hu
  have hr := hu.mul (color_deriv_iff.mp h)
  have hc : ((fun s : ℝ => (A + s • D : Color).val) * fun s => transport q (A + s • D)) =
      ((fun s : ℝ => transport q (A + s • D)) * fun s => (A + s • D : Color).val) :=
    funext fun s => transport_comm q (A + s • D)
  rw [hc] at hl
  simp only [zero_smul, add_zero] at hl hr
  exact hl.unique hr

theorem dexp_centralizer (q : ℝ) (A D : Color)
    (h : D.val * transport q A = transport q A * D.val) :
    (dexp q A D).val * A.val = A.val * (dexp q A D).val := by
  have he := transport_comm_rate q A D
  rw [h, add_comm, add_left_inj, leftSpeed, Matrix.mul_smul, Matrix.smul_mul,
    smul_right_inj Complex.I_ne_zero, Matrix.mul_assoc (dexp q A D).val, ← transport_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc] at he
  have hh := congrArg (· * (transport q A)ᴴ) he.symm
  simpa only [Matrix.mul_assoc, (transport_su2 q A).2.1, Matrix.mul_one] using hh

theorem dexp_singular (hu : normSq u = 1) (ha : a ≠ 0) (hs : Real.sin (q * a) = 0)
    (D : Color) :
    dexp q (a • fromSeed u) D = (q * axis u D.val) • fromSeed u := by
  have hc : D.val * transport q (a • fromSeed u) = transport q (a • fromSeed u) * D.val := by
    rw [transport_scale, transport_seed hu, ← turn_hopf hu]
    simp [turn, hs]
  have h := dexp_centralizer q _ D hc
  rw [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, smul_right_inj ha] at h
  have he := (algebra_centralizer hu (dexp q (a • fromSeed u) D).property).mp h
  rw [dexp_axis hu, Complex.coe_smul] at he
  exact Subtype.ext he

theorem dexp_kernel (hu : normSq u = 1) (hq : q ≠ 0)
    (hs : a = 0 ∨ Real.sin (q * a) ≠ 0) {D : Color}
    (hd : dexp q (a • fromSeed u) D = 0) : D = 0 := by
  rcases hs with rfl | hs
  · rw [zero_smul, dexp_origin] at hd
    exact (smul_eq_zero.mp hd).resolve_left hq
  have h := transport_comm_rate q (a • fromSeed u) D
  simp only [hd, leftSpeed, Submodule.coe_zero, Matrix.zero_mul, smul_zero, Matrix.mul_zero,
    add_zero, zero_add] at h
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) Complex.I_ne_zero
  rw [transport_scale, transport_seed hu, ← turn_hopf hu, turn, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, add_right_inj, smul_right_inj hn] at h
  have he := (algebra_centralizer hu D.property).mp h
  have hz := dexp_axis hu q a D
  rw [hd, Submodule.coe_zero] at hz
  have hzero : axis u 0 = 0 := by simp [axis, SeedCore.V5.B1Restrict.colourPair]
  have hD := (mul_eq_zero.mp (hz.symm.trans hzero)).resolve_left hq
  rw [hD, Complex.ofReal_zero, zero_smul] at he
  exact Subtype.ext he

/-- Przy A = 0 wykładnik jest regularny dla każdego niezerowego q. -/
theorem dexp_bijective (hu : normSq u = 1) (hq : q ≠ 0)
    (hs : a = 0 ∨ Real.sin (q * a) ≠ 0) :
    Function.Bijective (dexp q (a • fromSeed u)) := by
  let L := (dexp q (a • fromSeed u)).toLinearMap
  have hi : Function.Injective L := by
    intro X Y h
    apply sub_eq_zero.mp
    apply dexp_kernel hu hq hs
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

end SeedCore.V5.LieA
