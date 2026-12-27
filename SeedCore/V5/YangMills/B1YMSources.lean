import SeedCore.V5.YangMills.B1YMDynamics
import SeedCore.V5.YangMills.B1YMProbes

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Jawna identyfikacja obu źródeł. Różniczka sprzężenia z łączem daje
dokładnie prąd z L5_JRCurrent, a pochodna po polu Higgsa daje lokalny
bilinear chiralny. Wszystkie składowe koloru są dostępne do testowania. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem force_split (c : Couplings) (w : Fields n) (p : Mom n) :
    metric (force c w) p =
      -fderiv ℝ (bosonic c) w (tangent w p) - fderiv ℝ (matter c) w (tangent w p) := by
  have hb := ((bosonic_smooth c (n := n) (k := 1)).differentiable one_ne_zero w).hasFDerivAt
  have hm := ((matter_smooth c (n := n) (k := 1)).differentiable one_ne_zero w).hasFDerivAt
  have he := (potential_deriv c w).unique (hb.add hm)
  rw [force_pair, he, _root_.add_apply]
  ring

theorem electric_source (c : Couplings) (w : Fields n) (a : Fin 3) (x : Sites n) (K : Color) :
    trPair ((force c w).1 a x).val K.val =
      -fderiv ℝ (bosonic c) w (tangent w (electricTest a x K)) +
        jrCurrent K.val c.r w.1 w.2.2 a x := by
  have hd := ((matter_smooth c (n := n) (k := 1)).differentiable one_ne_zero
    (linkCurve w a x K 0)).hasFDerivAt.comp_hasDerivAt 0 (linkCurve_rate w a x K)
  have he := hd.unique
    (jrEnergy_current K.val c.m c.r c.gY w.1 (asMatrices w.2.1) w.2.2 a x)
  rw [linkCurve_zero, map_neg] at he
  rw [← electricTest_pair,force_split,← he, sub_eq_add_neg]

theorem higgs_source (c : Couplings) (w : Fields n) (x : Sites n) (K : Color) :
    trPair ((force c w).2 x).val K.val =
      -fderiv ℝ (bosonic c) w (tangent w (scalarTest x K)) -
        yukawaSource c (w.2.2 x) K := by
  have hd := ((matter_smooth c (n := n) (k := 1)).differentiable one_ne_zero
    (scalarCurve w x K 0)).hasFDerivAt.comp_hasDerivAt 0 (scalarCurve_rate w x K)
  have hm : HasDerivAt (fun t => matter c (scalarCurve w x K t))
      (yukawaSource c (w.2.2 x) K) 0 := by
    simp only [scalarCurve_matter]
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (yukawaSource c (w.2.2 x) K)).const_add (matter c w)
  have he := hd.unique hm
  rw [scalarCurve_zero] at he
  rw [← scalarTest_pair,force_split,he]

end SeedCore.V5.B1YM
