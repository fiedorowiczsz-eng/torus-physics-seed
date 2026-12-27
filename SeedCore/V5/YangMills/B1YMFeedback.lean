import SeedCore.V5.YangMills.B1YMFlow
import SeedCore.V5.YangMills.B1YMSpinData
import SeedCore.V5.YangMills.B1YMComponents

set_option autoImplicit false
set_option maxHeartbeats 380000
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

namespace Balanced

def datum (n : Fin 3 → ℕ) : Phase n := (((fun _ _ => 1),0,fun _ => spin),0)

theorem datum_physical (n : Fin 3 → ℕ) : Physical (datum n) := by
  intro a x
  simp [datum,IsSU2Mat]

theorem zero_charge : charge spin = 0 := by
  apply color_ext
  intro K
  rw [charge_pair, iso_trace, traceless]
  simp [trPair]

theorem datum_law (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : GaussLaw (datum n) := by
  intro x
  simp [gauss,covDivE,datum,bracket,zero_charge]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem zero_link_slope (c : Couplings) (a : Fin 3) (x : Sites n) (K : Color) :
    fderiv ℝ (bosonic c) (datum n).1 (tangent (datum n).1 (electricTest a x K)) = 0 := by
  apply neg_eq_zero.mp
  rw [electric_bosonic_slope,magnetic_flat (U := (datum n).1.1) (fun _ _ => rfl)]
  simp [linkResponse,covariantDiff,datum,trPair]

theorem zero_scalar_slope (c : Couplings) (x : Sites n) (K : Color) :
    fderiv ℝ (bosonic c) (datum n).1 (tangent (datum n).1 (scalarTest x K)) = 0 := by
  rw [scalar_bosonic_slope]
  simp [datum,adjointLaplacian,covariantDiff,trPair]

/-- Sprzężenie zwrotne od fermionów na danych spełniających więz Gaussa.
Siła elektryczna jest niezerowa dla wszystkich parametrów. Składowa
siły Higgsa jest niezerowa dla gY ≠ 0, także dla v ≠ 0. -/
theorem feedback (c : Couplings) (x : Sites n) :
    trPair ((force c (datum n).1).1 2 x).val axis.val = 6 ∧
    trPair ((force c (datum n).1).2 x).val axis.val = -(8 * c.gY) := by
  constructor
  · rw [electric_source, zero_link_slope, neg_zero, zero_add]
    exact link_value c.r x
  · rw [higgs_source, zero_scalar_slope, neg_zero, zero_sub]
    change -(c.gY * (jrInner spin (isoActSpinor axis.val (onSpin axial spin))).re) = _
    rw [axial_value, mul_comm]

theorem physical_example (c : Couplings) (x : Sites n) :
    ∃ z : ℝ → Phase n, z 0 = datum n ∧ Evolves c z ∧ (∀ t, GaussLaw (z t)) ∧
      HasDerivAt (fun t => trPair ((z t).2.1 2 x).val axis.val) 6 0 ∧
      HasDerivAt (fun t => trPair ((z t).2.2 x).val axis.val) (-(8 * c.gY)) 0 := by
  obtain ⟨z,⟨he,hd⟩,_⟩ := global_Cauchy c _ (datum_physical n)
  have hu : Physical (z 0) := by rw [he]; exact datum_physical n
  have hg : GaussLaw (z 0) := by rw [he]; exact datum_law n
  have hp := ((derivative_prod_iff _ _ _).mp (hd 0)).2
  rw [he] at hp
  have he' : HasDerivAt (fun t => (z t).2.1 2 x) ((force c (datum n).1).1 2 x) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp hp).1 2) x
  have hπ : HasDerivAt (fun t => (z t).2.2 x) ((force c (datum n).1).2 x) 0 :=
    hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp hp).2 x
  refine ⟨z,he,hd,hd.gauss_law hu hg,?_,?_⟩
  · exact ((testMatrix axis).hasFDerivAt.comp_hasDerivAt 0 (color_deriv_iff.mp he')).congr_deriv
      (feedback c x).1
  · exact ((testMatrix axis).hasFDerivAt.comp_hasDerivAt 0 (color_deriv_iff.mp hπ)).congr_deriv
      (feedback c x).2

end Balanced

end SeedCore.V5.B1YM
