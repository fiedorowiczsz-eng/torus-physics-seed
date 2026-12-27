import SeedCore.V5.Charge.ChargeCOperator
import SeedCore.V5.Charge.ChargeCGauss

/-!
# Dowolna baza koloru i słabszy test samej gęstości

Dla endomorfizmu zespolonego działanie obydwu linii jest takie samo
nawet w nieortogonalnej bazie koloru. W ramach Hopfa wystarcza już
porównanie rzeczywistych gęstości na dwóch liniach. To obowiązuje
także w przypadku chiralnym, niezależnie od parametrów JR.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix

theorem arbitrary_basis_eq {T : Internal} (hc : ColourEquivariant T)
    {B C : Mat2} (hB : C * B = 1) {z w : ℂ}
    (h : ∀ P D : DiracSpinor,
      T (isoActSpinor B ![P,D]) = isoActSpinor B ![z • P,w • D]) : z = w := by
  apply line_weights_eq hc pole_unit
  intro P D
  have he := h P D
  rw [equivariant_matrix hc] at he
  have ha := congrArg (isoActSpinor C) he
  rw [← actSpinor_mul, ← actSpinor_mul, hB, actSpinor_one, actSpinor_one] at ha
  rw [mix_as_iso, mix_as_iso, frame_pole, actSpinor_one, actSpinor_one, ha]

theorem no_opposite_basis {T : Internal} (hc : ColourEquivariant T)
    {B C : Mat2} (hB : C * B = 1) {q : ℝ}
    (h : ∀ P D : DiracSpinor, T (isoActSpinor B ![P,D]) =
      isoActSpinor B ![(-(q : ℂ)) • P,(q : ℂ) • D]) : q = 0 := by
  have e := congrArg Complex.re (arbitrary_basis_eq hc hB h)
  simp only [Complex.neg_re,Complex.ofReal_re] at e
  linarith

theorem identical_line_moments {Q : Internal} (hc : ColourEquivariant Q)
    {u : SeedPair} (hu : normSq u = 1) (p : DiracSpinor) :
    chargeDensity Q (mix u p 0) = chargeDensity Q (mix u 0 p) := by
  have hz : diracInner 0 0 = 0 := by simp [diracInner,pairInner]
  simp only [chargeDensity, equivariant_mix hc, map_zero, jrInner_mix hu, hz, zero_add, add_zero]

/-- Żaden równoważny moment nie odtworzy gęstości L5 z przeciwnymi
znakami na wszystkich polach. Wystarczą dwa niezerowe stany testowe. -/
theorem no_opposite_density {Q : Internal} (hc : ColourEquivariant Q)
    {u : SeedPair} (hu : normSq u = 1) {q : ℝ}
    (h : ∀ P D, chargeDensity Q (mix u P D) = jrChargeDensity u q (mix u P D)) :
    q = 0 := by
  let p : DiracSpinor := ((1,0),0)
  have he := identical_line_moments hc hu p
  rw [h, h, jrChargeDensity_mix hu, jrChargeDensity_mix hu] at he
  simp [p,diracDensity,normSq] at he
  linarith

end SeedCore.V5.ChargeC
