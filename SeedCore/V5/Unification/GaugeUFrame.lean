import SeedCore.V5.Unification.UniData

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.GaugeU

/-!
Rama materii o ładunku q reprezentuje lokalne SU(2) × ℝ w U(2).
Faza znika przy sprzęganiu w jednym węźle. Na dwóch końcach łącza
pozostaje jej iloraz, dokładnie skompensowany przez zmianę A.
-/

variable {n : Fin 3 → ℕ}

def gUnit : Gauge n :=
  ⟨fun _ => 1, fun _ => ⟨(isUnitaryMat_one 2).1, (isUnitaryMat_one 2).2, Matrix.det_one⟩⟩

def gComp (g k : Gauge n) : Gauge n :=
  ⟨fun x => g.val x * k.val x, fun x => su2_mul (g.property x) (k.property x)⟩

theorem gComp_unit (g : Gauge n) : gComp g gUnit = g := by
  apply Subtype.ext
  funext x
  exact Matrix.mul_one _

theorem unit_gComp (g : Gauge n) : gComp gUnit g = g := by
  apply Subtype.ext
  funext x
  exact Matrix.one_mul _

theorem gComp_assoc (g k l : Gauge n) : gComp (gComp g k) l = gComp g (gComp k l) := by
  apply Subtype.ext
  funext x
  exact Matrix.mul_assoc _ _ _

theorem dagger_gComp (g : Gauge n) : gComp g.dagger g = gUnit := by
  apply Subtype.ext
  funext x
  exact (g.unitary x).1

theorem gComp_dagger (g : Gauge n) : gComp g g.dagger = gUnit := by
  apply Subtype.ext
  funext x
  exact (g.unitary x).2

def matterFrame (q : ℝ) (g : Gauge n) (h : Sites n → ℝ) : GaugeField n 2 :=
  fun x => fourierPhase (q * h x) • g.val x

private theorem phase_sum (a b : ℝ) :
    fourierPhase (a + b) = fourierPhase a * fourierPhase b := by
  rw [fourierPhase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem phase_unit (a : ℝ) : star (fourierPhase a) * fourierPhase a = 1 := by
  rw [fourierPhase_eq, rot_star_mul_self]

theorem matterFrame_unitary (q : ℝ) (g : Gauge n) (h : Sites n → ℝ) (x : Sites n) :
    IsUnitaryMat (matterFrame q g h x) := by
  constructor
  · rw [matterFrame, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      phase_unit, one_smul, (g.unitary x).1]
  · rw [matterFrame, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (fourierPhase _), phase_unit, one_smul, (g.unitary x).2]

theorem matterFrame_zero (q : ℝ) (g : Gauge n) (x : Sites n) :
    matterFrame q g 0 x = g.val x := by
  simp [matterFrame, fourierPhase]

theorem matterFrame_comp (q : ℝ) (g k : Gauge n) (h l : Sites n → ℝ) (x : Sites n) :
    matterFrame q (gComp g k) (h + l) x = matterFrame q g h x * matterFrame q k l x := by
  simp only [matterFrame, gComp, Pi.add_apply, mul_add, phase_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [mul_comm (fourierPhase _)]

theorem matterFrame_adj (q : ℝ) (g : Gauge n) (h : Sites n → ℝ) (x : Sites n) (K : Mat2) :
    matterFrame q g h x * K * (matterFrame q g h x)ᴴ = g.val x * K * (g.val x)ᴴ := by
  rw [matterFrame, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm (fourierPhase _), phase_unit, one_smul]

theorem matterFrame_spin (q : ℝ) (g : Gauge n) (h : Sites n → ℝ)
    (x : Sites n) (X : IsoSpinor) :
    isoActSpinor (matterFrame q g h x) X =
      fourierPhase (q * h x) • isoActSpinor (g.val x) X :=
  actSpinor_smul _ _ _

theorem matterFrame_charge (q : ℝ) (g : Gauge n) (h : Sites n → ℝ)
    (x : Sites n) (X : IsoSpinor) :
    charge (isoActSpinor (matterFrame q g h x) X) = adj (g.unitary x) (charge X) := by
  rw [charge_gauge (matterFrame_unitary q g h x)]
  exact Subtype.ext (matterFrame_adj q g h x _)

theorem matterFrame_density (q : ℝ) (g : Gauge n) (h : Sites n → ℝ)
    (x : Sites n) (X : IsoSpinor) :
    jrDensity (isoActSpinor (matterFrame q g h x) X) = jrDensity X := by
  have he := jrInner_unitary (matterFrame_unitary q g h x) X X
  rw [jrInner_self, jrInner_self] at he
  exact Complex.ofReal_injective he

variable [∀ a, NeZero (n a)]

/-- Lewe działanie na łącze transportujące spinor od x+a do x.
Znak fazy pochodzi z gwiazdki w definicji parallelLink. -/
theorem parallelLink_covariant (q : ℝ) (g : Gauge n) (h : Sites n → ℝ)
    (U : Links n) (A : LinkArray n) :
    parallelLink q (nonAbelianGaugeTransform g.val U) (gaugeLinks h A) =
      nonAbelianGaugeTransform (matterFrame q g h) (parallelLink q U A) := by
  funext a x
  have hp : star (gridLink q (gaugeLinks h A) a x) =
      fourierPhase (q * h x) * (star (gridLink q A a x) *
        star (fourierPhase (q * h (after a x)))) := by
    unfold gridLink gaugeLinks
    rw [show q * (A a x + (h (after a x) - h x)) =
        q * h (after a x) + q * A a x + -(q * h x) by ring,
      phase_sum, phase_sum, star_mul, star_mul, phase_neg, star_star]
  simp only [parallelLink, nonAbelianGaugeTransform, hp, matterFrame, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]
  congr 1
  ac_rfl

end SeedCore.V5.GaugeU
