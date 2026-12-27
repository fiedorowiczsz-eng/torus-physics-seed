import SeedCore.V5.Sector.CPTestEmbed
import SeedCore.V5.Sector.CPTestCounter
import SeedCore.V5.YangMills.B1RestrictSources

/-!
# Stałe stany symetrii z łączem i pędem poza osią

Przy H = σ₃ i X = σ₁ bierzemy U = iX oraz E = X na każdej krawędzi.
Obrót H i odwrócenie orientacji osobno zmieniają znaki. Ich złożenie
zachowuje cały stan. Zerowy Gauss i niezerowy spinor nie usuwają tej
przeszkody. To dane początkowe, nie założenie o stanie stacjonarnym.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1General (motion total regular_cap regular_wilson regular_correction
  rescale correction conjugacy scale_total global_zero)
open SeedCore.V5.B1Bridge (units dilate)
open SeedCore.V5.B1Restrict (wilsonEnergy capEnergy faceSum)
open SeedCore.V5.B1Bridge (axisState axis_physical G G_iff)
open SeedCore.V5.B1Restrict (axisLinks axisSite axis_square ad_axis_back
  gaussLaw densityAligned currentAligned scalarBalanced constantHiggs)
open SeedCore.L5_DiracMaxwellTwoSpecies (State2)
open scoped Fin.CommRing

open SeedCore.V5.B1Restrict (transverse transverse_alg transverse_sq pole_matrix
  colourDensity colour_mixed)
namespace Tilt

def X : Color := ⟨transverse,transverse_alg⟩
def U : Mat2 := Complex.I • transverse
def ψ : IsoSpinor := mix pole (chargeConj (down 1)) (down 1)

theorem link_su2 : IsSU2Mat U := by
  simpa [U,turn] using turn_su2 transverse_alg transverse_sq (Real.pi / 2)

theorem red : blochHiggs pole * transverse * (blochHiggs pole)ᴴ = -transverse := by
  rw [blochHiggs_hermitian,pole_matrix]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [transverse,diag₂,Matrix.mul_apply,Fin.sum_univ_two]

theorem spin_fixed :
    isoActSpinor (blochHiggs pole) (YMParity.beta ψ) = ψ := by
  rw [ψ,YMParity.beta,onSpin_mix betaSpin_linear,axis_on_mix pole_unit,C_down]
  simp [betaSpin,down]

theorem spin_charge : charge ψ = 0 := by
  apply color_ext
  intro K
  rw [charge_pair]
  change -colourDensity K.val ψ = _
  rw [ψ,colour_mixed pole_unit K.property,chargeConj_density,down_overlap]
  simp [trPair]

theorem link_fixed : blochHiggs pole * Uᴴ * (blochHiggs pole)ᴴ = U := by
  rw [U,conjTranspose_smul,transverse_alg.1,Matrix.mul_smul,Matrix.smul_mul,red]
  simp

theorem transported : Uᴴ * X.val * U = X.val := by
  change Uᴴ * transverse * U = transverse
  rw [U,conjTranspose_smul,transverse_alg.1,Matrix.smul_mul,transverse_sq,Matrix.smul_mul,
    Matrix.one_mul,smul_smul]
  simp

theorem momentum_fixed :
    blochHiggs pole * (-(Uᴴ * X.val * U)) * (blochHiggs pole)ᴴ = X.val := by
  rw [transported,Matrix.mul_neg,Matrix.neg_mul]
  exact (congrArg Neg.neg red).trans (neg_neg _)

theorem not_stabilized : U * blochHiggs pole * Uᴴ ≠ blochHiggs pole := by
  intro h
  have he := congrArg (fun M : Mat2 => M 0 0) h
  norm_num [U,transverse,pole_matrix,diag₂,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.conjTranspose_apply] at he

theorem not_axial (a : ℝ) : X.val ≠ (a : ℂ) • blochHiggs pole := by
  intro h
  have he := congrArg (fun M : Mat2 => M 0 1) h
  simp [X,transverse,pole_matrix,diag₂] at he

variable {n : Fin 3 → ℕ}

def sample (n : Fin 3 → ℕ) : Data n :=
  ⟨((fun _ _ => U,fun _ => fromSeed pole,fun _ => ψ),(fun _ _ => X),0),
    fun _ _ => link_su2⟩

variable [∀ a, NeZero (n a)]

theorem in_Fix : spaceH pole_unit (sample n) = sample n := by
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · exact funext fun _ => funext fun _ => link_fixed
  · funext x
    change adj (axis_unitary pole_unit) ((1 : ℝ) • fromSeed pole) = fromSeed pole
    rw [one_smul,turn_scalar pole_unit]
  · exact funext fun _ => spin_fixed
  · funext a x
    apply Subtype.ext
    simp only [spaceH,turnH,Function.comp_apply,Pull.onData,Pull.act,YMTurn.pull,YMTurn.mom,
      YMParity.pull,YMParity.mom,YMParity.backward_val,adj,sample]
    exact momentum_fixed
  · funext x
    change adj (axis_unitary pole_unit) ((1 : ℝ) • (0 : Color)) = 0
    rw [smul_zero]
    exact map_zero (adjMap (axis_unitary pole_unit))

theorem fixed_by_translation (d : Sites n) : (YMShift.pull d).onData (sample n) = sample n := rfl

theorem full_gauss (q : ℝ) (x : Sites n) : G q (sample n).val x = 0 := by
  simp [G,sample,covDivE,transported,bracket,spin_charge]

theorem off_axis (q : ℝ) :
    (¬∃ A : LinkArray n, (sample n).val.1.1 = embed pole q A) ∧
    ¬∃ E : LinkArray n, SeedCore.V5.B1Bridge.unpack (sample n).val.2.1 = axisLinks pole E := by
  constructor
  · rintro ⟨A,hA⟩
    have hh := (embed_stabilizes pole_unit q A 0 0).2
    rw [← hA] at hh
    exact not_stabilized hh
  · rintro ⟨E,hE⟩
    exact not_axial (E 0 0) (congrFun (congrFun hE 0) 0)

end Tilt
end SeedCore.V5.CPTest
