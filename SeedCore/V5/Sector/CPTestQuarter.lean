import SeedCore.V5.Sector.CPTestSpatial
import SeedCore.V5.YangMills.B1RestrictColour

/-!
# Istotna różnica między i H_u a H_u

Obrót SU(2) o parametrze π/2 ma na spinorach kwadrat −1. Po złożeniu
z dowolną przemienną inwolucją przestrzenną pozostawia tylko zerowy spinor.
Po dopisaniu wspólnej fazy −i powstaje H_u, działające na (P,D) znakami
(+,−). Kontrprzykłady z niezerową materią dotyczą tej drugiej operacji.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing

open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)

variable {n : Fin 3 → ℕ} {u : SeedPair}

def quarter (u : SeedPair) : Mat2 := Complex.I • blochHiggs u

theorem quarter_su2 (hu : normSq u = 1) : IsSU2Mat (quarter u) := by
  simpa [quarter,turn] using turn_su2 (axis_alg u) (axis_square hu) (Real.pi / 2)

theorem quarter_square (hu : normSq u = 1) : quarter u * quarter u = -1 := by
  rw [quarter,Matrix.smul_mul,Matrix.mul_smul,axis_square hu,smul_smul,Complex.I_mul_I,
    neg_one_smul]

theorem corrected_quarter (u : SeedPair) (X : IsoSpinor) :
    (-Complex.I) • isoActSpinor (quarter u) X = isoActSpinor (blochHiggs u) X := by
  rw [quarter,actSpinor_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem axis_on_mix (hu : normSq u = 1) (p d : DiracSpinor) :
    isoActSpinor (blochHiggs u) (mix u p d) = mix u p (-d) := by
  rw [actSpinor_mix (higgs_in_frame hu),one_smul,neg_one_smul]

def bare (u : SeedPair) (f : Sites n → Sites n) (b : IsoSpinor → IsoSpinor)
    (Ψ : DoubletField n) : DoubletField n :=
  fun x => isoActSpinor (quarter u) (b (Ψ (f x)))

theorem bare_twice (hu : normSq u = 1) {f : Sites n → Sites n} (hf : Function.Involutive f)
    {b : IsoSpinor → IsoSpinor} (hb : Function.Involutive b)
    (hc : ∀ M X, b (isoActSpinor M X) = isoActSpinor M (b X)) (Ψ : DoubletField n) :
    bare u f b (bare u f b Ψ) = -Ψ := by
  funext x
  rw [bare,bare,hc,hf x,hb,← actSpinor_mul,quarter_square hu,← neg_one_smul ℂ (1 : Mat2),
    actSpinor_smul,actSpinor_one,neg_one_smul]
  rfl

theorem bare_no_spin (hu : normSq u = 1) {f : Sites n → Sites n} (hf : Function.Involutive f)
    {b : IsoSpinor → IsoSpinor} (hb : Function.Involutive b)
    (hc : ∀ M X, b (isoActSpinor M X) = isoActSpinor M (b X))
    {Ψ : DoubletField n} (h : bare u f b Ψ = Ψ) : Ψ = 0 := by
  have he := bare_twice hu hf hb hc Ψ
  rw [h,h,eq_neg_iff_add_eq_zero,← two_smul ℂ] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem bare_parity_zero (hu : normSq u = 1) {Ψ : DoubletField n}
    (h : bare u paritySite (onSpin betaSpin) Ψ = Ψ) : Ψ = 0 :=
  bare_no_spin (b := onSpin betaSpin) hu paritySite_involutive (fun _ => rfl) (onSpin_comm betaSpin_linear) h

theorem bare_half_zero [∀ a, NeZero (n a)] (hu : normSq u = 1) (i : Fin 3) (he : Even (n i))
    {Ψ : DoubletField n} (h : bare u (fun x => x + half n i) id Ψ = Ψ) : Ψ = 0 :=
  bare_no_spin (f := fun x => x + half n i) (b := id) hu (fun x => (half_action i he x).2) (fun _ => rfl) (fun _ _ => rfl) h

theorem parity_on_join (hu : normSq u = 1) (P D : DiracField n) (x : Sites n) :
    isoActSpinor (blochHiggs u) (onSpin betaSpin (join u P D (paritySite x))) =
      join u (paritySpinor P) (-paritySpinor D) x := by
  rw [join,onSpin_mix betaSpin_linear,axis_on_mix hu]
  rfl

theorem trans_on_join (hu : normSq u = 1) (P D : DiracField n) (d x : Sites n) :
    isoActSpinor (blochHiggs u) (join u P D (x+d)) =
      join u (shiftSpin d P) (-shiftSpin d D) x := by
  rw [join,axis_on_mix hu]
  rfl

end SeedCore.V5.CPTest
