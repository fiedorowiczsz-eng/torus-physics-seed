import SeedCore.V5.YangMills.B1YMVariation
import SeedCore.V5.YangMills.B1YMPicard
import SeedCore.V5.YangMills.B1RestrictVelocity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Rzeczywiste potencjały i ich wykładnicze łącza

W konwencji SEED elementem przestrzeni rzeczywistej jest hermitowski
bezśladowy K, a generatorem antyhermitowskim jest iK. Łącza mają zatem
znak + w wykładniku. Na osi jest to dokładnie `embed`, bez logarytmu.
-/

set_option autoImplicit false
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
open scoped ENat
open SeedCore.V5.B1Restrict (MRate hopf_rate relative_constant)

/-- Wartość łącza dla dowolnego potencjału i rzeczywistego sprzężenia. -/
def transport (q : ℝ) (K : Color) : Mat2 :=
  NormedSpace.exp (q • (Complex.I • K.val))

theorem transport_zero (K : Color) : transport 0 K = 1 := by
  rw [transport, zero_smul, NormedSpace.exp_zero]

theorem transport_origin (q : ℝ) : transport q 0 = 1 := by
  rw [transport, Submodule.coe_zero, smul_zero, smul_zero, NormedSpace.exp_zero]

theorem transport_rate (K : Color) (t : ℝ) :
    HasDerivAt (fun s => transport s K) (Complex.I • (K.val * transport t K)) t := by
  refine (hasDerivAt_exp_smul_const' (Complex.I • K.val) t).congr_deriv ?_
  rw [Matrix.smul_mul]
  rfl

theorem transport_su2 (q : ℝ) (K : Color) : IsSU2Mat (transport q K) := by
  have hd (t : ℝ) : HasDerivAt (fun s => transport s K) (linkSpeed (transport t K) (-K)) t := by
    simpa only [linkSpeed, Submodule.coe_neg, Matrix.neg_mul, smul_neg, neg_smul, neg_neg]
      using transport_rate K t
  have hg := fixed_on_line (f := fun t => (transport t K)ᴴ * transport t K)
    (fun t => gram_rate (hd t)) q 0
  have he := fixed_on_line (f := fun t => (transport t K).det)
    (fun t => det_rate (hd t)) q 0
  rw [transport_zero, conjTranspose_one, Matrix.one_mul] at hg
  rw [transport_zero, det_one] at he
  exact ⟨hg, mul_eq_one_comm.mp hg, he⟩

theorem transport_smooth {k : WithTop ℕ∞} (q : ℝ) : ContDiff ℝ k (transport q) := by
  have he : ContDiff ℝ k (NormedSpace.exp : Mat2 → Mat2) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact he.comp ((colorSpace.subtypeL.contDiff.const_smul Complex.I).const_smul q)

theorem transport_scale (q a : ℝ) (K : Color) :
    transport q (a • K) = transport (q * a) K := by
  rw [transport, transport, Submodule.coe_smul, smul_comm Complex.I a, smul_smul]

variable {u : SeedPair}

/-- Identyfikacja z obrotem Hopfa przez wspólne równanie macierzowe. -/
theorem transport_seed (hu : normSq u = 1) (q : ℝ) :
    transport q (fromSeed u) = hopfRot q u := by
  have ht (t : ℝ) : MRate (fun s => transport s (fromSeed u))
      (Complex.I • (blochHiggs u * transport t (fromSeed u))) t :=
    fun i j => entry_rate (transport_rate (fromSeed u) t) i j
  have hh (t : ℝ) : MRate (fun s => hopfRot s u)
      (Complex.I • (blochHiggs u * hopfRot t u)) t := by
    simpa only [Complex.ofReal_one, one_mul] using hopf_rate hu (hasDerivAt_id' t)
  have he := relative_constant (X := fun _ => blochHiggs u)
    (fun _ => (fromSeed u).property) ht hh q
  rw [transport_zero, ← turn_hopf hu 0, turn_zero, conjTranspose_one, Matrix.one_mul] at he
  have h := congrArg (fun M => hopfRot q u * M) he
  simpa only [← Matrix.mul_assoc, (hopf_su2 hu q).2.1, Matrix.one_mul, Matrix.mul_one] using h

variable {n : Fin 3 → ℕ}

/-- Ten sam liniowy typ służy dla A i E. Nie identyfikujemy punktów
o tych samych obrazach wykładniczych. -/
abbrev Potential (n : Fin 3 → ℕ) := Electric n

def links (q : ℝ) (A : Potential n) : Links n := fun a x => transport q (A a x)

theorem links_su2 (q : ℝ) (A : Potential n) (a : Fin 3) (x : Sites n) :
    IsSU2Mat (links q A a x) := transport_su2 _ _

theorem links_smooth {k : WithTop ℕ∞} (q : ℝ) : ContDiff ℝ k (links (n := n) q) :=
  contDiff_pi.mpr fun a => contDiff_pi.mpr fun x =>
    (transport_smooth q).comp (show ContDiff ℝ k (fun A : Potential n => A a x) by fun_prop)

/-- Osadzenie tablicy rzeczywistych współczynników wzdłuż osi SEED. -/
def paint (u : SeedPair) (A : LinkArray n) : Potential n := fun a x => A a x • fromSeed u

theorem links_paint (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    links q (paint u A) = embed u q A := by
  funext a x
  rw [links, paint, transport_scale, transport_seed hu]
  rfl

end SeedCore.V5.LieA
