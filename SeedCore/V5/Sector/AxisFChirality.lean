import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Chiralność dubletu na pełnej kracie

Czynnik z pozwala skompensować fazę i w obrocie izospinu. Rachunek
obejmuje obie orientacje każdego łącza oraz dowolny, zmienny Higgs.
Nie zakładamy unitarności ani przemienności łączy.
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
open Matrix

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

/-- Faza razy diag(+1,−1) w bazie Weyla. -/
def chi (z : ℂ) (p : DiracSpinor) : DiracSpinor := (z • p.1, (-z) • p.2)

theorem chi_linear (z : ℂ) : SpinLinear (chi z) := by
  intro c d p v
  apply Prod.ext <;>
    simp only [chi, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module

theorem chi_hop (z : ℂ) (r s : ℝ) (a : Fin 3) (p : DiracSpinor) :
    hop (-r) s a (chi z p) = chi z (hop r s a p) := by
  apply Prod.ext <;> simp only [chi, hop, pauli_smul, Complex.ofReal_neg] <;> module

theorem chi_beta (z : ℂ) (p : DiracSpinor) :
    betaSpin (chi z p) = -chi z (betaSpin p) := by
  simp [betaSpin, chi]

theorem chi_axial (z : ℂ) (p : DiracSpinor) :
    axial (chi z p) = -chi z (axial p) := by
  apply Prod.ext <;> simp only [chi, axial, Prod.fst_neg, Prod.snd_neg] <;> module

def twistSpin (z : ℂ) (Y : DoubletField n) : DoubletField n :=
  fun x => onSpin (chi z) (Y x)

theorem twistSpin_smul (z c : ℂ) (Y : DoubletField n) :
    twistSpin z (c • Y) = c • twistSpin z Y := by
  funext x i
  simpa only [zero_smul, add_zero] using! chi_linear z c 0 (Y x i) 0

theorem chi_inner {z : ℂ} (hz : star z * z = 1) (p d : DiracSpinor) :
    diracInner (chi z p) (chi z d) = diracInner p d := by
  simp only [diracInner, chi, pairInner_smul_left, pairInner_smul_right,
    star_neg, ← mul_assoc, neg_mul_neg, mul_eq_one_comm.mp hz, one_mul]

theorem twistSpin_inner {z : ℂ} (hz : star z * z = 1) (X Y : IsoSpinor) :
    jrInner (onSpin (chi z) X) (onSpin (chi z) Y) = jrInner X Y :=
  Finset.sum_congr rfl fun i _ => chi_inner hz (X i) (Y i)

theorem twistSpin_rate (z : ℂ) {Y : ℝ → DoubletField n} {V : DoubletField n}
    {t : ℝ} (hd : HasDerivAt Y V t) :
    HasDerivAt (fun s => twistSpin z (Y s)) (twistSpin z V) t := by
  refine hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun i => ?_
  have h := (derivative_prod_iff _ _ _).mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd x) i)
  exact (h.1.const_smul z).prodMk (h.2.const_smul (-z))

theorem chi_onsite (z : ℂ) (m r gY : ℝ) (Φ : Mat2) (X : IsoSpinor) :
    onsite (-m) (-r) (-gY) Φ (onSpin (chi z) X) =
      onSpin (chi z) (onsite m r gY Φ X) := by
  simp only [onsite, ← onSpin_comm axial_linear, ← onSpin_comm (chi_linear z)]
  funext i
  simp only [onSpin, Pi.add_apply, Pi.smul_apply]
  rw [chi_beta, chi_axial, chi_linear]
  simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  module

theorem chi_transport (z : ℂ) (r s : ℝ) (a : Fin 3) (M : Mat2) (X : IsoSpinor) :
    isoActSpinor M (onSpin (hop (-r) s a) (onSpin (chi z) X)) =
      onSpin (chi z) (isoActSpinor M (onSpin (hop r s a) X)) := by
  rw [onSpin_comm (chi_linear z)]
  exact congrArg (isoActSpinor M) (funext fun i => chi_hop z r s a (X i))

theorem chi_add (z : ℂ) (X Y : IsoSpinor) :
    onSpin (chi z) (X + Y) = onSpin (chi z) X + onSpin (chi z) Y := by
  funext i
  simpa only [one_smul] using! chi_linear z 1 1 (X i) (Y i)

theorem chi_smul (z c : ℂ) (X : IsoSpinor) :
    onSpin (chi z) (c • X) = c • onSpin (chi z) X := by
  funext i
  simpa only [zero_smul, add_zero] using! chi_linear z c 0 (X i) 0

variable [∀ a, NeZero (n a)]

/-- Dokładne sprzężenie operatorów. Masa, obie części Wilsona oraz
sprzężenie chiralne zmieniają znak równocześnie. -/
theorem jr_twist (z : ℂ) (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (Y : DoubletField n) :
    jrDiracH (-m) (-r) (-gY) U Φ (twistSpin z Y) =
      twistSpin z (jrDiracH m r gY U Φ Y) := by
  funext x
  simp only [jrDiracH_hopping, twistSpin, chi_onsite, Fin.sum_univ_three,
    chi_transport, chi_add, chi_smul]

theorem jrEnergy_twist {z : ℂ} (hz : star z * z = 1) (m r gY : ℝ)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (Y : DoubletField n) :
    jrEnergy (-m) (-r) (-gY) U Φ (twistSpin z Y) = jrEnergy m r gY U Φ Y := by
  simp only [jrEnergy, jr_twist, twistSpin, twistSpin_inner hz]

end SeedCore.V5.AxisF
