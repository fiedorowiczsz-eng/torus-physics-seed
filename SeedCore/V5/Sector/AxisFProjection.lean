import SeedCore.V5.Sector.AxisFCanonical
import SeedCore.V5.YangMills.B1RestrictRigidity

/-!
# Rzut na kierunek H z niezmienniczości względem półobrotu

Tożsamość dla prądu ma charakter lokalny. Działa nawet na macierzach
łączy spoza SU(2), bez wyboru kąta i bez hipotez o strumieniu.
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
open SeedCore.V5.B1Restrict

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

variable {u v : SeedPair} {K : Mat2}

theorem mirror_fixed_iff (hv : normSq v = 1) (u : SeedPair) (K : Mat2) :
    blochHiggs u * K * blochHiggs v = K ↔ K * blochHiggs v = blochHiggs u * K := by
  constructor
  · intro h
    have hh := congrArg (· * blochHiggs v) h
    change blochHiggs u * K * blochHiggs v * blochHiggs v = K * blochHiggs v at hh
    rw [Matrix.mul_assoc, axis_square hv, Matrix.mul_one] at hh
    exact hh.symm
  · intro h
    rw [← h, Matrix.mul_assoc, axis_square hv, Matrix.mul_one]

theorem mirror_alg_iff (hu : normSq u = 1) (hK : IsSu2Alg K) :
    blochHiggs u * K * blochHiggs u = K ↔ K = (axis u K : ℂ) • blochHiggs u :=
  (mirror_fixed_iff hu u K).trans (algebra_centralizer hu hK)

/-- Dwukrotność rzutu osiowego to suma generatora i jego obrazu. -/
theorem mirror_sum (hu : normSq u = 1) (hK : IsSu2Alg K) :
    K + blochHiggs u * K * blochHiggs u = ((2 * axis u K : ℝ) : ℂ) • blochHiggs u := by
  have hh : IsUnitaryMat (blochHiggs u) :=
    ⟨by rw [blochHiggs_hermitian, axis_square hu], by rw [blochHiggs_hermitian, axis_square hu]⟩
  have ha := conjugate_alg hh hK
  rw [blochHiggs_hermitian] at ha
  have hb : IsSu2Alg (K + blochHiggs u * K * blochHiggs u) :=
    ⟨by rw [Matrix.conjTranspose_add, hK.1, ha.1], by rw [Matrix.trace_add, hK.2, ha.2, add_zero]⟩
  have he : axis u (K + blochHiggs u * K * blochHiggs u) = 2 * axis u K := by
    rw [axis, colourPair, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc _ (blochHiggs u)
      (blochHiggs u), axis_square hu, Matrix.mul_one, Matrix.trace_mul_comm (blochHiggs u),
      Complex.add_re, axis, colourPair]
    ring
  rw [← he]
  apply (algebra_centralizer hu hb).mp
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc _ (blochHiggs u) (blochHiggs u),
    axis_square hu, Matrix.mul_one, ← Matrix.mul_assoc (blochHiggs u) (blochHiggs u * K),
    ← Matrix.mul_assoc (blochHiggs u) (blochHiggs u), axis_square hu, Matrix.one_mul,
    add_comm]

theorem twist_bond (r : ℝ) (a : Fin 3) (M : Mat2) (X Y : IsoSpinor) :
    jrBond (-r) a M (onSpin (chi (-Complex.I)) X) (onSpin (chi (-Complex.I)) Y) =
      jrBond r a M X Y := by
  rw [jrBond, chi_transport, twistSpin_inner phase_unit]
  rfl

variable [∀ a, NeZero (n a)] {w : Sites n → SeedPair}

/-- Kowariancja pełnego prądu dla zmiennej ramy. -/
theorem mirror_current (hw : ∀ x, normSq (w x) = 1) (K : Mat2) (r : ℝ)
    (U : NonAbelianLinks n 2) (Y : DoubletField n) (a : Fin 3) (x : Sites n) :
    jrCurrent (blochHiggs (w x) * K * blochHiggs (w x)) (-r)
      (nonAbelianGaugeTransform (rotation w) U)
      (Gauge.spin (rotation w) (twistSpin (-Complex.I) Y)) a x =
      jrCurrent K r U Y a x := by
  have hh := jrCurrent_gauge K (-r) U (twistSpin (-Complex.I) Y) (rotation w)
    (rotation_group hw).unitary a x
  rw [show rotation w x * K * (rotation w x)ᴴ = _ from rotation_pair (w x) (w x) K] at hh
  refine hh.trans ?_
  rw [jrCurrent_eval, jrCurrent_eval, twistSpin, twistSpin, twist_bond]

theorem projected_current (hu : normSq u = 1) (hK : IsSu2Alg K)
    (U : NonAbelianLinks n 2) (Y : DoubletField n) (a : Fin 3) (x : Sites n)
    (h : jrCurrent (blochHiggs u * K * blochHiggs u) 0 U Y a x = jrCurrent K 0 U Y a x) :
    jrCurrent K 0 U Y a x = axis u K * jrCurrent (blochHiggs u) 0 U Y a x := by
  have h₁ := jrCurrent_linear K (blochHiggs u * K * blochHiggs u) 1 1 0 U Y
  have h₂ := jrCurrent_linear (blochHiggs u) 0 (2 * axis u K) 0 0 U Y
  rw [Complex.ofReal_one, one_smul, one_smul, one_smul, one_smul, mirror_sum hu hK] at h₁
  rw [Complex.ofReal_zero, zero_smul, add_zero, zero_smul, add_zero, h₁] at h₂
  have he := congrFun (congrFun h₂ a) x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h] at he
  linarith

end SeedCore.V5.AxisF
