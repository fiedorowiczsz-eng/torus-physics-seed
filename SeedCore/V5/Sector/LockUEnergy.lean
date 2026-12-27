import SeedCore.V5.Sector.LockUMatter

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
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.LockU

/-! Invariance of all four energy contributions.  The electric metric
and the covariant Higgs gradient see the extra parity twice. -/

variable {n : Fin 3 → ℕ}

theorem trPair_parity (k : Mirror) (A B : Mat2) :
    trPair (parity k • A) (parity k • B) = trPair A B := by
  rw [trPair_smul_left, trPair_smul, ← mul_assoc, parity_sq, one_mul]

theorem trPair_rotate (k : Mirror) (A B : Mat2) :
    trPair (rotate k A) (rotate k B) = trPair A B :=
  trPair_conjugate (sigma_unitary k) A B

theorem metric_transform (k : Mirror) (p v : Mom n) :
    metric (momMap k p) (momMap k v) = metric p v := by
  simp only [metric_apply, momentumForm, momMap_apply, electricMap_apply, scalarMap_apply,
    rotateH_apply, Submodule.coe_smul, rotateC_val, trPair_parity, trPair_rotate]

variable [∀ a, NeZero (n a)]

theorem covariantDiff_parity (k : Mirror) (U : Links n) (Φ : Scalar n) (a : Fin 3) (x : Sites n) :
    covariantDiff U (parity k • Φ) a x = parity k • covariantDiff U Φ a x := by
  simp only [covariantDiff, Pi.smul_apply, Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_sub]

theorem bosonic_parity (k : Mirror) (c : Couplings) (U : Links n) (Φ : Scalar n) :
    bosonic c (U, parity k • Φ, 0) = bosonic c (U, Φ, 0) := by
  simp only [bosonic, spatial, quartic, covariantDiff_parity, conjTranspose_smul, star_trivial,
    Pi.smul_apply, Submodule.coe_smul, trPair_parity]

theorem bosonic_transform (k : Mirror) (c : Couplings) (w : Config n Four) :
    bosonic c (bare (configMap k w)) = bosonic c (bare w) := by
  let g := liftGauge n k
  let v : Fields n := (w.1.1, parity k • w.1.2, 0)
  have hU : (gaugeFields g v).1 = linksMap k w.1.1 :=
    funext fun a => funext fun x => lift_rotate k (w.1.1 a x)
  have hΦ : (gaugeFields g v).2.1 = scalarMap k w.1.2 := by
    funext x
    apply Subtype.ext
    change (Complex.I • (sigma k).val) * (parity k • (w.1.2 x).val) *
      (Complex.I • (sigma k).val)ᴴ = (rotateH k (w.1.2 x)).val
    rw [Matrix.mul_smul, Matrix.smul_mul, lift_rotate, rotateH_apply, Submodule.coe_smul,
      rotateC_val]
  have he := bosonic_gauge c g v
  have ht := he.trans (bosonic_parity k c w.1.1 w.1.2)
  rw [bosonic, hU, hΦ] at ht
  exact ht

theorem vEnergy_invariant (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Config n Four) :
    vEnergy (quartet c b q) (configMap k w) = vEnergy (quartet c b q) w := by
  simp only [vEnergy, bosonic_transform, matterTerm_transform, Equiv.sum_comp]

/-- Energy symmetry without any restriction on links, Higgs, spins or momenta. -/
theorem energy_invariant (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (s : World n Four) :
    energy (quartet c b q) (symmetry k s) = energy (quartet c b q) s := by
  rw [energy, symmetry_apply, kinetic]
  change metric (momMap k s.2.1) (momMap k s.2.1) / 2 +
    vEnergy (quartet c b q) (configMap k s.1) + emEnergy s.1.2.1 s.2.2 = _
  rw [metric_transform, vEnergy_invariant]
  rfl

end SeedCore.V5.LockU
