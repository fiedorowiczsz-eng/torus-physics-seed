import SeedCore.V5.Sector.AxisFChirality
import SeedCore.V5.YangMills.B1RestrictGaugeMotion

/-!
# Symetria całego hamiltonianu i wszystkich testów kanonicznych

Najpierw wykonujemy obrót chiralny z fazą −i. W drugiej części stosujemy
lokalne cechowanie SU(2) przez i H(x), więc fazy skracają się na dublecie.
Nie ograniczamy danych do osi. Równania siły i źródła są testowane także
w kierunkach poprzecznych do H(x).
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

def rotation (u : Sites n → SeedPair) : GaugeField n 2 :=
  fun x => Complex.I • blochHiggs (u x)

theorem rotation_group {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1) :
    Gauge.group (rotation u) := by
  intro x
  simpa only [rotation, turn, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.ofReal_zero, Complex.ofReal_one, zero_smul, zero_add, one_mul] using
    turn_su2 (axis_alg (u x)) (axis_square (hu x)) (Real.pi / 2)

theorem rotation_pair (u v : SeedPair) (K : Mat2) :
    (Complex.I • blochHiggs u) * K * (Complex.I • blochHiggs v)ᴴ =
      blochHiggs u * K * blochHiggs v := by
  rw [Matrix.conjTranspose_smul, blochHiggs_hermitian, Complex.star_def,
    Complex.conj_I, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul]

def reflectSpin (u : SeedPair) (X : IsoSpinor) : IsoSpinor :=
  isoActSpinor (blochHiggs u) (onSpin (chi 1) X)

theorem spin_rotation (u : Sites n → SeedPair) (Y : DoubletField n) (x : Sites n) :
    Gauge.spin (rotation u) (twistSpin (-Complex.I) Y) x = reflectSpin (u x) (Y x) := by
  have he (X : IsoSpinor) : Complex.I • onSpin (chi (-Complex.I)) X = onSpin (chi 1) X := by
    funext i
    apply Prod.ext <;> simp [onSpin, chi, smul_smul, Complex.I_mul_I]
  rw [Gauge.spin, rotation, twistSpin, actSpinor_smul, ← onSpin_comm (chi_linear _),
    he, onSpin_comm (chi_linear _)]
  rfl

theorem reflectSpin_sq {u : SeedPair} (hu : normSq u = 1) (X : IsoSpinor) :
    reflectSpin u (reflectSpin u X) = X := by
  rw [reflectSpin, reflectSpin, onSpin_comm (chi_linear _), ← actSpinor_mul,
    axis_square hu, actSpinor_one]
  funext i
  simp [onSpin, chi]

theorem reflectSpin_inner {u : SeedPair} (hu : normSq u = 1) (X Y : IsoSpinor) :
    jrInner (reflectSpin u X) (reflectSpin u Y) = jrInner X Y := by
  have hh : IsUnitaryMat (blochHiggs u) :=
    ⟨by rw [blochHiggs_hermitian, axis_square hu], by rw [blochHiggs_hermitian, axis_square hu]⟩
  rw [reflectSpin, reflectSpin, jrInner_unitary hh, twistSpin_inner (by simp)]

variable [∀ a, NeZero (n a)] {W : GaugeAction n}
variable {lam v m r gY q : ℝ} {Y : ℝ → DoubletField n}
variable {U F : ℝ → NonAbelianLinks n 2} {Φ PiH : ℝ → Sites n → Mat2}

theorem energy_twist {z : ℂ} (hz : star z * z = 1) (W : GaugeAction n)
    (lam v m r gY : ℝ) (U F : NonAbelianLinks n 2) (Φ PiH : Sites n → Mat2)
    (Y : DoubletField n) :
    fullEnergyWith W lam v (-m) (-r) (-gY) U F Φ PiH (twistSpin z Y) =
      fullEnergyWith W lam v m r gY U F Φ PiH Y := by
  rw [fullEnergyWith, higgsMatter, jrEnergy_twist hz]
  rfl

theorem canonical_twist {z : ℂ} (hz : star z * z = 1)
    (h : CanonicalFor W lam v m r gY q U F Φ PiH Y) :
    CanonicalFor W lam v (-m) (-r) (-gY) q U F Φ PiH (fun t => twistSpin z (Y t)) := by
  refine ⟨h.group, h.electric, h.scalar, h.momentum, h.linkVelocity, h.higgsVelocity, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨w, hw, hs⟩ := h.spin t
    refine ⟨_, twistSpin_rate z hw, ?_⟩
    rw [full_spin_iff _ _ _ _ _ _ _ _ _ _ (h.scalar t) _ _] at hs ⊢
    rw [hs, twistSpin_smul, jr_twist]
  · intro t K hK γ hγ
    obtain ⟨d, hd, he⟩ := h.force t K hK γ hγ
    exact ⟨d, by simpa only [energy_twist hz] using hd, he⟩
  · intro t D hD
    obtain ⟨d, hd, he⟩ := h.source t D hD
    exact ⟨d, by simpa only [energy_twist hz] using hd, he⟩

theorem phase_unit : star (-Complex.I) * (-Complex.I) = 1 := by
  simp [Complex.I_mul_I]

variable {u : Sites n → SeedPair}

theorem energy_reflection (hW : Gauge.invariant W) (hu : ∀ x, normSq (u x) = 1)
    (lam v m r gY : ℝ) (U F : NonAbelianLinks n 2) (Φ PiH : Sites n → Mat2)
    (Y : DoubletField n) :
    fullEnergyWith W lam v (-m) (-r) (-gY)
      (nonAbelianGaugeTransform (rotation u) U) (Gauge.edges (rotation u) F)
      (Gauge.sites (rotation u) Φ) (Gauge.sites (rotation u) PiH)
      (Gauge.spin (rotation u) (twistSpin (-Complex.I) Y)) =
      fullEnergyWith W lam v m r gY U F Φ PiH Y := by
  rw [Gauge.full_invariant hW (rotation_group hu).unitary, energy_twist phase_unit]

theorem canonical_reflection (hW : Gauge.invariant W) (hu : ∀ x, normSq (u x) = 1)
    (h : CanonicalFor W lam v m r gY q U F Φ PiH Y) :
    CanonicalFor W lam v (-m) (-r) (-gY) q
      (fun t => nonAbelianGaugeTransform (rotation u) (U t))
      (fun t => Gauge.edges (rotation u) (F t))
      (fun t => Gauge.sites (rotation u) (Φ t))
      (fun t => Gauge.sites (rotation u) (PiH t))
      (fun t => Gauge.spin (rotation u) (twistSpin (-Complex.I) (Y t))) :=
  Gauge.rotate hW (rotation_group hu) (canonical_twist phase_unit h)

end SeedCore.V5.AxisF
