import SeedCore.V5.Sector.AxisFSymmetry
import SeedCore.V5.Sector.AxisFSpin

/-!
# Dwa testy w centrum SU(2)

Stałe łącza ε I, ε = ±1 są fizyczne na każdej kracie, również okresu
jeden. Dla stałych spinorów część kinetyczna znika. Efektywny wyraz
mieszający chiralności wynosi m + 3r(1−ε) + i gY na pierwszej linii.
Testy z obiema wartościami ε rozdzielają wszystkie trzy parametry.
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
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

variable {u : SeedPair} {c : Couplings} {ε : ℝ}

def centralLinks (n : Fin 3 → ℕ) (ε : ℝ) : Links n := fun _ _ => (ε : ℂ) • (1 : Mat2)

theorem central_group (hε : ε = 1 ∨ ε = -1) (a : Fin 3) (x : Sites n) :
    IsSU2Mat (centralLinks n ε a x) := by
  rcases hε with rfl | rfl <;> norm_num [centralLinks, IsSU2Mat, Matrix.det_fin_two]

theorem hop_pair (r : ℝ) (a : Fin 3) (X : IsoSpinor) :
    onSpin (hop r 1 a) X + onSpin (hop r (-1) a) X =
      (-2 * (r : ℂ)) • onSpin betaSpin X := by
  funext i
  apply Prod.ext <;>
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, onSpin, hop, betaSpin, Complex.ofReal_neg] <;> module

def testSpin (u : SeedPair) : IsoSpinor := mix u (pole, 0) (0, pole)

/-- Ten spinor ma równe dodatnie gęstości, a jego składowe są rozdzielone. -/
theorem testSpin_fixed (hu : normSq u = 1) : reflectSpin u (testSpin u) = testSpin u :=
  (reflectSpin_mix_iff hu _ _).mpr ⟨rfl, rfl⟩

def mixing (c : Couplings) (ε : ℝ) : ℂ :=
  ((c.m + 3 * c.r * (1 - ε) : ℝ) : ℂ) + (c.gY : ℂ) * Complex.I

theorem mixing_neg (c : Couplings) (ε : ℝ) :
    mixing (reverseCouplings c) ε = -mixing c ε := by
  simp only [mixing, reverseCouplings, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

theorem mixing_zero (c : Couplings) :
    mixing c 1 = 0 ∧ mixing c (-1) = 0 ↔ Chiral c := by
  constructor
  · rintro ⟨hp, hn⟩
    have hm := congrArg Complex.re hp
    have hg := congrArg Complex.im hp
    have hr := congrArg Complex.re hn
    simp [mixing] at hm hg hr
    exact ⟨hm, by linarith, hg⟩
  · intro hc
    simp [mixing, hc.mass, hc.wilson, hc.yukawa]

theorem bad_center (hc : ¬Chiral c) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ mixing c ε ≠ 0 := by
  by_cases hp : mixing c 1 = 0
  · exact ⟨-1, Or.inr rfl, fun hn => hc ((mixing_zero c).mp ⟨hp, hn⟩)⟩
  · exact ⟨1, Or.inl rfl, hp⟩

variable [∀ a, NeZero (n a)]

theorem central_operator (m r gY ε : ℝ) (M : Mat2) (X : IsoSpinor) (x : Sites n) :
    jrDiracH m r gY (centralLinks n ε) (fun _ => M) (fun _ => X) x =
      ((m + 3 * r * (1 - ε) : ℝ) : ℂ) • onSpin betaSpin X +
      (gY : ℂ) • isoActSpinor M (onSpin axial X) := by
  simp only [jrDiracH_hopping, centralLinks, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_one, actSpinor_smul, actSpinor_one,
    ← smul_add, hop_pair, Fin.sum_univ_three, onsite, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  module

theorem probe_value (hu : normSq u = 1) (c : Couplings) (ε : ℝ) (x : Sites n) :
    (unmix u (jrDiracH c.m c.r c.gY (centralLinks n ε)
      (constantHiggs u) (fun _ => testSpin u) x)).1.2.1 = mixing c ε := by
  change (unmix u (jrDiracH _ _ _ _ (fun _ => blochHiggs u)
    (fun _ => mix u (pole, 0) (0, pole)) x)).1.2.1 = _
  rw [central_operator, onSpin_mix betaSpin_linear, onSpin_mix axial_linear,
    actSpinor_mix (higgs_in_frame hu), mix_smul, mix_smul, mix_add, unmix_mix hu]
  simp [betaSpin, axial, pole, mixing]

theorem probe_distinguishes (hu : normSq u = 1) (hb : mixing c ε ≠ 0) :
    jrDiracH (reverseCouplings c).m (reverseCouplings c).r (reverseCouplings c).gY
      (centralLinks n ε) (constantHiggs u) (fun _ => testSpin u) ≠
    jrDiracH c.m c.r c.gY (centralLinks n ε) (constantHiggs u) (fun _ => testSpin u) := by
  intro he
  have hh := congrArg (fun Y : DoubletField n => (unmix u (Y 0)).1.2.1) he
  rw [probe_value hu (reverseCouplings c), probe_value hu c, mixing_neg] at hh
  apply hb
  linear_combination -hh / 2

end SeedCore.V5.AxisF
