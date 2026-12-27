import SeedCore.V5.YangMills.B1GeneralFlow

/-!
# Odbicie pary Higgsa

Zmiana obu znaków (Φ,Π) wiąże sprzężenia gY i −gY, niezależnie od
m i r. Przy gY = 0 jednoznaczność w pełnej przestrzeni fazowej utrzymuje
zerowe dane skalarne dokładnie w zerze, nawet przy dowolnych łączach.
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

variable [∀ a, NeZero (n a)] {W : Links n → ℝ} {c : Couplings} {q : ℝ} {z : ℝ → Phase n}

theorem jr_reverse_higgs (m r gY : ℝ) (U : Links n) (Φ : Sites n → Mat2)
    (Y : DoubletField n) :
    jrDiracH m r (-gY) U (-Φ) Y = jrDiracH m r gY U Φ Y := by
  have he (K : Mat2) (X : IsoSpinor) : onsite m r (-gY) (-K) X = onsite m r gY K X := by
    rw [onsite, ← neg_one_smul ℂ K, actSpinor_smul, neg_one_smul, Complex.ofReal_neg,
      neg_smul, smul_neg, neg_neg]
    rfl
  funext x
  rw [jrDiracH_hopping, Pi.neg_apply, he, jrDiracH_hopping]

theorem spatial_reverse (U : Links n) (Φ : Sites n → Mat2) :
    higgsSpatial U (-Φ) = higgsSpatial U Φ := by
  have he (A B : Mat2) : colourPair (-A - -B) (-A - -B) =
      colourPair (A - B) (A - B) := by
    rw [neg_sub_neg, ← neg_sub, colourPair, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rfl
  simp only [higgsSpatial, Pi.neg_apply, Matrix.mul_neg, Matrix.neg_mul, he]

theorem energy_reverse_higgs (W : Links n → ℝ) (lam v m r gY : ℝ)
    (U F : Links n) (Φ PiH : Sites n → Mat2) (Y : DoubletField n) :
    fullEnergyWith W lam v m r (-gY) U F (-Φ) (-PiH) Y =
      fullEnergyWith W lam v m r gY U F Φ PiH Y := by
  simp only [fullEnergyWith, B1Restrict.kinetic, sitePair, higgsMatter, spatial_reverse,
    higgsPotential, jrEnergy, jr_reverse_higgs, colourPair, Pi.neg_apply,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem canonical_reverse_higgs {lam v m r gY : ℝ} {U F : ℝ → Links n}
    {Φ PiH : ℝ → Sites n → Mat2} {Y : ℝ → DoubletField n}
    (h : CanonicalFor W lam v m r gY q U F Φ PiH Y) :
    CanonicalFor W lam v m r (-gY) q U F (fun t => -Φ t) (fun t => -PiH t) Y := by
  have ha {D : Sites n → Mat2} (hD : AlgSites D) : AlgSites (-D) :=
    fun x => colorSpace.neg_mem (hD x)
  refine ⟨h.group, h.electric, fun t => ha (h.scalar t), fun t => ha (h.momentum t),
    h.linkVelocity, ?_, ?_, ?_, ?_⟩
  · intro t x i j
    exact (h.higgsVelocity t x i j).neg
  · intro t
    obtain ⟨w, hw, hs⟩ := h.spin t
    refine ⟨w, hw, ?_⟩
    simpa only [spinHamilton, energy_reverse_higgs] using hs
  · intro t K hK γ hγ
    obtain ⟨d, hd, he⟩ := h.force t K hK γ hγ
    exact ⟨d, by simpa only [energy_reverse_higgs] using hd, he⟩
  · intro t D hD
    obtain ⟨d, hd, he⟩ := h.source t (-D) (ha hD)
    have hline (s : ℝ) : changeHiggs (-Φ t) D s = -changeHiggs (Φ t) (-D) s := by
      funext x
      simp only [changeHiggs, Pi.neg_apply, smul_neg, neg_add, neg_neg]
    have hpair (P : Sites n → Mat2) : sitePair D (-P) = sitePair (-D) P := by
      simp only [sitePair, colourPair, Pi.neg_apply, Matrix.mul_neg, Matrix.neg_mul]
    exact ⟨d, by simpa only [hline, energy_reverse_higgs] using hd,
      by simpa only [hpair] using he⟩

def parity (s : Phase n) : Phase n :=
  ((s.1.1, -s.1.2.1, s.1.2.2), s.2.1, -s.2.2)

theorem parity_motion (hy : c.gY = 0) (h : motion c W q z) :
    motion c W q (fun t => parity (z t)) := by
  have hh := canonical_reverse_higgs h
  rw [show -c.gY = c.gY by rw [hy, neg_zero]] at hh
  exact hh

/-- Symetria bez założeń o prądzie, transporcie ani gałęzi magnetycznej. -/
theorem zero_higgs (hW : C11 W) (hq : q ≠ 0) (hy : c.gY = 0)
    (h : motion c W q z) {t₀ : ℝ} (hf : (z t₀).1.2.1 = 0) (hp : (z t₀).2.2 = 0)
    (t : ℝ) : (z t).1.2.1 = 0 ∧ (z t).2.2 = 0 := by
  have hi : parity (z t₀) = z t₀ := by
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl ?_)
    · change -(z t₀).1.2.1 = (z t₀).1.2.1
      rw [hf, neg_zero]
    · change -(z t₀).2.2 = (z t₀).2.2
      rw [hp, neg_zero]
  have he : (fun t => parity (z t)) = z :=
    (B1General.global hW hq c t₀ _ (h.group t₀)).unique
      ⟨hi, parity_motion hy h⟩ ⟨rfl, h⟩
  have hzero {A : Scalar n} (ha : -A = A) : A = 0 := by
    apply (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact ha
  exact ⟨hzero (congrArg (fun s : Phase n => s.1.2.1) (congrFun he t)),
    hzero (congrArg (fun s : Phase n => s.2.2) (congrFun he t))⟩

end SeedCore.V5.AxisF
