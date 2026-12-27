import SeedCore.V5.Sector.AxisFCanonical
import SeedCore.V5.YangMills.B1RestrictMixed

/-!
# Dokładny sektor spinowy

W ramie Hopfa P ma tylko lewą składową, a D tylko prawą. Zerują się
oba współczynniki mieszane skoku oddzielnie. Nie żądamy relacji między
modułami ani fazami P i D. Równość gęstości jest osobnym warunkiem Gaussa.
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

variable {u : SeedPair} {P D : DiracField n}

structure Separated (P D : DiracField n) : Prop where
  right : ∀ x, (P x).2 = 0
  left : ∀ x, (D x).1 = 0

theorem reflectSpin_mix (hu : normSq u = 1) (p d : DiracSpinor) :
    reflectSpin u (mix u p d) = mix u (chi 1 p) (-chi 1 d) := by
  rw [reflectSpin, onSpin_mix (chi_linear _), actSpinor_mix (higgs_in_frame hu),
    one_smul, neg_one_smul]

theorem neg_seed_zero {p : SeedPair} (hp : -p = p) : p = 0 := by
  apply (smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)).mp
  rw [two_smul, ← neg_eq_iff_add_eq_zero]
  exact hp

theorem reflectSpin_mix_iff (hu : normSq u = 1) (p d : DiracSpinor) :
    reflectSpin u (mix u p d) = mix u p d ↔ p.2 = 0 ∧ d.1 = 0 := by
  rw [reflectSpin_mix hu]
  constructor
  · intro h
    have hh := congrArg (unmix u) h
    rw [unmix_mix hu, unmix_mix hu] at hh
    obtain ⟨hl, hr⟩ := Prod.mk.inj hh
    exact ⟨neg_seed_zero (by simpa [chi] using congrArg Prod.snd hl),
      neg_seed_zero (by simpa [chi] using congrArg Prod.fst hr)⟩
  · rintro ⟨hp, hd⟩
    have hl : chi 1 p = p := by apply Prod.ext <;> simp [chi, hp]
    have hr : -chi 1 d = d := by apply Prod.ext <;> simp [chi, hd]
    rw [hl, hr]

theorem reflectSpin_join_iff (hu : normSq u = 1) (P D : DiracField n) :
    (∀ x, reflectSpin u (join u P D x) = join u P D x) ↔ Separated P D := by
  simp only [join, reflectSpin_mix_iff hu]
  exact ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩,
    fun h x => ⟨h.right x, h.left x⟩⟩

theorem reflectSpin_iff (hu : normSq u = 1) (Y : DoubletField n) :
    (∀ x, reflectSpin u (Y x) = Y x) ↔
      ∃ P D, Y = join u P D ∧ Separated P D := by
  constructor
  · intro h
    obtain ⟨⟨P, D⟩, he, _⟩ := decomposition hu Y
    refine ⟨P, D, he.symm, (reflectSpin_join_iff hu P D).mp ?_⟩
    rw [he]
    exact h
  · rintro ⟨P, D, rfl, hs⟩
    exact (reflectSpin_join_iff hu P D).mpr hs

theorem Separated.orthogonal (h : Separated P D) (x y : Sites n) :
    diracInner (P x) (D y) = 0 := by
  simp [diracInner, h.right x, h.left y, pairInner]

theorem Separated.density (h : Separated P D) (hu : normSq u = 1) :
    densityAligned u (join u P D) :=
  (densityAligned_iff hu _ _).mpr fun x => h.orthogonal x x

theorem Separated.mixed (h : Separated P D) (a : Fin 3) (x y : Sites n) :
    mixedCoeff 0 a (P x) (D y) = 0 ∧ mixedCoeff 0 a (D x) (P y) = 0 := by
  have hz : pauli a 0 = 0 := by simpa only [sub_self] using pauli_sub a pole pole
  simp [mixedCoeff, diracInner, hop, h.right, h.left, hz, pairInner]

theorem Separated.current [∀ a, NeZero (n a)] (h : Separated P D) (hu : normSq u = 1)
    (q : ℝ) (A : LinkArray n) : currentAligned u 0 (embed u q A) (join u P D) := by
  apply (currentAligned_iff hu 0 q A P D).mpr
  intro a x
  rw [(h.mixed a x _).1, (h.mixed a x _).2, star_zero]

/-- Lewe i prawe pole nie wnoszą części radialnej chiralnego źródła,
lecz jego część poprzeczna może pozostać. -/
theorem Separated.scalar_iff (h : Separated P D) (hu : normSq u = 1)
    (lam v gY : ℝ) :
    scalarBalanced u lam v gY (join u P D) ↔
      ∀ x, 4 * lam * (1 - v ^ 2) = 0 ∧
        (gY = 0 ∨ pairInner (P x).1 (D x).2 = 0) := by
  rw [scalarBalanced_iff hu]
  refine forall_congr' fun x => ?_
  have hp : diracInner (P x) (axial (P x)) = 0 := by
    simp [diracInner, axial, h.right x, pairInner]
  have hd : diracInner (D x) (axial (D x)) = 0 := by
    simp [diracInner, axial, h.left x, pairInner]
  have hx : diracInner (P x) (axial (D x)) =
      -Complex.I * pairInner (P x).1 (D x).2 := by
    simp only [diracInner, axial, pairInner_smul_right, h.right x]
    simp [pairInner]
  simp [hp, hd, hx, Complex.I_ne_zero]

end SeedCore.V5.AxisF
