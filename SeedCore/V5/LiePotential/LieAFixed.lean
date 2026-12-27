import SeedCore.V5.LiePotential.LieASymmetry
import SeedCore.V5.LiePotential.LieAAxis
import SeedCore.V5.YangMills.B1RestrictMixed

/-!
# Zanik poprzecznych gęstości i prądów

Izospin o wartości własnej +1 zamyka się w dodatniej przestrzeni
własnej operacji spinowej, a izospin o wartości −1 w ujemnej. Każdy
ze współczynników mieszanych znika osobno, dla każdego potencjału.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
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
open SeedCore.V5.B1Restrict (densityAligned densityAligned_iff currentAligned currentAligned_iff
  scalarBalanced scalarBalanced_iff)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings}

namespace Grading

variable (T : Grading n c)

def Split (P D : DiracField n) : Prop :=
  ∀ x, T.op x (P x) = P x ∧ T.op x (D x) = -D x

theorem spin_join (hu : normSq u = 1) (P D : DiracField n) (x : Sites n) :
    T.spinSymmetry u (join u P D) x = mix u (T.op x (P x)) (-(T.op x (D x))) := by
  change isoActSpinor (blochHiggs u) (onSpin (T.op x) (mix u (P x) (D x))) = _
  rw [onSpin_mix (T.spin_linear x), actSpinor_mix (higgs_in_frame hu), one_smul, neg_one_smul]

theorem split_iff (hu : normSq u = 1) (P D : DiracField n) :
    T.spinSymmetry u (join u P D) = join u P D ↔ T.Split P D := by
  constructor
  · intro h x
    have e := congrArg (unmix u) (congrFun h x)
    rw [T.spin_join hu, join, unmix_mix hu, unmix_mix hu] at e
    exact ⟨congrArg Prod.fst e, neg_eq_iff_eq_neg.mp (congrArg Prod.snd e)⟩
  · intro h
    funext x
    rw [T.spin_join hu, (h x).1, (h x).2, neg_neg]
    rfl

theorem opposite {x : Sites n} {p d : DiracSpinor}
    (hp : T.op x p = p) (hd : T.op x d = -d) : diracInner p d = 0 := by
  have hh : diracInner p (-d) = -diracInner p d := by
    simp [diracInner, pairInner, add_comm, add_left_comm, add_assoc]
  have h := T.isometry x p d
  rw [hp, hd, hh] at h
  linear_combination (-1 / 2 : ℂ) * h

theorem split_density (hu : normSq u = 1) {P D : DiracField n} (hs : T.Split P D) :
    densityAligned u (join u P D) :=
  (densityAligned_iff hu _ _).mpr fun x => T.opposite (hs x).1 (hs x).2

theorem split_current (hu : normSq u = 1) {P D : DiracField n} (hs : T.Split P D)
    (q : ℝ) (A : LinkArray n) :
    currentAligned u c.r (embed u q A) (join u P D) := by
  apply (currentAligned_iff hu _ _ _ _ _).mpr
  intro a x
  have hn (p : DiracSpinor) : hop c.r 1 a (-p) = -hop c.r 1 a p := by
    simpa only [neg_one_smul, zero_smul, add_zero] using
      hop_linear c.r 1 a (-1) 0 p p
  have he : mixedCoeff c.r a (P x) (D (after a x)) = 0 :=
    T.opposite (hs x).1 (by rw [T.ahead, (hs _).2, hn])
  have hd : diracInner (hop c.r 1 a (P (after a x))) (D x) = 0 :=
    T.opposite (by rw [T.ahead, (hs _).1]) (hs x).2
  rw [he, mixedCoeff, diracInner, star_add, pairInner_conj, pairInner_conj]
  exact hd.symm

theorem aligned (hu : normSq u = 1) {Ψ : DoubletField n}
    (h : T.spinSymmetry u Ψ = Ψ) (q : ℝ) (A : LinkArray n) :
    densityAligned u Ψ ∧ currentAligned u c.r (embed u q A) Ψ := by
  obtain ⟨⟨P,D⟩,hp,_⟩ := decomposition hu Ψ
  change join u P D = Ψ at hp
  rw [← hp] at h ⊢
  have hs := (T.split_iff hu P D).mp h
  exact ⟨T.split_density hu hs,T.split_current hu hs q A⟩

/-- Przy gY ≠ 0 symetria wycina źródło poprzeczne, ale do zachowania
stałej wartości pola pozostaje warunek na źródło podłużne. -/
theorem split_balance_iff (hu : normSq u = 1) {P D : DiracField n} (hs : T.Split P D) :
    scalarBalanced u c.lam c.v c.gY (join u P D) ↔
      ∀ x, 4 * c.lam * (1 - c.v ^ 2) =
        c.gY * ((diracInner (D x) (axial (D x))).re -
          (diracInner (P x) (axial (P x))).re) := by
  rw [scalarBalanced_iff hu]
  refine forall_congr' fun x => and_iff_left ?_
  rcases T.yukawa with h | h
  · exact Or.inl h
  right
  apply T.opposite (hs x).1
  rw [h, (hs x).2]
  simpa only [neg_one_smul, zero_smul, add_zero] using axial_linear (-1) 0 (D x) (D x)

theorem fixes_axis (hu : normSq u = 1) (Ψ : DoubletField n) (A E : LinkArray n) :
    T.symmetry hu (axisState u Ψ A E) = axisState u (T.spinSymmetry u Ψ) A E := by
  have h : adj (seed_unitary hu) (fromSeed u) = fromSeed u := by
    simpa only [one_smul] using halfTurn_fixed hu 1
  have hz : adj (seed_unitary hu) 0 = 0 := map_zero (adjMap (seed_unitary hu))
  simp only [axisState, state, symmetry_apply, rotateMom_apply, ← paint_neg, paint,
    halfTurn_fixed hu, seedField, h, Pi.zero_apply, hz]
  rfl

theorem axis_energy (hu : normSq u = 1) (q : ℝ) (Ψ : DoubletField n) (A E : LinkArray n) :
    axisEnergy c u q (T.spinSymmetry u Ψ) A E = axisEnergy c u q Ψ A E := by
  rw [axisEnergy, ← T.fixes_axis hu, T.preserves_energy]
  rfl

end Grading
end SeedCore.V5.LieA
