import SeedCore.V5.Sector.CPTestBands

/-!
# Przecięcia zbiorów punktów stałych

Po wprowadzeniu znaku względnego H para C znika przy dowolnej translacji.
Bez narzucania C dwie warstwy o przeciwnych znakach D są jednocześnie
stałe względem parzystości z H i półokresu z H. Na płaszczyznach mają
pełny Gauss, ale nadal istnieje łącze z poprzecznym prądem.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

omit [∀ a, NeZero (n a)] in
theorem C_shiftH_zero (d : Sites n) (s : State2 n)
    (hc : s.1.2 = C s.1.1) (hs : axisTurn (trans d s) = s) :
    s.1.1 = 0 ∧ s.1.2 = 0 := by
  have hd : -shiftSpin d s.1.1 = s.1.1 := congrArg (fun w => w.1.1) hs
  have hp : shiftSpin d s.1.2 = s.1.2 := congrArg (fun w => w.1.2) hs
  rw [hc] at hp
  change C (shiftSpin d s.1.1) = C s.1.1 at hp
  have he := congrArg C hp
  rw [C_twice,C_twice] at he
  rw [he] at hd
  have hh := eq_neg_iff_add_eq_zero.mp hd.symm
  rw [← two_smul ℂ] at hh
  have hz := (smul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨hz,?_⟩
  rw [hc,hz]
  funext x
  simp [C,chargeConj,kramersAntipode]

theorem halfAxis_density_failure (hu : normSq u = 1) (i : Fin 3) (he : Even (n i))
    {q : ℝ} (hq : q ≠ 0) :
    ∃ s : State2 n, halfAxis i s = s ∧
      (∀ x, diracDensity (s.1.2 x) = diracDensity (s.1.1 x)) ∧
      ¬densityAligned u (join u s.1.2 s.1.1) ∧
      ∀ A E : LinkArray n, ¬gaussLaw q 0 (embed u q A) (axisLinks u E)
        (constantHiggs u) 0 (join u s.1.2 s.1.1) := by
  let d := down 1
  let s : State2 n := bandState i d d
  have hh : ¬densityAligned u (join u s.1.2 s.1.1) := by
    intro hal
    have hz := (bands_density (n := n) hu i d d).mp hal
    norm_num [diracInner_self,d,down,diracDensity,normSq] at hz
  refine ⟨s,bands_fixed i he _ _,bands_neutral _ _ _ rfl,hh,?_⟩
  intro A E hg
  have hb : axisSite (n := n) u 0 = 0 := by funext x; simp [axisSite]
  have h := gauss_components hu hq 0 s.1.2 s.1.1 A E
  rw [hb] at h
  exact hh ((densityAligned_iff hu _ _).mpr (h.mp hg).2)

theorem bands_reflect (i : Fin 3) (he : Even (n i)) (p d : DiracSpinor) (x : Sites n) :
    bands i p d (paritySite x) = bands i p d x := by
  have ht := (eq_neg_of_add_eq_zero_left (half_properties i he).2).symm
  have ha : paritySite x + half n i = -(x + half n i) := by
    change -x + half n i = -(x + half n i)
    rw [neg_add,ht]
  unfold bands
  rw [ha]
  simp only [paritySite,Pi.neg_apply,neg_eq_zero]

def striped (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (i : Fin 3) : State2 n :=
  bandState i (chargeConj (down 1)) (down 1)

theorem striped_parity (i : Fin 3) (he : Even (n i)) :
    parityAxis (striped n i) = striped n i := by
  have hz : parityLinks (0 : LinkArray n) = 0 := by funext a x; simp [parityLinks]
  let b := bands (n := n) i (chargeConj (down 1)) (down 1)
  have hc (x : Sites n) : -betaSpin (b x).1 = (b x).1 ∧ betaSpin (b x).2 = (b x).2 := by
    unfold b bands
    rw [C_down]
    split_ifs <;> simp [down,betaSpin]
  have hr (x : Sites n) : b (paritySite x) = b x := bands_reflect i he _ _ x
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext hz hz)
  · funext x
    change -betaSpin (b (paritySite x)).1 = (b x).1
    rw [hr]
    exact (hc x).1
  · funext x
    change betaSpin (b (paritySite x)).2 = (b x).2
    rw [hr]
    exact (hc x).2

theorem striped_gauss (hu : normSq u = 1) (i : Fin 3) (q : ℝ) :
    gaussLaw q 0 (embed u q 0) (axisLinks u 0) (constantHiggs u) 0
      (join u (striped n i).1.2 (striped n i).1.1) :=
  bands_full_gauss hu i _ _ (chargeConj_density _) (down_overlap _) q 0

theorem striped_positive (i : Fin 3) :
    diracDensity ((striped n i).1.1 0) = 2 ∧ diracDensity ((striped n i).1.2 0) = 2 := by
  simp only [striped,bandState,bands,Pi.zero_apply,ite_true,chargeConj_density]
  norm_num [diracDensity,down,normSq]

end SeedCore.V5.CPTest
