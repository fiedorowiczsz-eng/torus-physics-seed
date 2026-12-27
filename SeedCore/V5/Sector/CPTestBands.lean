import SeedCore.V5.Sector.CPTestCounter

/-!
# Translacja połączona z obrotem H oraz lokalność warunku gęstości

Nawet po dołączeniu względnego minusa w jednej gałęzi półokres jest
symetrią pomiędzy dwoma różnymi węzłami. Dwie warstwy o przeciwnych
znakach D dają niezależne przeszkody dla gęstości i prądu.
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

/-- Wyróżniona warstwa i jej obraz przez translację. -/
def bands (i : Fin 3) (p d : DiracSpinor) (x : Sites n) : DiracSpinor × DiracSpinor :=
  if x i = 0 then (d,p)
  else if (x + half n i) i = 0 then (-d,p) else 0

def bandState (i : Fin 3) (p d : DiracSpinor) : State2 n :=
  ((fun x => (bands i p d x).1,fun x => (bands i p d x).2),0,0)

theorem half_component_ne (i : Fin 3) (he : Even (n i)) : half n i i ≠ 0 := by
  intro h
  apply (half_properties i he).1
  funext j
  by_cases hj : j = i
  · subst j
    exact h
  · simp [half,hj]

theorem bands_shift (i : Fin 3) (he : Even (n i)) (p d : DiracSpinor) (x : Sites n) :
    bands i p d (x + half n i) = (-(bands i p d x).1,(bands i p d x).2) := by
  unfold bands
  rw [(half_action i he x).2]
  by_cases hx : x i = 0
  · have hy : (x + half n i) i ≠ 0 := by
      rw [Pi.add_apply, hx, zero_add]
      exact half_component_ne i he
    simp only [ite_eq_right hy,ite_eq_left hx]
  · by_cases hy : (x + half n i) i = 0
    · simp only [ite_eq_left hy,ite_eq_right hx,neg_neg]
    · simp only [ite_eq_right hy,ite_eq_right hx]
      change (0 : DiracSpinor × DiracSpinor) = (-0,0)
      rw [neg_zero]
      rfl

theorem bands_fixed (i : Fin 3) (he : Even (n i)) (p d : DiracSpinor) :
    halfAxis i (bandState (n := n) i p d) = bandState i p d := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext x
    change -(bands i p d (x+half n i)).1 = (bands i p d x).1
    simp only [bands_shift i he, neg_neg]
  · funext x
    change (bands i p d (x+half n i)).2 = (bands i p d x).2
    simp only [bands_shift i he]

theorem bands_neutral (i : Fin 3) (p d : DiracSpinor) (h : diracDensity p = diracDensity d)
    (x : Sites n) :
    diracDensity (bands i p d x).2 = diracDensity (bands i p d x).1 := by
  have hn : diracDensity (-d) = diracDensity d := by simp [diracDensity,normSq]
  unfold bands
  split_ifs
  · exact h
  · exact h.trans hn.symm
  · rfl

theorem bands_density (hu : normSq u = 1) (i : Fin 3) (p d : DiracSpinor) :
    densityAligned u (join u (bandState (n := n) i p d).1.2 (bandState i p d).1.1) ↔
      diracInner p d = 0 := by
  rw [densityAligned_iff hu]
  constructor
  · intro h
    simpa [bandState,bands] using h 0
  · intro h x
    simp only [bandState,bands]
    split_ifs
    · exact h
    · exact (inner_neg_right p d).trans (by rw [h,neg_zero])
    · simp [diracInner,pairInner]

theorem bands_full_gauss (hu : normSq u = 1) (i : Fin 3) (p d : DiracSpinor)
    (h : diracDensity p = diracDensity d) (ho : diracInner p d = 0) (q : ℝ)
    (A : LinkArray n) :
    gaussLaw q 0 (embed u q A) (axisLinks u 0) (constantHiggs u) 0
      (join u (bandState i p d).1.2 (bandState i p d).1.1) := by
  have hd := (densityAligned_iff hu _ _).mp ((bands_density (n := n) hu i p d).mpr ho)
  intro x K hK
  rw [colourDivergence_axis hu, join, colour_mixed hu hK, hd x]
  simp only [bandState, bands_neutral i p d h x]
  simp [colourPair,divergence,diff]

omit [∀ a, NeZero (n a)] in
theorem down_bond_one (r : ℝ) :
    mixedCoeff r 1 (chargeConj (down 1)) (down 1) = -2 := by
  rw [C_down]
  simp [mixedCoeff,diracInner,pairInner,hop,pauli,linearStep,down]
  ring

theorem bands_not_aligned (hu : normSq u = 1) (i : Fin 3) (r q : ℝ) (A : LinkArray n) :
    let s : State2 n := bandState i (chargeConj (down 1)) (down 1)
    ¬currentAligned u r (embed u q A) (join u s.1.2 s.1.1) := by
  let d := down 1
  obtain ⟨a,ha,hm⟩ : ∃ a : Fin 3, i ≠ a ∧ mixedCoeff r a (chargeConj d) d ≠ 0 := by
    by_cases hi : i = 0
    · exact ⟨1,by simp [hi],by dsimp only [d]; rw [down_bond_one]; norm_num⟩
    · exact ⟨0,hi,by dsimp only [d]; rw [down_bond]; simp⟩
  intro s hal
  have hb := (currentAligned_iff hu r q A s.1.2 s.1.1).mp hal a 0
  have h₀ : bands i (chargeConj d) d (0 : Sites n) = (d,chargeConj d) := by simp [bands]
  have h₁ : bands i (chargeConj d) d (after a (0 : Sites n)) = (d,chargeConj d) := by
    simp [bands,after,ha]
  change mixedCoeff r a (bands i (chargeConj d) d (0 : Sites n)).2
    (bands i (chargeConj d) d (after a 0)).1 =
    star (mixedCoeff r a (bands i (chargeConj d) d (0 : Sites n)).1
      (bands i (chargeConj d) d (after a 0)).2) at hb
  rw [h₀,h₁] at hb
  have hx := sub_eq_zero.mpr hb
  change mixedCoeff r a (chargeConj d) d - star (mixedCoeff r a d (chargeConj d)) = 0 at hx
  rw [C_mixed_defect] at hx
  exact mul_ne_zero (by norm_num) hm hx

theorem halfAxis_obstruction (hu : normSq u = 1) (i : Fin 3) (he : Even (n i)) (r q : ℝ) :
    ∃ s : State2 n, halfAxis i s = s ∧
      (∀ x, diracDensity (s.1.2 x) = diracDensity (s.1.1 x)) ∧
      gaussLaw q 0 (embed u q s.2.1) (axisLinks u s.2.2) (constantHiggs u) 0
        (join u s.1.2 s.1.1) ∧
      ¬currentAligned u r (embed u q s.2.1) (join u s.1.2 s.1.1) :=
  ⟨bandState i (chargeConj (down 1)) (down 1),bands_fixed i he _ _,
    bands_neutral _ _ _ (chargeConj_density _),
    bands_full_gauss hu i _ _ (chargeConj_density _) (down_overlap _) q 0,
    bands_not_aligned hu i r q 0⟩

end SeedCore.V5.CPTest
