import SeedCore.V5.Sector.CPTestAlignment

/-!
# Ostre kryterium w jednorodnej parze sprzężonej

Na każdym łączu oba końce mają ten sam spinor. Człon Wilsona w elemencie
mieszanym znika przez antysymetrię klina. Trzy macierze Pauliego mierzą
wszystkie trzy współczynniki symetrycznego iloczynu chiralności. Warunek
zerowy dopuszcza dokładnie pojedynczą chiralność, w tym zerowy spinor.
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

variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem mixed_pair_x (r : ℝ) (v : DiracSpinor) :
    mixedCoeff r 0 (chargeConj v) v =
      -2 * Complex.I * (v.1.1 * v.2.1 - v.1.2 * v.2.2) := by
  simp only [mixedCoeff,diracInner,chargeConj,hop,pairInner,kramersAntipode,pauli,
    linearStep,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,star_neg,star_star,Complex.ofReal_one]
  ring

theorem mixed_pair_y (r : ℝ) (v : DiracSpinor) :
    mixedCoeff r 1 (chargeConj v) v =
      2 * (v.1.1 * v.2.1 + v.1.2 * v.2.2) := by
  simp only [mixedCoeff,diracInner,chargeConj,hop,pairInner,kramersAntipode,pauli,
    linearStep,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,star_neg,star_star,Complex.ofReal_one]
  linear_combination -2 * (v.1.1 * v.2.1 + v.1.2 * v.2.2) * Complex.I_sq

theorem mixed_pair_z (r : ℝ) (v : DiracSpinor) :
    mixedCoeff r 2 (chargeConj v) v =
      2 * Complex.I * (v.1.2 * v.2.1 + v.1.1 * v.2.2) := by
  simp only [mixedCoeff,diracInner,chargeConj,hop,pairInner,kramersAntipode,pauli,
    linearStep,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,star_neg,star_star,Complex.ofReal_one]
  ring

theorem symmetric_zero (v : DiracSpinor) (h₁ : v.1.1 * v.2.1 = 0)
    (h₂ : v.1.2 * v.2.2 = 0) (h₃ : v.1.2 * v.2.1 + v.1.1 * v.2.2 = 0) :
    v.1 = 0 ∨ v.2 = 0 := by
  by_cases ha : v.1.1 = 0
  · by_cases hb : v.1.2 = 0
    · exact Or.inl (Prod.ext ha hb)
    · rw [ha,zero_mul,add_zero] at h₃
      exact Or.inr (Prod.ext ((mul_eq_zero.mp h₃).resolve_left hb)
        ((mul_eq_zero.mp h₂).resolve_left hb))
  · have hc := (mul_eq_zero.mp h₁).resolve_left ha
    rw [hc,mul_zero,zero_add] at h₃
    exact Or.inr (Prod.ext hc ((mul_eq_zero.mp h₃).resolve_left ha))

theorem mixed_pair_iff (r : ℝ) (v : DiracSpinor) :
    (∀ a, mixedCoeff r a (chargeConj v) v = 0) ↔ v.1 = 0 ∨ v.2 = 0 := by
  constructor
  · intro h
    have hx := h 0
    have hy := h 1
    have hz := h 2
    rw [mixed_pair_x] at hx
    rw [mixed_pair_y] at hy
    rw [mixed_pair_z] at hz
    have he := (mul_eq_zero.mp hx).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    refine symmetric_zero v ?_ ?_ ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero))
    · linear_combination he / 2 + hy / 4
    · linear_combination -he / 2 + hy / 4
  · rintro (h|h) a <;> fin_cases a <;>
      simp [mixed_pair_x,mixed_pair_y,mixed_pair_z,h]

variable [∀ a, NeZero (n a)]

theorem homogeneous_iff (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n) (v : DiracSpinor) :
    currentAligned u r (embed u q A) (join u (C (fun _ => v)) (fun _ => v)) ↔
      v.1 = 0 ∨ v.2 = 0 := by
  rw [C_currentAligned_iff hu, ← mixed_pair_iff r v]
  exact ⟨fun h a => h a 0,fun h a _ => h a⟩

/-- Niezerowy prąd każdej gałęzi na osi z. Źródło elektryczne nadal znika. -/
theorem chiral_example (hu : normSq u = 1) (r q : ℝ) (x : Sites n) :
    let D : DiracField n := fun _ => ((1,0),0)
    diracWilsonCurrent r q 0 D 2 x = 1 ∧ diracWilsonCurrent r (-q) 0 (C D) 2 x = 1 ∧
    jrChargeCurrent u r q (embed u q 0) (join u (C D) D) = 0 ∧
    currentAligned u r (embed u q 0) (join u (C D) D) ∧
    gaussLaw q 0 (embed u q 0) (axisLinks u 0) (constantHiggs u) 0 (join u (C D) D) := by
  intro D
  have hj : diracWilsonCurrent r q 0 D 2 x = 1 := by
    simp [diracWilsonCurrent,diracCurrent,chiralLinkCurrent,wilsonLinkCurrent,gridLink_zero,
      D,pauli,linearStep,pairInner]
  refine ⟨hj,by rw [C_current,hj],(C_JR_currents hu r q 0 D).2.2,
    (homogeneous_iff hu r q 0 ((1,0),0)).mpr (Or.inr rfl),?_⟩
  intro y K hK
  rw [colourDivergence_axis hu,join,colour_mixed hu hK,C_density,C,C_overlap]
  simp [D,canonicalWedge,colourPair,divergence,diff]

end SeedCore.V5.CPTest
