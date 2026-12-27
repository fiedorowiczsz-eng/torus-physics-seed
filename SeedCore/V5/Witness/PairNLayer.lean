import SeedCore.V5.Witness.PairNData

/-!
# Warstwa o zerowej gęstości ładunku i dwóch przeciwnych prędkościach

Formuła na prąd zachodzi dla dowolnych łączy abelowych. Zależność od
potencjału występuje jedynie przez rzeczywistą część fazy w kierunku 2.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

theorem layer_split : Split (layerP (n := n)) layerD :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem layer_density (x : Sites n) :
    diracDensity (layerP x) = (if x 0 = 0 then 1 else 0) ∧
    diracDensity (layerD x) = (if x 0 = 0 then 1 else 0) := by
  by_cases hx : x 0 = 0 <;> simp [diracDensity, layerP, layerD, layer, hx, pole, normSq]

theorem layer_nonzero : layerP (n := n) ≠ 0 ∧ layerD (n := n) ≠ 0 := by
  constructor <;> intro he
  · have hh := (layer_density (0 : Sites n)).1
    rw [he] at hh
    simp [diracDensity, normSq] at hh
  · have hh := (layer_density (0 : Sites n)).2
    rw [he] at hh
    simp [diracDensity, normSq] at hh

theorem layerSize_pos : 0 < layerSize n := by
  refine Finset.sum_pos' (fun x _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
  · split <;> norm_num
  · simp

theorem layer_charge (hu : normSq u = 1) (q : ℝ) (x : Sites n) :
    jrChargeDensity u q (join u layerP layerD x) = 0 := by
  rw [join, jrChargeDensity_mix hu, (layer_density x).1, (layer_density x).2,
    sub_self, mul_zero]

theorem start_gauss (hu : normSq u = 1) (q : ℝ) (A₀ : LinkArray n) :
    jrGauss u q 0 (start u A₀) = 0 := by
  funext x
  simp [jrGauss, start, layer_charge hu, divergence, diff]

theorem velocities (r q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    diracWilsonCurrent r (-q) A layerP a x =
      (if a = 2 ∧ x 0 = 0 then (gridLink q A a x).re else 0) ∧
    diracWilsonCurrent r q A layerD a x =
      -(if a = 2 ∧ x 0 = 0 then (gridLink q A a x).re else 0) := by
  have he : star (gridLink (-q) A a x) = gridLink q A a x := by
    simp only [gridLink, neg_mul, phase_neg, star_star]
  have z (y : Sites n) : (layer y).2 = 0 := by
    unfold layer
    split <;> rfl
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    layerP, layerD, he]
  fin_cases a
  · simp [pauli, linearStep, pairInner, z]
  · simp [pauli, linearStep, pairInner, z]
  · by_cases hx : x 0 = 0 <;>
      simp [pauli, linearStep, pairInner, layer, pole, after, hx]

theorem layer_current (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n)
    (a : Fin 3) (x : Sites n) :
    jrChargeCurrent u r q (embed u q A) (join u layerP layerD) a x =
      -2 * q * (if a = 2 ∧ x 0 = 0 then (gridLink q A a x).re else 0) := by
  rw [jrCharge_twoSpecies hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, twoSpeciesCurrent,
    (velocities r q A a x).1, (velocities r q A a x).2]
  ring

theorem layer_curl (hu : normSq u = 1) (hn : 1 < n 0) (r q : ℝ) (A : LinkArray n) :
    flux (jrChargeCurrent u r q (embed u q A) (join u layerP layerD)) 2 0 0 =
      -2 * q * (gridLink q A 2 0).re := by
  have h1 : (1 : Fin (n 0)) ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at hh
    exact Nat.one_ne_zero hh
  simp [flux, layer_current hu, after, h1]

theorem layer_curl_zero (hu : normSq u = 1) (hn : 1 < n 0) (r q : ℝ) :
    flux (jrChargeCurrent (n := n) u r q (embed u q 0) (join u layerP layerD)) 2 0 0 =
      -2 * q := by
  rw [layer_curl hu hn, gridLink_zero, Complex.one_re, mul_one]

end SeedCore.V5.PairN
