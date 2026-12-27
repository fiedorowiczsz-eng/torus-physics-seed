import SeedCore.V5.LiePotential.LieALayer
import SeedCore.V5.LiePotential.LieATwo
import SeedCore.V5.YangMills.B1RestrictCapEnergy

/-!
# Wzbudzenie przez prąd oraz dowolny strumień początkowy

W pierwszej rodzinie A = E = 0 na starcie, więc o niezerowej rotacji
drugiej pochodnej A decyduje sam prąd. W drugiej rodzinie wybieramy
dowolną rzeczywistą wysokość skoku i bezźródłowe E z rotacją równą 1.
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
open SeedCore.V5.B1YM (Couplings)
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict (spike spike_flux spike_invisible flux_initial_current
  flux_derivative flux_neg speed_departure wilsonEnergy wilsonMagnetic wilsonEnergy_eq_iff
  wilsonMagnetic_eq_iff halfBranch capMagnetic capEnergy capMagnetic_iff capEnergy_iff)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings} {q : ℝ}

/-- Dla jednego gatunku nie potrzeba parzystości ani relacji m + 3r = 0.
Tło dokładnie kompensuje rozkład początkowej gęstości. -/
theorem oneFlow_prescribed_flux (hu : normSq u = 1) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (q : ℝ) {a b : Fin 3} (hab : b ≠ a)
    (hb : 1 < n b) (B : ℝ) (D : DiracField n) :
    let s : SeedCore.L4_DiracWilsonWellPosed.State n := (D,spike a 0 B,0)
    ∃ z, SeedCore.V5.B1Restrict.oneFlowFields c.m c.r q (fun x => diracDensity (D x)) s z ∧
      orbit c q (axisLift u (liftState u s)) = (fun t => axisLift u (liftState u (z t))) ∧
      flux (z 0).2.1 a b 0 = B := by
  let s : SeedCore.L4_DiracWilsonWellPosed.State n := (D,spike a 0 B,0)
  have hG : gaussDW q (fun x => diracDensity (D x)) s.1 s.2.2 = 0 := by
    funext x
    simp [gaussDW, s, divergence, diff]
  obtain ⟨z,hz,hL,_⟩ := plus_oneFlow (c := c) hu hg hv q _ s hG
  refine ⟨z,hz,hL,?_⟩
  rw [hz.1]
  exact spike_flux hab hb B

/-- Świadek z zerowym polem początkowym i rzeczywistym wzbudzeniem.
Tożsamość z pełną orbitą oraz trzy testy Gaussa są w ExactPair. -/
theorem neutral_excitation (hu : normSq u = 1) (he : ∀ a, Even (n a))
    (hm : c.m + 3*c.r = 0) (hr : 1 + c.r ≠ 0) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (hq : q ≠ 0) :
    ∃ z : ℝ → State2 n, ExactPair c u q (layerState 0) z ∧
      (∀ t, (z t).1.1 ≠ 0 ∧ (z t).1.2 ≠ 0) ∧
      (z 0).2 = (0,0) ∧
      flux (q • twoSpeciesCurrent c.r q (z 0).2.1 (z 0).1.1 (z 0).1.2) 2 0 0 = 4*q*(1+c.r) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (z t).2.1 2 0 0 ≠ 0 := by
  obtain ⟨z,hz,_⟩ := (staggered (c := c) he hm).two_species_initial hu hg hv hq (layerState 0)
    (layer_split (c := c) he hm) (layer_start q)
  have hc : flux (q • twoSpeciesCurrent c.r q (z 0).2.1 (z 0).1.1 (z 0).1.2) 2 0 0 =
      4*q*(1+c.r) := by rw [hz.start]; exact neutral_curl he _ _
  refine ⟨z,hz,hz.both layer_nonzero.1 layer_nonzero.2,by rw [hz.start]; rfl,hc,?_⟩
  intro ε hε
  refine flux_initial_current (A := fun t => (z t).2.1) (E := fun t => (z t).2.2)
    (J := fun t => q • twoSpeciesCurrent c.r q (z t).2.1 (z t).1.1 (z t).1.2)
    hz.two.2.2.1 hz.two.2.2.2 ?_ ?_ hε
  · rw [hz.start]
    funext a b x
    exact flux_zero a b x
  · rw [hc]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hq) hr

def sheetE : LinkArray n := fun a x => if a = 2 ∧ x 0 = 0 then 1 else 0

theorem sheet_div (x : Sites n) : divergence sheetE x = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = 2
  · subst a
    simp [diff,sheetE,before]
  · simp [diff,sheetE,ha]

theorem sheet_curl (h : 1 < n 0) : flux (sheetE (n := n)) 2 0 0 = 1 := by
  have hn : (1 : Fin (n 0)) ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt h, Fin.val_zero] at hh
    exact Nat.one_ne_zero hh
  simp [flux,sheetE,after,hn]

def movingLayer (B : ℝ) : State2 n := ((layerD,layerP),spike 2 0 B,sheetE)

theorem moving_gauss (q : ℝ) : twoSpeciesGauss (n := n) q layerD layerP sheetE = 0 := by
  funext x
  simp [twoSpeciesGauss, sheet_div, layer_density]

theorem arbitrary_flux (hu : normSq u = 1) (he : ∀ a, Even (n a))
    (hm : c.m + 3*c.r = 0) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (hq : q ≠ 0) (B : ℝ) :
    ∃ z : ℝ → State2 n, ExactPair c u q (movingLayer B) z ∧
      (∀ t, (z t).1.1 ≠ 0 ∧ (z t).1.2 ≠ 0) ∧
      flux (z 0).2.1 2 0 0 = B ∧
      HasDerivAt (fun t => flux (z t).2.1 2 0 0) (-1) 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (z t).2.1 2 0 0 ≠ B := by
  obtain ⟨z,hz,_⟩ := (staggered (c := c) he hm).two_species_initial hu hg hv hq (movingLayer B)
    (layer_split (c := c) he hm) (moving_gauss q)
  have hf : flux (z 0).2.1 2 0 0 = B := by
    rw [hz.start]
    exact spike_flux (by decide : (0 : Fin 3) ≠ 2) (even_size he 0) B
  have hd := flux_derivative (A := fun t => (z t).2.1) (D := -(z 0).2.2)
    (hz.two.2.2.1 0) 2 0 0
  have hh : flux (-(z 0).2.2) 2 0 0 = -1 := by
    rw [flux_neg, hz.start]
    exact congrArg Neg.neg (sheet_curl (even_size he 0))
  rw [hh] at hd
  refine ⟨z,hz,hz.both layer_nonzero.1 layer_nonzero.2,hf,hd,?_⟩
  intro ε hε
  obtain ⟨t,ht,hl,hn⟩ := speed_departure (f := fun t => flux (z t).2.1 2 0 0 - B)
    (sub_eq_zero.mpr hf) (hd.sub_const B) (by norm_num) hε
  exact ⟨t,ht,hl,sub_ne_zero.mp hn⟩

/-- Przy tym samym starcie odpada równość zarówno energii, jak i sił
magnetycznych obu zwartych modeli. -/
theorem compact_mismatch (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n)
    (hB : 2*Real.pi < |q * flux A 2 0 0|) :
    wilsonMagnetic q A ≠ magnetic A ∧ capMagnetic q A ≠ magnetic A ∧
      wilsonEnergy q (embed u q A) ≠ emEnergy A 0 ∧
      capEnergy q (embed u q A) ≠ emEnergy A 0 := by
  have hf : flux A ≠ 0 := by
    intro hf
    rw [hf, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, mul_zero, abs_zero] at hB
    linarith [Real.pi_pos]
  have hl : ¬ halfBranch q A := fun h => by linarith [h 2 0 0, Real.pi_pos]
  exact ⟨mt (wilsonMagnetic_eq_iff hq A).mp hf, mt (capMagnetic_iff hq A).mp hl,
    mt (wilsonEnergy_eq_iff hu hq A).mp hf, mt (capEnergy_iff hu hq A).mp hl⟩

theorem large_flux (hu : normSq u = 1) (he : ∀ a, Even (n a))
    (hm : c.m + 3*c.r = 0) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (hq : q ≠ 0) :
    ∃ z : ℝ → State2 n, ExactPair c u q (movingLayer (4*Real.pi/q)) z ∧
      (∀ t, (z t).1.1 ≠ 0 ∧ (z t).1.2 ≠ 0) ∧
      2*Real.pi < |q * flux (z 0).2.1 2 0 0| ∧
      HasDerivAt (fun t => flux (z t).2.1 2 0 0) (-1) 0 ∧
      links q (paint u (z 0).2.1) = links q (paint u 0) ∧
      wilsonMagnetic q (z 0).2.1 ≠ magnetic (z 0).2.1 ∧
      capMagnetic q (z 0).2.1 ≠ magnetic (z 0).2.1 ∧
      wilsonEnergy q (embed u q (z 0).2.1) ≠ emEnergy (z 0).2.1 0 ∧
      capEnergy q (embed u q (z 0).2.1) ≠ emEnergy (z 0).2.1 0 := by
  obtain ⟨z,hz,hψ,hB,hd,_⟩ := arbitrary_flux (c := c) hu he hm hg hv hq (4*Real.pi/q)
  have hx : q * (4*Real.pi/q) = 4*Real.pi := by field_simp
  have hh : 2*Real.pi < |q * flux (z 0).2.1 2 0 0| := by
    rw [hB,hx,abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  refine ⟨z,hz,hψ,hh,hd,?_,compact_mismatch hu hq _ hh⟩
  rw [links_paint hu,links_paint hu,hz.start]
  exact spike_invisible hu (k := 2) (by rw [hx]; norm_num; ring) 2 0

end SeedCore.V5.LieA
