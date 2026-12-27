import SeedCore.V5.Sector.SpinUCurl

/-!
# Granica wniosku z inwolucji

Neutralność i podział chiralny nie kasują w ogólności prądu wzdłuż
σ₃. W drugim stanie o niezerowej rotacji rzeczywistego prądu kolorowe
łącze musi opuścić jedynkę, chociaż pozostaje na osi w sektorze symetrii.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

/-- Drugi smak ma obie pary Weyla równe (1,1). -/
def skew (i : Fin 2) : IsoSpinor :=
  if i = 0 then pair 0 else ![((1,1),0), (0,(1,1))]

theorem skew_split (i : Fin 2) : Split (skew i) := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem skew_density (i : Fin 2) : jrDensity (skew i) = 4 := by
  fin_cases i
  · exact pair_density 0
  · norm_num [skew, jrDensity, Fin.sum_univ_two, diracDensity, normSq]

theorem skew_charge (i : Fin 2) : charge (skew i) = 0 := by
  fin_cases i
  · exact pair_charge 0
  · change charge (skew 1) = 0
    have hc : coord (charge (skew 1)) = 0 := by
      change trPair (charge (skew 1)).val (fromSeed pole).val = 0
      rw [charge_pair]
      change -(jrInner (skew 1) (isoActSpinor Z (skew 1))).re = 0
      rw [Z_matrix]
      norm_num [skew, jrInner, Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply, diag₂]
    rw [(skew_split 1).charge_along.reconstruct, hc, zero_smul]

theorem skew_bonds (r : ℝ) (i : Fin 2) :
    (Complex.I * jrBond r 2 1 (skew i) (skew i)).re = (if i = 0 then -2 else 0) ∧
    (Complex.I * jrBond r 2 Z (skew i) (skew i)).re = (if i = 0 then 2 else 0) := by
  fin_cases i <;> norm_num [skew, pair, jrBond, jrInner, actSpinor_one, Fin.sum_univ_two,
    diracInner, pairInner, onSpin, hop, pauli, linearStep, Complex.mul_re, Complex.mul_im,
    Z_matrix, diag₂, actSpinor_apply]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def skewLayer (i : Fin 2) : DoubletField n := fun x => if x 0 = 0 then skew i else 0

def skewState (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : World n (Fin 2) :=
  (((fun _ _ => 1, fun _ => fromSeed pole), 0, skewLayer), (0,0), 0)

theorem skew_sector : Sector (skewState n) := by
  have hw := witness_sector (n := n)
  refine ⟨hw.links, hw.electric, hw.higgs, hw.momentum, ?_⟩
  intro i x
  change Split (skewLayer i x)
  unfold skewLayer
  split
  · exact skew_split i
  · exact ⟨rfl,rfl⟩

theorem skew_law (c : Couplings) (b : Mode) (q : ℝ) : Law (duo c b q) (skewState n) := by
  have he (i : Fin 2) (x : Sites n) : charge (skewLayer i x) = 0 := by
    by_cases h : x 0 = 0
    · simp [skewLayer, h, skew_charge]
    · have h' : skewLayer i x = layer i x := by simp [skewLayer, layer, h]
      rw [h',layer_charge]
  have hd (i : Fin 2) (x : Sites n) :
      jrDensity (skewLayer i x) = if x 0 = 0 then 4 else 0 := by
    by_cases h : x 0 = 0
    · simp [skewLayer, h, skew_density]
    · have h' : skewLayer i x = layer i x := by simp [skewLayer, layer, h]
      rw [h',layer_density]
  constructor
  · intro x
    simp [gaussSU, skewState, he, covDivE, bracket]
  · intro x
    simp [gaussR, skewState, hd, duo, pol, Fin.sum_univ_two, divergence, diff]

theorem skew_currents (c : Couplings) (b : Mode) (q : ℝ) :
    currentR (duo c b q) (skewState n).1 2 0 = q ∧
    colourRHS (duo c b q) (skewState n).1 2 0 (fromSeed pole) = 1 := by
  have hm : magneticForce (skewState n).1.1.1 2 0 (fromSeed pole) = 0 :=
    magnetic_flat (fun _ _ => rfl) _ _ _
  have hl : linkResponse (skewState n).1.1.1 (skewState n).1.1.2 2 0 (fromSeed pole) = 0 := by
    simp [skewState, linkResponse, covariantDiff, trPair]
  have ha (i : Fin 2) : skewLayer i (after 2 (0 : Sites n)) = skew i := by
    simp [skewLayer, after]
  have ho (i : Fin 2) : skewLayer i (0 : Sites n) = skew i := by simp [skewLayer]
  have hZ : (fromSeed pole).val = Z := rfl
  have hR (i : Fin 2) := (skew_bonds c.r i).1
  have hC (i : Fin 2) := (skew_bonds c.r i).2
  rw [colourRHS,hm,hl]
  simp only [currentR, jrNumberCurrent, jrCurrent_eval, linksAt, parallelLink,
    skewState, gridLink_zero, star_one, one_smul, Matrix.mul_one, ho, ha, hZ]
  norm_num [duo, pol, Fin.sum_univ_two, hR, hC]
  ring

/-- Dwa więzy zerowe, stan własny σ, lecz niezerowa siła kolorowa
i niezerowa rotacja prądu abelowego dla q ≠ 0. -/
theorem skew_feedback (hn : 1 < n 0) (c : Couplings) (b : Mode) (q : ℝ) :
    valid (skewState n) ∧ Law (duo c b q) (skewState n) ∧ sigma (skewState n) = skewState n ∧
    flux (currentR (duo c b q) (skewState n).1) 2 0 0 = q ∧
    colourRHS (duo c b q) (skewState n).1 2 0 (fromSeed pole) = 1 := by
  have h := skew_currents (n := n) c b q
  refine ⟨witness_valid (n := n) (fromSeed pole),skew_law c b q,
    (fixed_iff _).mpr skew_sector,?_,h.2⟩
  rw [supported_curl hn]
  · exact h.1
  · intro i x hx
    simp [skewState, skewLayer, hx]

/-- W stanie początkowym U = I, E = 0. Utrzymanie U = I na przedziale
wymusiłoby E = 0, co przeczy wyliczonej niezerowej pochodnej pędu. -/
theorem identity_departure {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → World n (Fin 2)}
    (hz : LocalSystem (duo c b q) z) (h0 : z 0 = skewState n) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ (z t).1.1.1 2 0 ≠ 1 := by
  by_contra! h
  let T := ε / 2
  have ht : 0 < T := by unfold T; positivity
  have hu (t : ℝ) (hm : t ∈ Set.Icc (0 : ℝ) T) : (z t).1.1.1 2 0 = 1 := by
    rcases hm.1.eq_or_lt with he | hp
    · rw [← he,h0]
      rfl
    · exact h t hp (lt_of_le_of_lt hm.2 (by unfold T; linarith))
  have he (t : ℝ) (hm : t ∈ Set.Icc (0 : ℝ) T) : (z t).2.1.1 2 0 = 0 := by
    have hd := ((hz t).1 2 0).hasDerivWithinAt (s := Set.Icc 0 T)
    have hc : HasDerivWithinAt (fun _ : ℝ => (1 : Mat2))
        (linkSpeed ((z t).1.1.1 2 0) ((z t).2.1.1 2 0)) (Set.Icc 0 T) t :=
      hd.congr_of_mem (fun u hm' => (hu u hm').symm) hm
    have hh := (uniqueDiffOn_Icc ht t hm).eq_deriv _ hc
      (hasDerivAt_const t (1 : Mat2)).hasDerivWithinAt
    rw [linkSpeed,hu t hm,Matrix.mul_one] at hh
    exact Subtype.ext ((smul_eq_zero_iff_right (neg_ne_zero.mpr Complex.I_ne_zero)).mp hh)
  have hp := (hz 0).2.2.2.2.1 2 0 (fromSeed pole)
  rw [h0,(skew_currents c b q).2] at hp
  exact one_ne_zero (SeedCore.V5.B1Restrict.stationary_test ht ⟨le_rfl,ht.le⟩ hp
    (fun t hm => by rw [he t hm]; exact coord_zero))

end SeedCore.V5.SpinU
