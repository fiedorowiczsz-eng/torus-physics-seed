import SeedCore.V5.Witness.LightUSolution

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
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LightU

/-!
On the witness the full product Hamiltonian agrees in value with both
v4 energies, including the normalization of matter. This comparison is
pointwise on the whole slice and does not use conservation as an input.
-/

theorem sum_occupied (f : Plane) : ∑ x, f x * occupied x = f 0 := by
  simp [occupied, mul_ite]

theorem vacuum_bosonic (l : ℝ) (hl : 0 ≤ l) (s : Reduced) :
    bosonic (zeroMass l hl) (bare (lift s).1) = 0 := by
  have hw : wilson (n := twoSites) (fun _ _ => 1) = 0 := by
    norm_num [wilson, wilsonPlaquetteAction, wilsonActionMat, plaquette, trace_fin_two]
  have hs : spatial (n := twoSites) (fun _ _ => 1) (fun _ => fromSeed pole) = 0 := by
    simp [spatial, covariantDiff, trPair]
  simp [bosonic, bare, lift, hw, hs, quartic, zeroMass, vacuum_radius]

theorem matter_term (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ) (s : Reduced) (i : Fin 2) :
    matterTerm (model l hl b q) (lift s).1 i = 2 * Real.sin (q * s.2.1 0) := by
  unfold matterTerm
  refine Eq.trans ?_ (sum_occupied (fun x => 2 * Real.sin (q * s.2.1 x)))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [spinH_mode]
  change (jrInner (matter s.1 i x) ((Real.sin (q * s.2.1 x) : ℂ) • matter s.1 i x)).re = _
  rw [jrInner_smul, jrInner_self, spin_density, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem single_term (q : ℝ) (s : Reduced) (i j : Fin 2) :
    matterEnergy 0 0 (-pol i * q) (potential s) (fun y => matter s.1 i y j) =
      Real.sin (q * s.2.1 0) := by
  have hs (c : ℂ) (p : DiracSpinor) :
      diracInner p (c • p) = c * (diracDensity p : ℂ) := by
    rw [← diracInner_self]
    simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]
  have hd (x : Site) : diracDensity (matter s.1 i x j) = occupied x := by
    fin_cases i <;> fin_cases j <;> simp [matter, spin, diracDensity, normSq, amp_sq]
  unfold matterEnergy
  refine Eq.trans ?_ (sum_occupied (fun x => Real.sin (q * s.2.1 x)))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dw_mode, hs, hd, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem energy_formula (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ) (s : Reduced) :
    Product.energy (model l hl b q) (lift s) =
      emEnergy (potential s) (electric s) + 2 * Real.sin (q * s.2.1 0) := by
  have hk : kinetic (lift s).2.1 = 0 := by
    change kinetic (0 : Mom twoSites) = 0
    simp [kinetic]
  have hb : bosonic (model l hl b q).c (bare (lift s).1) = 0 := vacuum_bosonic l hl s
  rw [Product.energy, hk, vEnergy, hb, Fin.sum_univ_two, matter_term, matter_term]
  change 0 + (0 + 1 / 2 * _) + emEnergy (potential s) (electric s) = _
  ring

theorem energy_two (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ) (s : Reduced) :
    Product.energy (model l hl b q) (lift s) =
      twoSpeciesTotalEnergy 0 0 q (readD (lift s)) (readP (lift s)) (potential s) (electric s) := by
  have hp := single_term q s 0 0
  have hd := single_term q s 1 1
  rw [show -pol 0 * q = -q by simp [pol]] at hp
  rw [show -pol 1 * q = q by simp [pol]] at hd
  rw [energy_formula, twoSpeciesTotalEnergy, pickedD, pickedP, hd, hp]
  ring

variable {l : ℝ} {hl : 0 ≤ l} {b : Mode} {q : ℝ} {a : Plane} {z : Path}

theorem Witness.energy_match (h : Witness l hl b q a z) (t : ℝ) :
    Product.energy (model l hl b q) (z t) =
      jrCoupledEnergy pole 0 0 0 q (PairN.paired pole (P z) (D z) t, A z t, E z t) := by
  rw [jrCoupledEnergy, PairN.paired, jrEnergy_twoSpecies pole_unit]
  obtain ⟨s,hs⟩ := h.slice t
  simp only [P, D, A, E, hs]
  exact energy_two l hl b q s

theorem Witness.energy_conserved (h : Witness l hl b q a z) (t : ℝ) :
    Product.energy (model l hl b q) (z t) = Product.energy (model l hl b q) (z 0) :=
  (h.energy_match t).trans ((h.solution.energy t).trans
    ((h.solution.energy 0).symm.trans (h.energy_match 0).symm))

/-- Changing only the positive common weight scales the electric current. -/
def reweighted (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q w : ℝ) (hw : 0 < w) : Model (Fin 2) :=
  { model l hl b q with weight := w, positive := hw }

theorem scaled_current (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q w : ℝ) (hw : 0 < w)
    (u : Full) :
    currentR (reweighted l hl b q w hw) u.1 =
      (2 * w) • currentR (model l hl b q) u.1 := by
  funext k x
  simp only [currentR, reweighted, model, duo, linksAt, Pi.smul_apply, smul_eq_mul]
  ring

/-- At nonzero initial current, the weight 1/2 is forced by the Maxwell
equation if the same two extracted species and the same path are kept. -/
theorem Witness.weight_iff (h : Witness l hl b q a z)
    (hne : currentR (model l hl b q) (z 0).1 ≠ 0) (w : ℝ) (hw : 0 < w) :
    LocalSystem (reweighted l hl b q w hw) z ↔ w = 1 / 2 := by
  constructor
  · intro hu
    by_contra hn
    apply hne
    funext k x
    have hh := ((hu 0).2.2.2.2.2.2 k x).unique ((h.equations 0).2.2.2.2.2.2 k x)
    rw [scaled_current, Pi.smul_apply, Pi.smul_apply, smul_eq_mul] at hh
    have hz : (2 * w - 1) * currentR (model l hl b q) (z 0).1 k x = 0 := by
      linarith
    exact (mul_eq_zero.mp hz).resolve_left (by intro he; apply hn; linarith)
  · rintro rfl
    exact h.equations

end SeedCore.V5.LightU
