import SeedCore.V5.YangMills.B1RestrictConservation
import SeedCore.V5.YangMills.B1RestrictBound
import SeedCore.V5.YangMills.B1RestrictPrincipal
import SeedCore.V5.YangMills.B1RestrictCut

/-!
# Równoważność w obie strony z progiem energii początkowej

Dla energii kwadratu głównego kąta podajemy warunek na stan w jednej
chwili. Dowód po stronie zwartej wykorzystuje zachowanie energii
wynikające z testów siły, następnie spójność osi czasu. W żadnym kierunku
nie zakładamy z góry, że trajektoria nigdy nie dojdzie do cięcia.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {lam v m r gY q : ℝ} {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}

abbrev principalCanonical (u : SeedPair) (lam v m r gY q : ℝ) :=
  onAxis (n := n) (principalEnergy q) u lam v m r gY q

theorem principal_gradient (hu : normSq u = 1) (hq : q ≠ 0)
    {B : LinkArray n} (hB : openBranch q B) :
    ActionGradient u q (principalEnergy q) B (magnetic B) :=
  fun _ hK _ hγ => principal_left_rate hu hq hB hK hγ

/-- Równania w otwartej gałęzi mają dokładnie siłę magnetyczną L4. -/
theorem principal_canonical_iff (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (ho : ∀ t, openBranch q (A t)) :
    principalCanonical u lam v m r gY q Ψ A E ↔
      embeddedJRMaxwell u m r gY q Ψ A E ∧
      (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
      ∀ t, scalarBalanced u lam v gY (Ψ t) :=
  axis_tests_iff hu hq hc (M := magnetic) (fun t => principal_gradient hu hq (ho t))

theorem principal_energy_exact (hu : normSq u = 1) (hq : q ≠ 0)
    (lam v m r gY : ℝ) (P : DoubletField n) (B Z : LinkArray n) :
    axisEnergy (principalEnergy q) u lam v m r gY q P B Z =
      jrCoupledEnergy u m r gY q (P,B,Z) + higgsPotential (n := n) lam v (constantHiggs u) ↔
      closedBranch q B :=
  (axis_energy_identity hu _ _ _ _ _ _ _ P B Z).trans (principal_energy_iff hu hq B)

theorem ceiling_dominates (hu : normSq u = 1) (m r gY q : ℝ) (P : DoubletField n)
    (B Z : LinkArray n) : emEnergy B Z ≤ energyCeiling u m r gY q (P,B,Z) := by
  have hh := (abs_le.mp (jrEnergy_abs_le hu m r gY q B P)).1
  simp only [energyCeiling, jrCoupledEnergy, jrTotalNorm]
  linarith

theorem initialSmall.openBranch (hu : normSq u = 1) {P : DoubletField n} {B Z : LinkArray n}
    (hs : initialSmall u m r gY q (P,B,Z)) : openBranch q B := by
  intro i j x
  apply (sq_lt_sq₀ (abs_nonneg _) Real.pi_pos.le).mp
  rw [sq_abs, mul_pow]
  apply lt_of_le_of_lt _ (show 2 * q ^ 2 * energyCeiling u m r gY q (P,B,Z) < _ from hs)
  rw [mul_comm (2 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((flux_square_bound B Z i j x).trans
    (mul_le_mul_of_nonneg_left (ceiling_dominates hu m r gY q P B Z) (by norm_num))) (sq_nonneg q)

theorem closed_of_open {B : LinkArray n} (h : openBranch q B) : closedBranch q B :=
  fun i j x => (h i j x).le

theorem principal_no_boundary (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : principalCanonical u lam v m r gY q Ψ A E)
    (hs : initialSmall u m r gY q (Ψ 0,A 0,E 0)) {t : ℝ}
    (ht : closedBranch q (A t)) : openBranch q (A t) := by
  have h₀ := closed_of_open (initialSmall.openBranch hu hs)
  have he := axis_energy_constant hu hq hc h t 0
  rw [(principal_energy_exact hu hq lam v m r gY _ _ _).mpr ht,
    (principal_energy_exact hu hq lam v m r gY _ _ _).mpr h₀, add_left_inj] at he
  refine initialSmall.openBranch hu (m := m) (r := r) (gY := gY) (P := Ψ t) (Z := E t) ?_
  unfold initialSmall energyCeiling
  rw [he]
  simp only [jrTotalNorm, axis_norm_constant h t 0]
  exact hs

theorem branch_stays (hc : Continuous A) (h₀ : openBranch q (A 0))
    (h : ∀ t, closedBranch q (A t) → openBranch q (A t)) :
    ∀ t, openBranch q (A t) := by
  let S := {t | openBranch q (A t)}
  have hf (i j x) : Continuous (fun t => |q * flux (A t) i j x|) := by
    have hh (a y) : Continuous (fun t => A t a y) :=
      (continuous_apply y).comp ((continuous_apply a).comp hc)
    exact (continuous_const.mul
      ((((hh i x).add (hh j (after i x))).sub (hh i (after j x))).sub (hh j x))).abs
  have hop : IsOpen S := by
    have he : S = ⋂ i, ⋂ j, ⋂ x, {t | |q * flux (A t) i j x| < Real.pi} := by
      ext t
      simp only [S, Set.mem_ofPred_eq, openBranch, Set.mem_iInter]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun x => isOpen_lt (hf i j x) continuous_const
  have hcl : IsClosed S := by
    have he : S = ⋂ i, ⋂ j, ⋂ x, {t | |q * flux (A t) i j x| ≤ Real.pi} := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨closed_of_open,h t⟩
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun x => isClosed_le (hf i j x) continuous_const
  have he : S = Set.univ := IsClopen.eq_univ ⟨hcl,hop⟩ ⟨0,h₀⟩
  intro t
  change t ∈ S
  rw [he]
  exact Set.mem_univ _

theorem principal_global_branch (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : principalCanonical u lam v m r gY q Ψ A E)
    (hs : initialSmall u m r gY q (Ψ 0,A 0,E 0)) : ∀ t, openBranch q (A t) :=
  branch_stays hc (initialSmall.openBranch hu hs) fun _ => principal_no_boundary hu hq hc h hs

/-- Dwustronna redukcja nie wymaga założenia małości w innych chwilach. -/
theorem principal_small_iff (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (hs : initialSmall u m r gY q (Ψ 0,A 0,E 0)) :
    principalCanonical u lam v m r gY q Ψ A E ↔
      embeddedJRMaxwell u m r gY q Ψ A E ∧
      (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
      ∀ t, scalarBalanced u lam v gY (Ψ t) := by
  constructor
  · intro h
    exact (principal_canonical_iff hu hq hc (principal_global_branch hu hq hc h hs)).mp h
  · intro h
    exact (principal_canonical_iff hu hq hc (all_angles_small hu h.1 hs)).mpr h

/-- Przy cięciu występuje rzeczywista osobliwość energii na łączach SU(2). -/
theorem principal_cut (hu : normSq u = 1) (hq : q ≠ 0)
    {b : Fin 3} (hb : 1 < n b) :
    ∃ (T : LinkArray n) (K : NonAbelianLinks n 2) (γ : ℝ → NonAbelianLinks n 2),
      closedBranch q T ∧ (∃ i, q * flux T i b 0 = Real.pi) ∧
      AlgLinks K ∧ LeftPath (embed u q T) K γ ∧
      ¬DifferentiableAt ℝ (fun t => principalEnergy q (γ t)) 0 :=
  energy_nondiff_at_cut hu hq hb (principalEnergy q)
    (fun T => (principal_energy_iff hu hq T).mpr)

end SeedCore.V5.B1Restrict
