import SeedCore.V5.YangMills.B1RestrictWinding
import SeedCore.V5.YangMills.B1RestrictPrincipalChart
import SeedCore.V5.YangMills.B1RestrictCentre

/-!
# Niezależna przeszkoda globalna

Rozwiązanie próżniowe ma wszystkie kąty z dala od cięcia i spełnia
lokalną tożsamość Bianchiego oraz pełne więzy bez tła. Nie ma podniesienia
z głównymi kątami. Zmniejszając każdy kąt można uczynić małą również
energię wyliczoną wyłącznie ze zwartych łączy.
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


open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}

theorem winding_chart (hu : normSq u = 1) (hq : q ≠ 0) (h : 2 < n 0)
    (i j : Fin 3) (x : Sites n) :
    axisAngle u (plaquette (embed u q (winding n q)) i j x) = uniformAngle n i j := by
  have he := abs_lt.mp ((uniformAngle_bound h i j).trans_lt (stepAngle_lt h))
  rw [winding_plaquette hu hq]
  exact axisAngle_hopf hu ⟨he.1,he.2.le⟩

theorem winding_topology (hu : normSq u = 1) (hq : q ≠ 0) (h : 2 < n 0) :
    let U := embed u q (winding n q)
    awayFromCut u U ∧ closedFaces (chartFlux u q U) ∧ ¬zeroMeans (chartFlux u q U) ∧
      coDiv (chartFlux u q U) = 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro i j x
    rw [winding_chart hu hq h]
    exact (uniformAngle_bound h i j).trans_lt (stepAngle_lt h)
  · intro a b c x
    simp only [chartFlux, winding_chart hu hq h]
    ring
  · intro hm
    have hh := hm 0 1
    have hc : (Fintype.card (Sites n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [chartFlux, winding_chart hu hq h, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hh
    exact (mul_ne_zero hc (div_ne_zero (stepAngle_pos n).ne' hq)) hh
  · funext i x
    simp [coDiv, diff, chartFlux, winding_chart hu hq h]

theorem winding_not_openable (hu : normSq u = 1) (hq : q ≠ 0) (h : 2 < n 0) :
    ¬∃ B : LinkArray n, embed u q B = embed u q (winding n q) ∧ openBranch q B := by
  rw [open_representative_iff hu hq (embed_stabilizes hu q (winding n q))]
  exact fun ha => (winding_topology hu hq h).2.2.1 ha.2.2

theorem winding_common (hu : normSq u = 1) (hq : q ≠ 0) (h : 2 < n 0)
    (lam m r gY : ℝ) :
    let A := winding n q
    axisCanonical u lam 1 m r gY q 0 (fun _ => A) 0 ∧
      principalCanonical u lam 1 m r gY q 0 (fun _ => A) 0 ∧
      gaussLaw q 0 (embed u q A) 0 (constantHiggs u) 0 0 := by
  have hm := winding_wilson_stationary n hq
  have hw := (wilson_vacuum_iff hu hq lam m r gY _).mpr hm
  obtain ⟨ho,_,_,hp⟩ := winding_topology hu hq h
  have h₁ := wilson_gradient hu hq (winding n q)
  have h₂ := principal_chart_gradient hu hq ho
  rw [hm] at h₁
  rw [hp] at h₂
  refine ⟨hw,?_,?_⟩
  · exact (axis_tests_iff hu hq continuous_const (M := fun _ => 0) (fun _ => h₂)).mpr
      ((axis_tests_iff hu hq continuous_const (M := fun _ => 0) (fun _ => h₁)).mp hw)
  · intro x K _
    simp [colourDivergence, colourPair, colourDensity, jrInner, diracInner, pairInner]

/-- Brak dowolnego podniesienia L5 z zachowaniem łączy wzdłuż drogi.
Zerowy rzeczywisty strumień nie był postulowany. -/
theorem winding_no_solution (hu : normSq u = 1) (hq : q ≠ 0) (h : 2 < n 0)
    (m r gY : ℝ) :
    ¬∃ P : ℝ → LinkArray n, (∀ t, embed u q (P t) = embed u q (winding n q)) ∧
      embeddedJRMaxwell u m r gY q 0 P 0 := by
  rintro ⟨P,he,hd⟩
  have hp : principalCanonical u 1 1 m r gY q 0 P 0 := by
    unfold principalCanonical onAxis
    rw [funext he]
    exact (winding_common hu hq h 1 m r gY).2.1
  exact winding_not_openable hu hq h ⟨P 0,he 0,((principal_lift_iff hu hq hd).mp hp).1 0⟩

/-- Próg liczony z samej zwartej energii i zera materii nie wystarcza.
W twierdzeniu o istnieniu należy używać energii rzeczywistej L5. -/
theorem winding_small_compact (hu : normSq u = 1) (hq : q ≠ 0) (h : 2 < n 0)
    (hs : 4 * (Fintype.card (Sites n) : ℝ) < (n 0 : ℝ) ^ 2) :
    2 * q ^ 2 * principalEnergy q (embed u q (winding n q)) < pi ^ 2 := by
  have hn : (0 : ℝ) < n 0 := by exact_mod_cast (show 0 < n 0 by omega)
  rw [winding_energy hu hq h, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hq))]
  rw [stepAngle, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hs (sq_pos_of_pos Real.pi_pos)]

def thin (k : ℕ) (i : Fin 3) : ℕ := if i = 0 then k + 5 else 1

instance thin_neZero (k : ℕ) (i : Fin 3) : NeZero (thin k i) := by
  constructor
  unfold thin
  split_ifs <;> omega

theorem thin_card (k : ℕ) : Fintype.card (Sites (thin k)) = k + 5 := by
  rw [Fintype.card_pi]
  calc
    _ = ∏ i : Fin 3, thin k i := Finset.prod_congr rfl fun i _ => Fintype.card_fin (thin k i)
    _ = k + 5 := by simp [thin]

theorem thin_small (hu : normSq u = 1) (hq : q ≠ 0) (k : ℕ) :
    2 * q ^ 2 * principalEnergy q (embed u q (winding (thin k) q)) < pi ^ 2 := by
  apply winding_small_compact hu hq (by simp [thin])
  rw [thin_card]
  simp only [thin, ite_true, Nat.cast_add, Nat.cast_ofNat]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem thin_arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ i j, |uniformAngle (thin k) i j| < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * pi / ε)
  refine ⟨k,fun i j => lt_of_le_of_lt (uniformAngle_bound (n := thin k) (by simp [thin]) i j) ?_⟩
  have he : 2 * pi / ε < (thin k 0 : ℝ) := by
    simp only [thin, ite_true, Nat.cast_add, Nat.cast_ofNat]
    linarith
  exact (div_lt_iff₀ (show (0 : ℝ) < thin k 0 by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (thin k 0)))).mpr
    (by rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp he)

end SeedCore.V5.B1Restrict
