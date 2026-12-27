import SeedCore.V5.Witness.PairNCap
import SeedCore.V5.Witness.PairNPlanar

/-!
# Ładunek wspólny dla dowolnych rozmiarów torusa

Jedna kopia ma normę kwadratową 2, niezależnie od grubości torusa.
Kontrola jej energii ogranicza każdy strumień w pełnej trajektorii.
To wzmacnia oszacowanie przez normę sumowaną po wszystkich kopiach.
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
open SeedCore.V5 SeedCore.V5.B1Restrict
open SeedCore.V5.B1YM (Couplings Phase Physical number Gauge gauge)
open SeedCore.V5.B1Bridge (axisState axisPath axis_physical G)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q lam v : ℝ}
variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem Solution.uniform_flux (hu : normSq u = 1) (h : Solution u q 0 P D A E)
    (t : ℝ) (i j : Fin 3) (x : Sites n) : flux (A t) i j x ^ 2 ≤ 12 := by
  obtain ⟨X,Y,B,F,hs⟩ := solution_exists (n := strip n) hu q 0
  have he : emEnergy (B t) (F t) ≤ energyCeiling u 0 0 0 q (paired u X Y 0,B 0,F 0) :=
    jrEM_uniform_bound hu hs.l5 t
  have hi : (paired u X Y 0,B 0,F 0) = start u 0 := by
    simp only [paired,start,hs.initP,hs.initD,hs.initA,hs.initE]
  rw [hi, energyCeiling, layer_energy_zero hu, start_number hu, layerSize_eq] at he
  norm_num [strip] at he
  rw [← (repeated_solution h hs t).2.2.1, repeat_flux]
  linarith [flux_square_bound (B t) (F t) i j (collapse x)]

theorem Solution.uniform_half (hu : normSq u = 1) (h : Solution u q 0 P D A E)
    (hq : 48 * q ^ 2 ≤ Real.pi ^ 2) (t : ℝ) : halfBranch q (A t) := by
  intro i j x
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Real.pi / 2)).mp
  rw [sq_abs, mul_pow]
  linarith [mul_le_mul_of_nonneg_left (h.uniform_flux hu t i j x) (sq_nonneg q)]

/-- Zgodność całych trajektorii z progiem niezależnym od liczby kopii.
Obejmuje również brzeg nierówności i wszystkie ujemne dopuszczalne q. -/
theorem uniform_cap (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0) (hl : 0 ≤ lam)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : 48 * q ^ 2 ≤ Real.pi ^ 2) :
    ∃ (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      Solution u q 0 P D A E ∧ Excitation u q P D A E ∧
      (∀ t, halfBranch q (A t)) ∧ (∀ t x, G q (axisPath u q (paired u P D) A E t) x = 0) ∧
      ∀ z : ℝ → Phase n, (z 0 = axisState u q (join u layerP layerD) 0 0 ∧
        B1General.motion (params lam v hl) (capEnergy q) q z) ↔
        z = axisPath u q (paired u P D) A E := by
  obtain ⟨P,D,A,E,h,he⟩ := excitation_exists hu hq hn
  have hb := h.uniform_half hu hs
  have hi : paired u P D 0 = join u layerP layerD := by rw [paired, h.initP, h.initD]
  refine ⟨P,D,A,E,h,he,hb,matrix_gauss hu h.l5 (h.split 0) (h.gauss 0),fun z => ⟨?_,?_⟩⟩
  · rintro ⟨hz,hm⟩
    exact (cap_match_iff hu hq hv h.l5 (h.split 0) hm
      (by rw [hi,h.initA,h.initE]; exact hz)).mpr hb
  · rintro rfl
    refine ⟨by rw [axisPath,hi,h.initA,h.initE],?_⟩
    exact (cap_lift_iff (lam := lam) (v := v) hu hq h.l5).mpr
      ⟨hb, fun t => (aligned_of_initial hu hv h.l5 (h.split 0) t).1,
        fun t => (aligned_of_initial hu hv h.l5 (h.split 0) t).2.2⟩

/-- Przykład, w którym test globalnej energii z 36A jest zbyt zachowawczy. -/
theorem capSmall_not_necessary (hu : normSq u = 1) (hn : 1 < n 0) (hw : 2 ≤ layerSize n)
    (hl : 0 ≤ lam) (hv : lam = 0 ∨ v ^ 2 = 1) :
    let q := Real.pi / 8
    ¬capSmall u 0 0 0 q (start (n := n) u 0) ∧
      ∃ (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
        Solution u q 0 P D A E ∧ Excitation u q P D A E ∧
        B1General.motion (params lam v hl) (capEnergy q) q (axisPath u q (paired u P D) A E) := by
  dsimp only
  constructor
  · rw [capSmall_iff hu, not_lt]
    nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg Real.pi)]
  · obtain ⟨P,D,A,E,h,he,_,_,hm⟩ := uniform_cap (q := Real.pi / 8) hu
      (by positivity) hn hl hv (by nlinarith [sq_nonneg Real.pi])
    exact ⟨P,D,A,E,h,he,((hm _).mpr rfl).2⟩

end SeedCore.V5.PairN
