import SeedCore.V5.LiePotential.LieAInitial

/-!
# Dwa niezerowe gatunki bez tła

Stan L5 przechowuje gałęzie w kolejności D, P (ładunki +q, −q).
Podajemy podniesienie do nieograniczonego ruchu Architektury I.
Poza zgodnością Gaussa wszystkie hipotezy dotyczą tylko symetrii
danych początkowych i stałych modelu.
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
open SeedCore.V5.B1YM (Couplings fromSeed seed_length trPair number_bound)
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict (gaussLaw axisLinks constantHiggs gauss_axis_iff axisSite
  currentAligned densityAligned)

variable {n : Fin 3 → ℕ} {u : SeedPair} {c : Couplings} {q : ℝ}

def pairState (u : SeedPair) (s : State2 n) : JRState n := (join u s.1.2 s.1.1,s.2)

variable [∀ a, NeZero (n a)]

theorem pair_gauss (hu : normSq u = 1) (q : ℝ) (s : State2 n) :
    jrGauss u q 0 (pairState u s) = twoSpeciesGauss q s.1.1 s.1.2 s.2.2 := by
  funext x
  simp only [jrGauss,pairState,Pi.zero_apply,mul_zero,sub_zero]
  exact congrFun (jrGauss_twoSpecies hu q s.2.2 s.1.2 s.1.1) x

/-- Wnioski, z których żaden nie jest warunkiem definicji pełnego przepływu. -/
structure ExactPair (c : Couplings) (u : SeedPair) (q : ℝ) (s : State2 n)
    (z : ℝ → State2 n) : Prop where
  start : z 0 = s
  two : DiracMaxwellTwoSpecies c.m c.r q (fun t => (z t).1.1) (fun t => (z t).1.2)
    (fun t => (z t).2.1) (fun t => (z t).2.2)
  lift : orbit c q (axisLift u (pairState u s)) = fun t => axisLift u (pairState u (z t))
  gauss : ∀ t, gaussLaw q 0 (embed u q (z t).2.1) (axisLinks u (z t).2.2)
    (constantHiggs u) 0 (pairState u (z t)).1
  aligned : ∀ t, densityAligned u (pairState u (z t)).1 ∧
    currentAligned u c.r (embed u q (z t).2.1) (pairState u (z t)).1

theorem Grading.two_species_initial (T : Grading n c) (hu : normSq u = 1)
    (hg : c.gY = 0) (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (hq : q ≠ 0)
    (s : State2 n) (hs : T.Split s.1.2 s.1.1)
    (hG : twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0) :
    ∃! z, ExactPair c u q s z := by
  obtain ⟨z,⟨h0,hd⟩,he⟩ := twoSpecies_global_well_posed c.m c.r q s.1.1 s.1.2 s.2.1 s.2.2
  have hz : z 0 = s := h0
  let y := fun t => pairState u (z t)
  have hy : Reduced c u q y := by
    rw [Reduced, hg]
    exact (embeddedJRMaxwell_iff_twoSpecies hu c.m c.r q (fun t => (z t).2.1)
      (fun t => (z t).2.2) (fun t => (z t).1.2) (fun t => (z t).1.1)).mpr hd
  have hi : T.spinSymmetry u (y 0).1 = (y 0).1 := by
    dsimp only [y]
    rw [hz]
    exact (T.split_iff hu _ _).mpr hs
  have hL := (T.fixed_lift_iff hu hy hi).mpr (fun _ => balance_at_minimum (c := c) hu hg hv _)
  have hstart : y 0 = pairState u s := congrArg (pairState u) hz
  rw [hstart] at hL
  refine ⟨z,⟨hz,hd,hL,?_,?_⟩,fun w hw => he w ⟨hw.start,hw.two⟩⟩
  · have hg₀ : jrGauss u q 0 (y 0) = 0 := by rw [hstart, pair_gauss hu]; exact hG
    have hz₀ : axisSite (n := n) u 0 = 0 := by funext x; simp [axisSite]
    intro t
    have hh := T.fixed_gauss hu hq hy hi 0 hg₀ t
    rw [hz₀] at hh
    exact hh
  · intro t
    exact T.aligned hu (T.reduced_fixed hu hy hi t) q _

variable {s : State2 n} {z : ℝ → State2 n}

theorem ExactPair.norms (h : ExactPair c u q s z) (t : ℝ) :
    (∑ x, diracDensity ((z t).1.1 x)) = (∑ x, diracDensity (s.1.1 x)) ∧
    (∑ x, diracDensity ((z t).1.2 x)) = (∑ x, diracDensity (s.1.2 x)) := by
  have hh := twoSpecies_norms_conserved c.m c.r q _ _ _ _ h.two t 0
  rwa [h.start] at hh

theorem ExactPair.both (h : ExactPair c u q s z) (hd : s.1.1 ≠ 0) (hp : s.1.2 ≠ 0)
    (t : ℝ) : (z t).1.1 ≠ 0 ∧ (z t).1.2 ≠ 0 := by
  have hn {X Y : DiracField n} (hY : Y ≠ 0)
      (he : (∑ x, diracDensity (X x)) = ∑ x, diracDensity (Y x)) : X ≠ 0 := by
    intro hz
    have hb := field_bound Y
    rw [← he, hz] at hb
    simp [diracDensity, normSq] at hb
    exact hY hb
  exact ⟨hn hd (h.norms t).1,hn hp (h.norms t).2⟩

theorem ExactPair.full_unique (h : ExactPair c u q s z) (w : ℝ → Space n) :
    w 0 = axisLift u (pairState u s) ∧ HamiltonTrajectory c q w ↔
      w = fun t => axisLift u (pairState u (z t)) := by
  rw [← h.lift, hamiltonTrajectory_iff]
  exact ⟨fun hw => hw.2.eq_orbit hw.1, by rintro rfl; exact orbit_spec _ _ _⟩

theorem ExactPair.real_flux (h : ExactPair c u q s z) (t : ℝ) (a b : Fin 3) (x : Sites n) :
    fieldFlux (orbit c q (axisLift u (pairState u s)) t).1.1.1 a b x =
      flux (z t).2.1 a b x • fromSeed u := by
  rw [h.lift]
  exact fieldFlux_paint u _ _ _ _

theorem pair_orbit_norm_pos (c : Couplings) (q : ℝ) (s : State2 n) (hu : normSq u = 1)
    (hd : s.1.1 ≠ 0) (t : ℝ) :
    0 < spinNorm (orbit c q (axisLift u (pairState u s)) t).1.2 := by
  rw [(orbit_invariants c q _ t).2.2]
  have hx : join u s.1.2 s.1.1 ≠ 0 := by
    intro he
    have hz : join (n := n) u 0 0 = 0 := by
      funext x i
      simp [join, mix_as_iso, actSpinor_apply]
    exact hd ((join_inj hu).mp (he.trans hz.symm)).2
  exact lt_of_lt_of_le (norm_pos_iff.mpr hx) (number_bound _)

theorem ExactPair.real_flux_ne (h : ExactPair c u q s z) (hu : normSq u = 1)
    {t : ℝ} {a b : Fin 3} {x : Sites n} (hf : flux (z t).2.1 a b x ≠ 0) :
    fieldFlux (orbit c q (axisLift u (pairState u s)) t).1.1.1 a b x ≠ 0 := by
  have hn : fromSeed u ≠ 0 := by
    intro h0
    have hh := seed_length hu
    rw [h0] at hh
    simp [trPair] at hh
  rw [h.real_flux]
  exact smul_ne_zero hf hn

end SeedCore.V5.LieA
