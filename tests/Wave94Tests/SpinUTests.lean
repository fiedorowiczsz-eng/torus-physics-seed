import SeedCore.V5.Sector.SpinUAction
import SeedCore.V5.Sector.SpinUAlgebra
import SeedCore.V5.Sector.SpinUAligned
import SeedCore.V5.Sector.SpinUCurl
import SeedCore.V5.Sector.SpinUDefect
import SeedCore.V5.Sector.SpinUEnergy
import SeedCore.V5.Sector.SpinUFeedback
import SeedCore.V5.Sector.SpinUFixed
import SeedCore.V5.Sector.SpinUInitial
import SeedCore.V5.Sector.SpinUInterference
import SeedCore.V5.Sector.SpinUMotion
import SeedCore.V5.Sector.SpinUNeutral
import SeedCore.V5.Sector.SpinUObstruction
import SeedCore.V5.Sector.SpinUPopulation
import SeedCore.V5.Sector.SpinURadial
import SeedCore.V5.Sector.SpinUScalar
import SeedCore.V5.Sector.SpinUSharp
import SeedCore.V5.Sector.SpinUSupport
import SeedCore.V5.Sector.SpinUSymplectic
import SeedCore.V5.Sector.SpinUWave
import SeedCore.V5.Sector.SpinUWitness
import SeedCore.V5.Sector.SpinUYukawa

/-!
# Testy dodatnie i negatywne inwolucji SU(2) × ℝ

Wszystkie przykłady korzystają z tych samych definicji energii, siły
oraz trajektorii co twierdzenia produkcyjne.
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

namespace Checks

abbrev grid (_ : Fin 3) : ℕ := 3

def good : Couplings := zeroMass 2 (by norm_num)
def wrongRadius : Couplings := ⟨0,0,0,1,2,by norm_num⟩
def active : Couplings := ⟨0,0,3,2,1,by norm_num⟩

/-- Ładunki nie mają obowiązku być przeciwne, całkowite ani różne od zera. -/
theorem arbitrary_charges (Q : Fin 2 → ℝ) (b : Mode) (s : World grid (Fin 2)) :
    let d := { duo good b 1 with Q := Q }
    sigma (sigma s) = s ∧ energy d (sigma s) = energy d s ∧
    speed d (sigma s) = sigma (speed d s) ∧ (Law d (sigma s) ↔ Law d s) := by
  let d := { duo good b 1 with Q := Q }
  exact ⟨sigma_sq s,sigma_energy (d := d) rfl rfl rfl s,
    sigma_speed (d := d) rfl rfl rfl s,sigma_law_iff d s⟩

theorem variational (b : Mode) (z : ℝ → World grid (Fin 2)) :
    HamiltonPath (duo good b 5) (fun u => sigma (z u)) ↔ HamiltonPath (duo good b 5) z :=
  sigma_hamilton_path_iff rfl rfl rfl z

/-- Niezerowe tło rzeczywistych potencjałów nie psuje podziału. -/
theorem arbitrary_phase (b : Mode) (A E : LinkArray grid) :
    let s : World grid (Fin 2) := (((fun _ _ => 1, radialField 1), A, layer), (0,radialField 0), E)
    sigma s = s ∧ Aligned (duo good b 5) s := by
  have hf := (fixed_identity_iff (ι := Fin 2) A E 1 0 layer).mpr layer_split
  exact ⟨hf,((fixed_iff _).mp hf).aligned rfl⟩

/-- Sama osiowość prądu i gęstości nie daje odwrotności twierdzenia.
Na czystej drugiej linii umieszczamy lewy zamiast prawego składnika. -/
theorem aligned_outside_fix :
    let D : DiracField grid := fun _ => (pole,0)
    let X := join pole 0 D
    SeedCore.V5.B1Restrict.densityAligned pole X ∧
    SeedCore.V5.B1Restrict.currentAligned pole 0 (embed pole 5 0) X ∧
    twist (X 0) ≠ X 0 := by
  refine ⟨SeedCore.V5.B1Restrict.densityAligned_pure pole_unit _,
    SeedCore.V5.B1Restrict.currentAligned_pure pole_unit 0 5 0 _,?_⟩
  rw [ne_eq, twist_iff]
  intro h
  have he := h.2
  simp only [join, mix_as_iso, frame_pole, actSpinor_one] at he
  change pole = 0 at he
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg Prod.fst he)

/-- Kierunek σ₁ może wykryć tylko jedną z dwóch składowych zespolonych.
Obie konwencje masy dają tu tę samą, niezerową interferencję. -/
theorem coherence (b : Mode) :
    let d := duo active b 1
    let s := witness grid (fromSeed pole)
    interference d (fun i => s.1.2.2 i 0) = 6 * (1 + Complex.I) ∧
    ¬Along ((forceU d s.1).2 0) := by
  let d := duo active b 1
  let s := witness grid (fromSeed pole)
  have he : interference d (fun i => s.1.2.2 i 0) = 6 * (1 + Complex.I) := by
    norm_num [interference, d, s, duo, active, Model.y, witness, layer_origin,
      Fin.sum_univ_two, overlap, pair, pairInner]
    ring
  refine ⟨he,?_⟩
  change ¬Along ((forceU d s.1).2 0)
  rw [pole_force_along_iff d (s := s) (witness_valid _) witness_sector rfl, he]
  intro hn
  have hh := congrArg Complex.re hn
  norm_num [Complex.mul_re] at hh

/-- Neutralny stan w Fix z niezerowym prądem kolorowym wzdłuż osi. -/
theorem axial_is_not_static (b : Mode) :
    let d := duo good b 5
    let s := skewState grid
    valid s ∧ Law d s ∧ sigma s = s ∧ Aligned d s ∧
    flux (currentR d s.1) 2 0 0 = 5 ∧ colourRHS d s.1 2 0 (fromSeed pole) = 1 ∧
    ∀ z, LocalSystem d z → z 0 = s → ∀ ε : ℝ, 0 < ε →
      ∃ t, 0 < t ∧ t < ε ∧ (z t).1.1.1 2 0 ≠ 1 := by
  obtain ⟨hv,hl,hf,hj,hc⟩ := skew_feedback (n := grid) (by decide) good b 5
  exact ⟨hv,hl,hf,skew_sector.aligned rfl,hj,hc,fun _ hz h0 _ hε => identity_departure hz h0 hε⟩

theorem neutral_flux_and_current (b : Mode) :
    let d := duo good b 5
    let s := witness grid (fromSeed pole)
    valid s ∧ Law d s ∧ sigma s = s ∧ currentR d s.1 2 0 = 10 ∧
      flux (currentR d s.1) 2 0 0 = 10 ∧ flux s.1.2.1 = 0 := by
  obtain ⟨hv,hl,hf,_,hB,hj,hc,_⟩ :=
    neutral_signal (n := grid) (q := 5) (by decide) (by norm_num) good b
  exact ⟨hv,hl,hf,hj.trans (by norm_num),hc.trans (by norm_num),hB⟩

theorem large_flux_and_rotating_current :
    ∃ s : World grid (Fin 2), Law (duo good .scalar 1) s ∧ sigma s = s ∧
      2 * Real.pi < |flux s.1.2.1 2 0 0| ∧
      flux (currentR (duo good .scalar 1) s.1) 2 0 0 ≠ 0 := by
  obtain ⟨s,_,hl,hf,_,_,hb,_,hj⟩ :=
    arbitrary_initial_flux (n := grid) (by decide) good .scalar 1 (4 * Real.pi) rfl
  refine ⟨s,hl,hf,?_,?_⟩
  · rw [hb, abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  · rw [hj]
    norm_num

theorem neutral_flow (b : Mode) {z : ℝ → World grid (Fin 2)}
    (hz : Motion (duo good b 5) z) (h0 : z 0 = witness grid (fromSeed pole)) :
    (∀ t, Rest (z t) 1 ∧ Aligned (duo good b 5) (z t) ∧
      ∀ i j, 0 < population (z t) i j) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (z t).1.2.1 2 0 0 ≠ 0) := by
  constructor
  · intro t
    obtain ⟨_,_,_,ha,hp,hn⟩ :=
      neutral_all_times rfl rfl rfl (Or.inr (by norm_num [good, zeroMass])) hz h0 t
    exact ⟨hp,ha,fun i j => (hn i j).2.1⟩
  · exact fun _ hε => witness_flux (by decide) (by norm_num) hz h0 hε

/-- Zerowy współczynnik kwartyczny dopuszcza dowolny promień v. -/
theorem flat_potential (v : ℝ) (b : Mode) {z : ℝ → World grid (Fin 2)}
    (hz : Motion (duo ⟨0,0,0,0,v,le_rfl⟩ b 5) z)
    (h0 : z 0 = witness grid (fromSeed pole)) :
    ∀ t, (z t).1.1.2 = (fun _ => fromSeed pole) ∧ (z t).2.1.2 = 0 := by
  exact (initial_higgs_iff (d := duo ⟨0,0,0,0,v,le_rfl⟩ b 5) rfl rfl rfl hz
    (by rw [h0]; exact witness_valid _) (by rw [h0]; exact witness_sector)
    (by rw [h0]; rfl) (by rw [h0]; rfl)).mpr (Or.inl rfl)

theorem wrong_radius_moves {z : ℝ → World grid (Fin 2)}
    (hz : Motion (duo wrongRadius .chiral 5) z) (h0 : z 0 = witness grid (fromSeed pole)) :
    ¬∀ t, Rest (z t) 1 := by
  have he := initial_higgs_iff (d := duo wrongRadius .chiral 5) rfl rfl rfl hz
    (by rw [h0]; exact witness_valid _) (by rw [h0]; exact witness_sector)
    (by rw [h0]; rfl) (by rw [h0]; rfl)
  simp only [pole_rest_iff, he]
  norm_num [duo, wrongRadius]

/-- Siła równoważąca r=2 dla λ=2 i v=1. -/
theorem forced_wave_at_two :
    Driven good (fun _ _ => 48) (fun _ => atRest grid 2) ∧
    ¬Driven good (fun _ _ => 0) (fun _ => atRest grid 2) := by
  rw [drive_atRest_iff, drive_atRest_iff]
  constructor
  · intro t x
    norm_num [restoring, good, zeroMass]
  · intro h
    have hh := h 0 0
    norm_num [restoring, good, zeroMass] at hh

/-- Jeden stan, ten sam znak siły w obu trybach. -/
theorem both_yukawa (b : Mode) :
    let d := duo active b 5
    let s := witness grid (fromSeed pole)
    valid s ∧ Law d s ∧ sigma s = s ∧
    trPair ((forceU d s.1).2 0).val transverseC.val = -6 ∧
    speed d (sigma s) ≠ sigma (speed d s) ∧
    energy d (sigma (witness grid transverseC)) ≠ energy d (witness grid transverseC) := by
  have hy : active.gY ≠ 0 := by norm_num [active]
  exact ⟨witness_valid _, witness_law active b 5 _, witness_fixed,
    (witness_force active b 5).trans (by norm_num [active]), witness_speed_failure hy b 5,
    witness_energy_failure hy b 5⟩

theorem transverse_escape (b : Mode) {z : ℝ → World grid (Fin 2)}
    (hz : Motion (duo active b 5) z) (h0 : z 0 = witness grid (fromSeed pole)) :
    ¬Motion (duo active b 5) (fun t => sigma (z t)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ ¬Along ((z t).1.1.2 0) := by
  have hy : active.gY ≠ 0 := by norm_num [active]
  exact ⟨neutral_motion_failure hy hz h0,fun _ hε => (witness_departure hy hz h0 hε).2⟩

theorem orientation_zero (b : Mode) (s : World grid (Fin 2)) :
    let d := { duo active b 5 with orientation := fun _ => 0 }
    d.c.gY ≠ 0 ∧ energy d (sigma s) = energy d s ∧ speed d (sigma s) = sigma (speed d s) := by
  let d := { duo active b 5 with orientation := fun _ => 0 }
  have hy (i : Fin 2) : d.y i = 0 := by simp [d, Model.y]
  exact ⟨by norm_num [duo, active],silent_energy (d := d) rfl rfl hy s,
    silent_speed (d := d) rfl rfl hy s⟩

open Filter Topology

/-- Ujemny ładunek wybiera ujemny znak strumienia. Obie projekcje
Higgsa wychodzą z osi w tym samym czasie, także przed chwilą zerową. -/
theorem simultaneous (b : Mode) {z : ℝ → World grid (Fin 2)}
    (hz : Motion (duo active b (-3)) z) (h0 : z 0 = witness grid (fromSeed pole)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), flux (z t).1.2.1 2 0 0 < 0 ∧
      ¬Along ((z t).2.1.2 0) ∧ ¬Along ((z t).1.1.2 0) := by
  have hh := joint_onset (by decide) (by norm_num) (by norm_num [active]) hz h0
  filter_upwards [hh] with t ht
  exact ⟨by linarith [ht.1],ht.2.2.1,ht.2.2.2.1⟩

/-- Przeciwne orientacje i identyczne spinory kasują całe źródło
w chwili początkowej. Nie przywraca to symetrii równań spinorowych. -/
theorem cancelled_source (b : Mode) :
    let d := { duo active b 5 with orientation := pol }
    let s : World grid (Fin 2) :=
      (((fun _ _ => 1, fun _ => fromSeed pole), 0, fun _ => layer 0), (0,0), 0)
    valid s ∧ Law d s ∧ Sector s ∧
    (∀ x K, (∑ i, sourceY b (d.y i) (s.1.2.2 i x) K) = 0) ∧
    ∀ z, Motion d z → z 0 = s → ¬∀ t, Sector (z t) := by
  let d := { duo active b 5 with orientation := pol }
  let s : World grid (Fin 2) :=
    (((fun _ _ => 1, fun _ => fromSeed pole), 0, fun _ => layer 0), (0,0), 0)
  change valid s ∧ Law d s ∧ Sector s ∧
    (∀ x K, (∑ i, sourceY b (d.y i) (s.1.2.2 i x) K) = 0) ∧
    ∀ z, Motion d z → z 0 = s → ¬∀ t, Sector (z t)
  have hw := witness_sector (n := grid)
  have hs : Sector s := ⟨hw.links,hw.electric,hw.higgs,hw.momentum,fun _ => layer_split 0⟩
  refine ⟨witness_valid (n := grid) (fromSeed pole),?_,hs,?_,?_⟩
  · constructor
    · intro x
      simp [gaussSU,s,layer_charge,covDivE,bracket]
    · intro x
      simp [gaussR,s,d,duo,pol,Fin.sum_univ_two,divergence,diff]
  · intro x K
    simp [s,d,Model.y,pol,Fin.sum_univ_two,sourceY]
  · intro z hz h0 ht
    have hh := (sector_persists_iff (d := d) rfl rfl hz (by rw [h0]; exact hs)
      (by rw [h0])).mp ht
    have he := hh 0 (by norm_num [d,duo,Model.y,pol,active])
    rw [h0] at he
    exact layer_nonzero (n := grid) 0 he

/-- Dodatnia masa daje policzalny kontrprzykład już przy U = I. -/
theorem mass_detected (b : Mode) :
    let d := duo { good with m := 1, r := 4 } b 0
    let s := uniform grid (Fin 2) 1
    valid s ∧ energy d (sigma s) ≠ energy d s ∧ speed d (sigma s) ≠ sigma (speed d s) := by
  let d := duo { good with m := 1, r := 4 } b 0
  let s := uniform grid (Fin 2) 1
  have hn : energy d (sigma s) ≠ energy d s := by
    intro he
    have hh := uniform_necessary (n := grid) d 1 he
    norm_num [d, duo] at hh
  exact ⟨uniform_valid (Or.inl rfl),hn,fun h => hn (speed_symmetry_implies_energy h)⟩

/-- Na kracie jednowęzłowej łącza centralne wciąż testują część Wilsona. -/
theorem wilson_detected :
    let d := duo { good with r := 1 } .scalar 0
    ∃ s : World (fun _ => 1) (Fin 2), valid s ∧ energy d (sigma s) ≠ energy d s := by
  let d := duo { good with r := 1 } .scalar 0
  refine ⟨uniform (fun _ => 1) (Fin 2) (-1),uniform_valid (Or.inr rfl),?_⟩
  intro h
  have hh := uniform_necessary (n := fun _ => 1) d (-1) h
  norm_num [d, duo, good, zeroMass] at hh

end Checks

end SeedCore.V5.SpinU
