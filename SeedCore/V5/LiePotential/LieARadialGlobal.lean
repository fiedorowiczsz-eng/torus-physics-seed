import SeedCore.V5.LiePotential.LieARadialHamilton
import SeedCore.V5.LiePotential.LieARadialGauss

/-!
# Globalność ograniczonego układu radialnego

Energia i liczba fermionowa mają zerową pochodną także po wspólnym
przeskalowaniu czasu. Rzut pozostawia składowe spinowe i kinematykę
obu położeń. Oszacowanie pędu z pełnej teorii działa na osadzeniu,
a ograniczony operator odczytu daje oszacowanie samych zmiennych.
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
open SeedCore.V5.B1YM
open Set

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings}
variable {q t η : ℝ} {z : ℝ → Radial n}

theorem scaled_radial_energy (hu : normSq u = 1)
    (hd : HasDerivAt z (η • radialVector c u q (z t)) t) :
    HasDerivAt (fun a => radialEnergy c u q (z a)) 0 t := by
  refine (radialEnergy_rate hu c q hd).congr_deriv ?_
  rw [radialArea,map_smul,symp_smul,symp_self,mul_zero]

theorem scaled_radial_number (hd : HasDerivAt z (η • radialVector c u q (z t)) t) :
    HasDerivAt (fun a => number (radialIn u (z a)).1.2) 0 t := by
  have hw := ((derivative_prod_iff _ _ _).mp hd).1
  have hψ := ((derivative_prod_iff _ _ _).mp hw).1
  exact fermion_number_rate c (links q (radialIn u (z t)).1.1.1) (radialIn u (z t)).1.1.2 hψ

theorem scaled_radial_position (hu : normSq u = 1)
    (hd : HasDerivAt z (η • radialVector c u q (z t)) t) :
    HasDerivAt (fun a => (radialIn u (z a)).1.1) (η • (radialIn u (z t)).2) t := by
  have h : HasDerivAt (fun a => radialIn u (z a))
      (radialIn u (η • radialVector c u q (z t))) t :=
    (radialIn u).hasFDerivAt.comp_hasDerivAt t hd
  rw [map_smul,radialVector,radial_project] at h
  have hm := radial_project u (radialIn u (z t))
  rw [radial_inverse hu] at hm
  have hp : (radialIn u (z t)).2 = projectMom u (radialIn u (z t)).2 :=
    congrArg Prod.snd hm
  rw [hp]
  exact ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp h).1).1

theorem linear_read_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖L x‖ ≤ C * ‖x‖ :=
  ⟨‖L‖,norm_nonneg _,L.le_opNorm⟩

theorem radial_window (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s₀ : Radial n)
    (T : ℝ) (hT : 0 < T) :
    ∃ R : ℝ, ∀ (s : ℝ → Radial n) (μ : ℝ → ℝ), s 0 = s₀ → (∀ t, |μ t| ≤ 1) →
      (∀ t ∈ Icc (-T) T, HasDerivAt s (μ t • radialVector c u q (s t)) t) →
      ∀ t ∈ Icc (-T) T, ‖s t‖ ≤ R := by
  let L := spinNorm (radialIn u s₀).1.2
  obtain ⟨B,D,hB,hp⟩ := affine_growth (n := n) c q L (radialEnergy c u q s₀)
  obtain ⟨G,hG⟩ := gronwall_window ‖(radialIn u s₀).1.1‖ B D T
  obtain ⟨C,hC,hout⟩ := linear_read_bound (radialOut (n := n) u)
  refine ⟨C * max (max G L) (B*G+D), ?_⟩
  intro s μ h0 hμ hd
  let w := fun a => radialIn u (s a)
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  have hψ (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(w t).1.2‖ ≤ L := by
    have hh := fixed_on_interval (f := fun a => number (radialIn u (s a)).1.2)
      (fun a hv => scaled_radial_number (hd a hv)) ht hm
    rw [h0] at hh
    exact (number_bound _).trans_eq (congrArg Real.sqrt hh)
  have he (t : ℝ) (ht : t ∈ Icc (-T) T) : radialEnergy c u q (s t) = radialEnergy c u q s₀ := by
    rw [← h0]
    exact fixed_on_interval (f := fun a => radialEnergy c u q (s a))
      (fun a hv => scaled_radial_energy hu (hd a hv)) ht hm
  have hP (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(w t).2‖ ≤ B*‖(w t).1.1‖+D :=
    hp _ (hψ t ht) (he t ht)
  have hQ (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖μ t • (w t).2‖ ≤ B*‖(w t).1.1‖+D := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hμ t)).trans (hP t ht)
  intro t ht
  have hg := symmetric_growth (f := fun a => (w a).1.1) (d := fun a => μ a • (w a).2)
    (fun a hv => scaled_radial_position hu (hd a hv)) hQ t ht
  have hw : w 0 = radialIn u s₀ := congrArg (radialIn u) h0
  rw [hw] at hg
  have hq := hg.trans (hG t ht)
  have hr : ‖s t‖ ≤ C * ‖radialIn u (s t)‖ :=
    (congrArg norm (radial_inverse hu (s t)).symm).trans_le (hout _)
  apply hr.trans
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le_max (max_le_max hq (hψ t ht))
    ((hP t ht).trans (add_le_add (mul_le_mul_of_nonneg_left hq hB) le_rfl))

theorem radial_unique (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s₀ : Radial n) :
    ∃! y : ℝ → Radial n, y 0 = s₀ ∧ RadialMotion c u q y := by
  simp only [radialMotion_iff hu]
  exact global_by_bound (radialVector_smooth c u q) s₀ (radial_window hu c q s₀)

theorem RadialMotion.invariants (hd : RadialMotion c u q z) (hu : normSq u = 1)
    (b : Sites n → ℝ) (a t : ℝ) :
    radialEnergy c u q (z a) = radialEnergy c u q (z t) ∧
    spinNorm (z a).1.1 = spinNorm (z t).1.1 ∧ jrGauss u q b (z a).1 = jrGauss u q b (z t).1 := by
  have h (s : ℝ) : HasDerivAt z ((1 : ℝ) • radialVector c u q (z s)) s := by
    rw [one_smul]
    exact (radialMotion_iff hu _ _ _).mp hd s
  exact ⟨fixed_on_line (f := fun s => radialEnergy c u q (z s))
      (fun s => scaled_radial_energy hu (h s)) a t,
    congrArg Real.sqrt (fixed_on_line (f := fun s => number (radialIn u (z s)).1.2)
      (fun s => scaled_radial_number (h s)) a t),hd.gauss hu b a t⟩

/-- Ustalone tylko dane początkowe. Każde rozwiązanie powyższych
równań radialnych z takim spinem ma jednoznaczne podniesienie pełne. -/
theorem RadialMotion.full_of_fixed (hd : RadialMotion c u q z) (hu : normSq u = 1)
    (T : Grading n c) (hs : T.spinSymmetry u (z 0).1.1 = (z 0).1.1) :
    orbit c q (radialLift u (z 0)) = (fun t => radialLift u (z t)) ∧
    ∀ t, T.spinSymmetry u (z t).1.1 = (z t).1.1 := by
  obtain ⟨w,hw,hdw,hψ,ho,_⟩ := T.radial_global hu q (z 0) hs
  have hh : w = z := (radial_unique hu c q (z 0)).unique ⟨hw,hdw⟩ ⟨rfl,hd⟩
  rw [hh] at hψ ho
  exact ⟨ho,hψ⟩

end SeedCore.V5.LieA
