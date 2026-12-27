import SeedCore.V5.YangMills.B1YMConservation
import SeedCore.V5.YangMills.B1YMRegularity
import SeedCore.V5.YangMills.B1YMCoupling

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Oszacowanie a priori. Składnik JR jest afiniczny w Higgsie.
Zwartość w pozostałych zmiennych i ograniczenie kinetyki dają wzrost
co najwyżej liniowy w normie Higgsa, również dla λ = 0. -/

open Set Metric

variable {n : Fin 3 → ℕ}

theorem links_bound {U : Links n} (h : ∀ a x, IsUnitaryMat (U a x)) :
    ‖U‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr fun a =>
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr fun x => ?_
  nlinarith [unitary_norm_sq (h a x)]

variable [∀ a, NeZero (n a)]

theorem momentum_growth (c : Couplings) (R H : ℝ) :
    ∃ A D : ℝ, 0 ≤ A ∧ ∀ s : Phase n, Physical s →
      ‖s.1.2.2‖ ≤ R → hamiltonian c s = H → ‖s.2‖ ≤ A * ‖s.1.2.1‖ + D := by
  obtain ⟨B,hB,hb⟩ := matter_lower (n := n) c R
  refine ⟨4*B, 2*H + 6*B + 1, by positivity, ?_⟩
  intro s hu hψ he
  have h1 := hb s.1 (links_bound hu.unitary) hψ
  have h2 := kinetic_bound s.2
  have h3 := bosonic_nonneg c s.1 hu.unitary
  unfold hamiltonian potential at he
  linarith [sq_nonneg (‖s.2‖ - 1)]

theorem scaled_bound (c : Couplings) (s₀ : Phase n) (hu : Physical s₀) (T : ℝ) (hT : 0 < T) :
    ∃ R : ℝ, ∀ (s : ℝ → Phase n) (η : ℝ → ℝ), s 0 = s₀ → (∀ t, |η t| ≤ 1) →
      (∀ t ∈ Icc (-T) T, HasDerivAt s (η t • rhs c (s t)) t) →
      ∀ t ∈ Icc (-T) T, ‖s t‖ ≤ R := by
  let L := Real.sqrt (number s₀.1.2.2)
  obtain ⟨A,D,hA,hp⟩ := momentum_growth (n := n) c L (hamiltonian c s₀)
  obtain ⟨G,hG⟩ := gronwall_window ‖s₀.1.2.1‖ A D T
  refine ⟨max (max 2 (max G L)) (A*G+D),?_⟩
  intro s η h0 hη hd
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  have hs (t : ℝ) (ht : t ∈ Icc (-T) T) : Physical (s t) :=
    scaled_physical hT.le (h0.symm ▸ hu) hd ht
  have hψ (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(s t).1.2.2‖ ≤ L := by
    have hh := fixed_on_interval (f := fun u => number (s u).1.2.2)
      (fun u hv => scaled_number (hd u hv)) ht hm
    rw [h0] at hh
    exact (number_bound _).trans_eq (congrArg Real.sqrt hh)
  have he (t : ℝ) (ht : t ∈ Icc (-T) T) : hamiltonian c (s t) = hamiltonian c s₀ := by
    rw [← h0]
    exact fixed_on_interval (f := fun u => hamiltonian c (s u))
      (fun u hv => scaled_energy (hd u hv)) ht hm
  have hP (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(s t).2‖ ≤ A*‖(s t).1.2.1‖+D :=
    hp _ (hs t ht) (hψ t ht) (he t ht)
  have hdΦ (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖η t • (s t).2.2‖ ≤ A*‖(s t).1.2.1‖+D := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hη t)).trans
      ((norm_snd_le _).trans (hP t ht))
  intro t ht
  have hg := symmetric_growth (f := fun u => (s u).1.2.1) (d := fun u => η u • (s u).2.2)
    (fun u hv => scaled_higgs (hd u hv)) hdΦ t ht
  rw [h0] at hg
  have hφ := hg.trans (hG t ht)
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le_max (max_le_max (links_bound (hs t ht).unitary) (max_le_max hφ (hψ t ht)))
    ((hP t ht).trans (add_le_add (mul_le_mul_of_nonneg_left hφ hA) le_rfl))

/-- Istnienie i jednoznaczność na całej ℝ dla wszystkich fizycznych
danych początkowych, również z niezerowym ładunkiem Gaussa. -/
theorem global_Cauchy (c : Couplings) (s₀ : Phase n) (h₀ : Physical s₀) :
    ∃! z : ℝ → Phase n, z 0 = s₀ ∧ Evolves c z :=
  global_by_bound (rhs_smooth c) s₀ (scaled_bound c s₀ h₀)

end SeedCore.V5.B1YM
