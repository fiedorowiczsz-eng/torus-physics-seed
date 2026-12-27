import SeedCore.V5.YangMills.B1ModifiedEnergy

/-!
Extending every physical solution. On any window the correction is
bounded on the compact set of links, so the momentum bound has the
same dependence on the Higgs field as in the Wilson case. No coercivity
assumption is needed for either the correction or the scalar potential.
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
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Change

variable {n : Fin 3 → ℕ}

open B1Restrict.Regular (C11 smooth_pair_lip compose_clm_smooth)
open Set Metric
variable [∀ a, NeZero (n a)] {P : Links n → ℝ}

theorem momentum_growth (c : Couplings) (R H : ℝ) :
    ∃ A D : ℝ, 0 ≤ A ∧ ∀ s : Phase n, Physical s →
      ‖s.1.2.2‖ ≤ R → hamiltonian c s ≤ H → ‖s.2‖ ≤ A * ‖s.1.2.1‖ + D := by
  obtain ⟨B,hB,hb⟩ := matter_lower (n := n) c R
  refine ⟨4*B, 2*H + 6*B + 1, by positivity, ?_⟩
  intro s hu hψ he
  have h1 := hb s.1 (links_bound hu.unitary) hψ
  have h2 := kinetic_bound s.2
  have h3 := bosonic_nonneg c s.1 hu.unitary
  unfold hamiltonian potential at he
  linarith [sq_nonneg (‖s.2‖ - 1)]

theorem scaled_bound (c : Couplings) (hreg : C11 P) (s₀ : Phase n) (hu : Physical s₀) (T : ℝ) (hT : 0 < T) :
    ∃ R : ℝ, ∀ (s : ℝ → Phase n) (η : ℝ → ℝ), s 0 = s₀ → (∀ t, |η t| ≤ 1) →
      (∀ t ∈ Icc (-T) T, HasDerivAt s (η t • vector c P (s t)) t) →
      ∀ t ∈ Icc (-T) T, ‖s t‖ ≤ R := by
  let L := Real.sqrt (number s₀.1.2.2)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Links n) 2).exists_bound_of_continuousOn
    hreg.1.continuous.continuousOn
  obtain ⟨A,D,hA,hp⟩ := momentum_growth (n := n) c L (energy c P s₀ + C)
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
  have he (t : ℝ) (ht : t ∈ Icc (-T) T) : hamiltonian c (s t) ≤ energy c P s₀ + C := by
    have hh := fixed_on_interval (f := fun u => energy c P (s u))
      (fun u hv => scaled_energy hreg (hd u hv)) ht hm
    rw [h0] at hh
    have hl := hC (s t).1.1 (mem_closedBall_zero_iff.mpr (links_bound (hs t ht).unitary))
    rw [Real.norm_eq_abs] at hl
    rw [← hh,energy]
    linarith [(abs_le.mp hl).1]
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

theorem global_Cauchy (c : Couplings) (hP : C11 P) (s₀ : Phase n) (h₀ : Physical s₀) :
    ∃! z : ℝ → Phase n, z 0 = s₀ ∧ Solves c P z :=
  B1Window.global_by_bound (vector_lip c hP) s₀ (scaled_bound c hP s₀ h₀)

end SeedCore.V5.B1Change
