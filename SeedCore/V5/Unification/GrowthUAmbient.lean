import SeedCore.V5.Unification.GrowthUEnergy
import SeedCore.V5.Unification.GrowthUValidity

/-!
The stated differential identities hold even at arbitrary matrix data.
The Gram matrix, hence the Frobenius norm, of each link is preserved.
On a bounded link ball one replaces nonnegativity of the Wilson term
by its finite lower bound. No determinant or invertibility is needed.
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
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

open Set Metric

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

private theorem norm_of_gram {V U : Mat2} (h : Vᴴ * V = Uᴴ * U) : ‖V‖ = ‖U‖ := by
  have he : trPair Vᴴ V = trPair Uᴴ U := by simp only [trPair,h]
  rw [trPair_norm,trPair_norm] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

omit [∀ a, NeZero (n a)] in
theorem parallel_norm (q : ℝ) (U : Links n) (A : LinkArray n) :
    ‖parallelLink q U A‖ ≤ ‖U‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
  have h : ‖parallelLink q U A a x‖ = ‖U a x‖ := by
    apply norm_of_gram
    rw [parallelLink,conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_eq_one_comm.mp (gridLink_unit q A a x),one_smul]
  exact h.trans_le ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _))

theorem scaled_links {d : Model ι} {z : ℝ → World n ι} {a b u t : ℝ} {μ : ℝ → ℝ}
    (hd : ∀ r ∈ Icc a b, HasDerivAt z (μ r • speed d (z r)) r)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖(z t).1.1.1‖ ≤ ‖(z u).1.1.1‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
  have hg := fixed_on_interval (f := fun r => ((z r).1.1.1 i x)ᴴ * (z r).1.1.1 i x)
    (fun r hr => gram_rate (scaled_link_rate (hd r hr) i x)) ht hu
  exact (norm_of_gram hg).trans_le ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _))

omit [Fintype ι] in
/-- Changing the link changes only the part independent of Φ. The
first term on the right can use the larger compact link ball, the
other two are covered by the original estimate at V = 0. -/
private theorem separate_higgs (d : Model ι) (i : ι) (V : Links n) (Φ : Scalar n)
    (ψ : DoubletField n) :
    compactTerm d i (V,Φ,ψ) = compactTerm d i (V,0,ψ) +
      (compactTerm d i (0,Φ,ψ) - compactTerm d i (0,0,ψ)) := by
  unfold compactTerm
  ring

theorem bounded_links_matter (d : Model ι) (K R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : World n ι, ‖s.1.1.1‖ ≤ K → ‖s.1.2.2‖ ≤ R →
      |d.weight * ∑ i, matterTerm d s.1 i| ≤ B * (2 * ‖s.1.1.2‖ + 3) := by
  choose b hb h using fun i => term_control (n := n) d i R
  choose m hm using fun i =>
    (isCompact_closedBall (0 : Fields n) (max K R)).exists_bound_of_continuousOn
      (term_smooth d i).continuous.continuousOn
  let c := fun i => max (m i) 0 + 2 * b i
  have hc (i) : 0 ≤ c i := add_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) (hb i))
  refine ⟨d.weight * ∑ i, c i, mul_nonneg d.positive.le
    (Finset.sum_nonneg fun i _ => hc i), ?_⟩
  intro s hu hp
  rw [abs_mul, abs_of_pos d.positive, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) d.positive.le
  let V := linksAt d s.1 i
  let Φ := s.1.1.2
  let ψ := s.1.2.2 i
  have hV : ‖V‖ ≤ K := (parallel_norm (d.Q i) s.1.1.1 s.1.2.1).trans hu
  have hψ : ‖ψ‖ ≤ R := (norm_le_pi_norm s.1.2.2 i).trans hp
  have hM : 0 ≤ max (m i) 0 := le_max_right _ _
  have hx : |compactTerm d i (V,0,ψ)| ≤ max (m i) 0 := by
    rw [← Real.norm_eq_abs]
    refine (hm i _ (mem_closedBall_zero_iff.mpr ?_)).trans (le_max_left _ _)
    rw [Prod.norm_def,Prod.norm_def,norm_zero]
    exact max_le_max hV (max_le ((norm_nonneg _).trans hψ) hψ)
  have hy := h i 0 Φ ψ (by simp) hψ
  have hz := h i 0 0 ψ (by simp) hψ
  rw [term_eq,separate_higgs]
  refine (abs_add_le _ _).trans ((add_le_add hx
    ((abs_sub _ _).trans (add_le_add hy hz))).trans ?_)
  rw [norm_zero]
  change max (m i) 0 + (b i * (2 * ‖Φ‖ + 3) + b i * (2 * 0 + 3)) ≤
    (max (m i) 0 + 2 * b i) * (2 * ‖Φ‖ + 3)
  linarith only [hM,mul_nonneg hM (norm_nonneg Φ),mul_nonneg (hb i) (norm_nonneg Φ)]

theorem bounded_links_momentum (d : Model ι) (K N H : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ ∀ s : World n ι, ‖s.1.1.1‖ ≤ K →
      particles d s ≤ N → energy d s ≤ H → ‖s.2‖ ≤ C * ‖s.1.1.2‖ + D := by
  obtain ⟨B,hB,h⟩ := bounded_links_matter (n := n) d K (Real.sqrt (N/d.weight))
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : Links n) K).exists_bound_of_continuousOn
    (wilson_smooth (k := 1)).continuous.continuousOn
  refine ⟨4*B,2*(H+M)+6*B+1,by positivity,?_⟩
  intro s hu hn he
  have hw : |wilson s.1.1.1| ≤ M := hm _ (mem_closedBall_zero_iff.mpr hu)
  have hx := (abs_le.mp (h s hu (spinor_bound d s hn))).1
  unfold energy vEnergy bosonic bare at he
  linarith only [he,(abs_le.mp hw).1,hx,momenta_flux s,sq_nonneg ‖flux s.1.2.1‖,
    quartic_nonneg d.c s.1.1.2,spatial_nonneg s.1.1.1 s.1.1.2,sq_nonneg (‖s.2‖ - 1)]

end SeedCore.V5.GrowthU
