import SeedCore.V5.LiePotential.LieAHamilton
import SeedCore.V5.YangMills.B1YMBounds

/-!
# Globalność na całej liniowej przestrzeni fazowej

Kontrolujemy parę (A, Φ) jednocześnie. Zwartość obrazu U służy wyłącznie
do oszacowania energii JR. Żadne ograniczenie amplitudy A, strumienia ani
rangi d exp nie występuje w danych początkowych.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {c : Couplings} {q t η : ℝ} {z : ℝ → Space n}

theorem scaled_energy_rate (hd : HasDerivAt z (η • vector c q (z t)) t) :
    HasDerivAt (fun a => energy c q (z a)) 0 t := by
  refine (energy_rate c q hd).congr_deriv ?_
  rw [symp_smul, symp_self, mul_zero]

theorem scaled_number_rate (hd : HasDerivAt z (η • vector c q (z t)) t) :
    HasDerivAt (fun a => number (z a).1.2) 0 t := by
  have hw := ((derivative_prod_iff _ _ _).mp hd).1
  have hψ := ((derivative_prod_iff _ _ _).mp hw).2
  exact fermion_number_rate c (links q (z t).1.1.1) (z t).1.1.2 hψ

theorem scaled_position_rate (hd : HasDerivAt z (η • vector c q (z t)) t) :
    HasDerivAt (fun a => (z a).1.1) (η • (z t).2) t :=
  ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hd).1).1

theorem Dynamics.energy_eq (hd : Dynamics c q z) (u v : ℝ) :
    energy c q (z u) = energy c q (z v) :=
  fixed_on_line (f := fun t => energy c q (z t))
    (fun t => scaled_energy_rate (η := 1) (by rw [one_smul]; exact hd t)) u v

theorem Dynamics.number_eq (hd : Dynamics c q z) (u v : ℝ) :
    number (z u).1.2 = number (z v).1.2 :=
  fixed_on_line (f := fun t => number (z t).1.2)
    (fun t => scaled_number_rate (c := c) (q := q) (z := z) (η := 1)
      (by rw [one_smul]; exact hd t)) u v

omit [∀ a, NeZero (n a)] in
/-- Norma fizyczna dubletu, różna od pomocniczej normy maksimum na iloczynie. -/
def spinNorm (ψ : DoubletField n) : ℝ := Real.sqrt (number ψ)

omit [∀ a, NeZero (n a)] in
theorem spinNorm_sq (ψ : DoubletField n) : spinNorm ψ ^ 2 = number ψ :=
  Real.sq_sqrt (number_nonneg ψ)

theorem Dynamics.norm_eq (hd : Dynamics c q z) (u v : ℝ) :
    spinNorm (z u).1.2 = spinNorm (z v).1.2 := congrArg Real.sqrt (hd.number_eq u v)

/-- Energia i norma ograniczają pęd co najwyżej afinicznie względem
położeń. Dopuszczamy także λ = 0 i dowolną stałą Yukawy. -/
theorem affine_growth (c : Couplings) (q R H : ℝ) :
    ∃ B D : ℝ, 0 ≤ B ∧ ∀ s : Space n, ‖s.1.2‖ ≤ R → energy c q s = H →
      ‖s.2‖ ≤ B * ‖s.1.1‖ + D := by
  obtain ⟨M,hM,hm⟩ := matter_lower (n := n) c R
  refine ⟨4*M, 2*H + 6*M + 1, by positivity, ?_⟩
  intro s hψ he
  have hl := hm (bundled q s.1) (links_bound
    (fun a x => adjoint_unitary (links_su2 q s.1.1.1 a x))) hψ
  change -(M * (2 * ‖s.1.1.2‖ + 3)) ≤ matter c (bundled q s.1) at hl
  have hs : 0 ≤ spatial (bundled q s.1).1 (bundled q s.1).2.1 :=
    spatial_nonneg _ _
  have hv := quartic_nonneg c (bundled q s.1).2.1
  have hφ := mul_le_mul_of_nonneg_left (norm_snd_le s.1.1) hM
  unfold energy potentialEnergy couplingEnergy at he
  linarith [kinetic_bound s.2, magEnergy_nonneg s.1.1.1, sq_nonneg (‖s.2‖ - 1)]

theorem window_bound (c : Couplings) (q : ℝ) (s₀ : Space n) (T : ℝ) (hT : 0 < T) :
    ∃ R : ℝ, ∀ (s : ℝ → Space n) (μ : ℝ → ℝ), s 0 = s₀ → (∀ t, |μ t| ≤ 1) →
      (∀ t ∈ Icc (-T) T, HasDerivAt s (μ t • vector c q (s t)) t) →
      ∀ t ∈ Icc (-T) T, ‖s t‖ ≤ R := by
  let L := spinNorm s₀.1.2
  obtain ⟨B,D,hB,hp⟩ := affine_growth (n := n) c q L (energy c q s₀)
  obtain ⟨G,hG⟩ := gronwall_window ‖s₀.1.1‖ B D T
  refine ⟨max (max G L) (B*G+D), ?_⟩
  intro s μ h0 hμ hd
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  have hψ (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(s t).1.2‖ ≤ L := by
    have hh := fixed_on_interval (f := fun u => number (s u).1.2)
      (fun u hv => scaled_number_rate (hd u hv)) ht hm
    rw [h0] at hh
    exact (number_bound _).trans_eq (congrArg Real.sqrt hh)
  have he (t : ℝ) (ht : t ∈ Icc (-T) T) : energy c q (s t) = energy c q s₀ := by
    rw [← h0]
    exact fixed_on_interval (f := fun u => energy c q (s u))
      (fun u hv => scaled_energy_rate (hd u hv)) ht hm
  have hP (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(s t).2‖ ≤ B*‖(s t).1.1‖+D :=
    hp _ (hψ t ht) (he t ht)
  have hQ (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖μ t • (s t).2‖ ≤ B*‖(s t).1.1‖+D := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hμ t)).trans (hP t ht)
  intro t ht
  have hg := symmetric_growth (f := fun u => (s u).1.1) (d := fun u => μ u • (s u).2)
    (fun u hv => scaled_position_rate (hd u hv)) hQ t ht
  rw [h0] at hg
  have hq := hg.trans (hG t ht)
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le_max (max_le_max hq (hψ t ht))
    ((hP t ht).trans (add_le_add (mul_le_mul_of_nonneg_left hq hB) le_rfl))

theorem global_unique (c : Couplings) (q : ℝ) (s₀ : Space n) :
    ∃! z : ℝ → Space n, z 0 = s₀ ∧ Dynamics c q z :=
  global_by_bound (vector_smooth c q) s₀ (window_bound c q s₀)

theorem Dynamics.shift (hd : Dynamics c q z) (u : ℝ) :
    Dynamics c q (fun t => z (t + u)) := fun t =>
  ((hd (t+u)).scomp t ((hasDerivAt_id' t).add_const u)).congr_deriv (one_smul ℝ _)

theorem global_unique_at (c : Couplings) (q t₀ : ℝ) (s₀ : Space n) :
    ∃! z : ℝ → Space n, z t₀ = s₀ ∧ Dynamics c q z := by
  obtain ⟨z,⟨hz,hd⟩,he⟩ := global_unique c q s₀
  refine ⟨fun t => z (t + -t₀), ⟨by simpa only [add_neg_cancel] using hz, hd.shift _⟩, ?_⟩
  rintro y ⟨hy,hdy⟩
  have hh := he (fun t => y (t+t₀)) ⟨by simpa only [zero_add] using hy,hdy.shift _⟩
  funext t
  simpa only [neg_add_cancel_right] using congrFun hh (t + -t₀)

/-- Jedyność już dla samych równań Hamiltona, bez zakładania praw zachowania. -/
theorem global_hamilton (c : Couplings) (q t₀ : ℝ) (s₀ : Space n) :
    ∃! z : ℝ → Space n, z t₀ = s₀ ∧ HamiltonTrajectory c q z := by
  simp only [hamiltonTrajectory_iff]
  exact global_unique_at c q t₀ s₀

end SeedCore.V5.LieA
