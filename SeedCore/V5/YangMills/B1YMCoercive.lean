import SeedCore.V5.YangMills.B1YMBounds

set_option autoImplicit false
set_option maxHeartbeats 400000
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

/-! Dla dodatniego współczynnika kwartowego wspólny poziom energii
i liczby fermionowej jest ograniczony niezależnie od czasu. Oszacowanie
nie jest używane w dowodzie istnienia dla lam = 0. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem quartic_control (c : Couplings) (Φ : Scalar n) :
    c.lam * (‖Φ‖ ^ 2 - 2 * c.v ^ 2 - 1) ≤ quartic c Φ := by
  obtain ⟨x, _,hx⟩ := Finset.exists_max_image (Finset.univ : Finset (Sites n)) (fun y => ‖Φ y‖)
    Finset.univ_nonempty
  have he : ‖Φ‖ = ‖Φ x‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y => hx y (Finset.mem_univ _))
      (norm_le_pi_norm _ _)
  have hl : c.lam * (trPair (Φ x).val (Φ x).val - c.v ^ 2)^2 ≤ quartic c Φ := by
    unfold quartic
    exact Finset.single_le_sum (fun y _ => mul_nonneg c.lam_nonneg (sq_nonneg _)) (Finset.mem_univ x)
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ c.lam_nonneg) hl
  rw [trPair_color]
  linarith [sq_nonneg (‖Φ x‖ ^ 2 / 2 - c.v ^ 2 - 1)]

theorem bounded_energy_level (c : Couplings) (hc : 0 < c.lam) (N H : ℝ) :
    ∃ R : ℝ, ∀ s : Phase n, Physical s → number s.1.2.2 = N →
      hamiltonian c s = H → ‖s‖ ≤ R := by
  let L := Real.sqrt N
  obtain ⟨B,_,hb⟩ := matter_lower (n := n) c L
  obtain ⟨A,D,hA,hp⟩ := momentum_growth (n := n) c L H
  let b := 2 * B / c.lam
  let C := (H + 3*B) / c.lam + 2*c.v^2 + 1
  let R := C + ((b+1)/2)^2
  refine ⟨max (max 2 (max R L)) (A*R+D),?_⟩
  intro s hu hn he
  have hψ : ‖s.1.2.2‖ ≤ L :=
    (number_bound _).trans_eq (congrArg Real.sqrt hn)
  have hu' := links_bound hu.unitary
  have hφ : ‖s.1.2.1‖ ≤ R := by
    have hm := hb s.1 hu' hψ
    have hq := quartic_control c s.1.2.1
    have hk : 0 ≤ kinetic s.2 := div_nonneg (metric_nonneg _) (by norm_num)
    have hw := wilson_nonneg hu.unitary
    have hs := spatial_nonneg s.1.1 s.1.2.1
    have h₁ : c.lam * (‖s.1.2.1‖ ^ 2 - 2*c.v^2 - 1) ≤ H + B * (2*‖s.1.2.1‖ + 3) := by
      unfold hamiltonian potential bosonic at he
      linarith
    have h₂ : ‖s.1.2.1‖ ^ 2 ≤ C + b * ‖s.1.2.1‖ := by
      unfold C b
      field_simp
      linarith
    unfold R
    linarith [sq_nonneg (‖s.1.2.1‖ - (b+1)/2)]
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le_max (max_le_max hu' (max_le_max hφ hψ))
    ((hp _ hu hψ he).trans (add_le_add (mul_le_mul_of_nonneg_left hφ hA) le_rfl))

theorem Evolves.uniform_bound {c : Couplings} (hc : 0 < c.lam)
    {z : ℝ → Phase n} (hd : Evolves c z) (hu : Physical (z 0)) :
    ∃ R : ℝ, ∀ t, ‖z t‖ ≤ R := by
  obtain ⟨R,hR⟩ := bounded_energy_level (n := n) c hc
    (SeedCore.V5.B1YM.number (z 0).1.2.2) (hamiltonian c (z 0))
  exact ⟨R, fun t => hR _ (hd.physical hu t) (hd.number t 0) (hd.energy t 0)⟩

end SeedCore.V5.B1YM
