import SeedCore.V5.Yukawa.B2Scalar

/-! Independent checks of scalar resonance and a sharp nonzero axial gap. -/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B2

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
namespace Checks

def north : SeedPair := (1,0)
theorem north_unit : normSq north = 1 := by simp [north,normSq]

theorem real_masses (A : LinkArray n) (P D : DiracField n) :
    scalarYukawaH 5 1 2 (embed north 3 A) (fun _ => blochHiggs north) (join north P D) =
      join north (diracWilsonH 7 1 (-3) A P) (diracWilsonH 3 1 3 A D) := by
  rw [scalarYukawaH_join north_unit]
  norm_num

theorem scalar_resonance_all_grids (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    ∃ Ψ : DoubletField n, Ψ ≠ 0 ∧
      scalarYukawaH 5 1 5 (embed north 3 0) (fun _ => blochHiggs north) Ψ = 0 ∧
      jrDiracH 5 1 5 (embed north 3 0) (fun _ => blochHiggs north) Ψ ≠ 0 :=
  scalar_not_axial north_unit (by norm_num) 1 3 n

theorem negative_axial_saturation (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    ∃ Ψ : DoubletField n, Ψ ≠ 0 ∧
      mixed 5 1 5 (-2) (embed north 3 0) (fun _ => blochHiggs north) Ψ = (2:ℂ) • Ψ := by
  simpa using sharp_gap north_unit 5 1 (-2) 3 n

theorem no_intermediate_energy (A : LinkArray n) (Ψ : DoubletField n)
    (h : mixed 5 1 5 (-2) (embed north 3 A) (fun _ => blochHiggs north) Ψ = Ψ) :
    Ψ = 0 := by
  by_contra hn
  have he := mixed_gap north_unit 5 1 5 (-2) 3 1 A hn (by simpa using h)
  norm_num at he

theorem pure_scalar_wrong_when_axial (hu : normSq u = 1) (m g a r q : ℝ)
    (ha : a ≠ 0) (A : LinkArray n) (Ψ : DoubletField n) (hn : Ψ ≠ 0) :
    mixed m r g a (embed u q A) (fun _ => blochHiggs u) Ψ ≠
      scalarYukawaH m r g (embed u q A) (fun _ => blochHiggs u) Ψ := by
  intro h
  have hh : jrDiracH m r a (embed u q A) (fun _ => blochHiggs u) Ψ =
      jrDiracH m r 0 (embed u q A) (fun _ => blochHiggs u) Ψ := by
    exact sub_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))
  have hk := jrDiracH_norm_identity hu m r a q A Ψ
  dsimp only at hk
  rw [hh] at hk
  exact (ne_of_gt (mul_pos (sq_pos_of_ne_zero ha) (jrTotalNorm_pos hn)))
    (add_left_cancel (hk.symm.trans (add_zero _).symm))

end Checks
end SeedCore.V5.B2
