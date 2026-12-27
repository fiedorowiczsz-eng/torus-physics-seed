import SeedCore.V5.Optics.B5CFLYee
import SeedCore.V5.Optics.B5CFLNorm

/-!
Mody zerowe na torusie. Jednostajnie ograniczona energia pól nie gwarantuje
ograniczoności potencjału. Nawet przy spełnionym prawie Gaussa istnieje
niezerowe bezwirowe pole E wywołujące liniowy dryf potencjału.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open Filter
open scoped RealInnerProductSpace

namespace Medium

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

theorem K_range_gauss (A : LinkArray n) (x : Sites n) : opticalGauss M.ne (M.K A) x = 0 := by
  have he : (fun a y => M.ne a y * M.K A a y) = opticalCurlB M.np A := by
    funext a y
    rw [M.K_apply, mul_inv_cancel_left₀ (M.edge_pos a y).ne']
  rw [opticalGauss, he]
  exact divergence_opticalCurlB_zero M.np M.face_symm A x

theorem gauss_sub (Q P : LinkArray n) (x : Sites n) :
    opticalGauss M.ne (Q - P) x = opticalGauss M.ne Q x - opticalGauss M.ne P x := by
  unfold opticalGauss divergence diff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- Rozkład na składową w jądrze i składową w obrazie K, ortogonalne dla masy. -/
theorem split_kernel (Q : LinkArray n) :
    ∃ P A : LinkArray n, Q = P + M.K A ∧ M.K P = 0 ∧
      ⟪M.weight P, M.weight (M.K A)⟫ = 0 := by
  let A := M.coeff.symm (fun i => M.coeff Q i / M.eigenvalue i)
  let P := Q - M.K A
  have hP : M.K P = 0 := by
    apply M.coeff.injective
    funext i
    rw [coeff_K, map_zero, Pi.zero_apply]
    by_cases hz : M.eigenvalue i = 0
    · rw [hz, zero_mul]
    · have hA : M.coeff A i = M.coeff Q i / M.eigenvalue i := by
        unfold A
        rw [LinearEquiv.apply_symm_apply]
      rw [show P = Q - M.K A from rfl, map_sub, Pi.sub_apply, coeff_K,
        hA, mul_div_cancel₀ _ hz, sub_self, mul_zero]
  refine ⟨P, A, (sub_add_cancel _ _).symm, hP, ?_⟩
  rw [← weighted_symmetric, hP, map_zero, inner_zero_left]

/-- Konstrukcja harmonicznego pola dla dowolnych dodatnich wag. Pole
Q = 1/ne ma stały strumień elektryczny. Jego składowa w jądrze nie może
zniknąć, bo Q ma niezerowy iloczyn ważony z polem stałym. -/
theorem harmonic_exists :
    ∃ P : LinkArray n, P ≠ 0 ∧ M.K P = 0 ∧ ∀ x, opticalGauss M.ne P x = 0 := by
  let Q : LinkArray n := fun a x => (M.ne a x)⁻¹
  let C : LinkArray n := fun _ _ => 1
  have hC : M.K C = 0 := by
    rw [K_zero_iff]
    simp [C, flux]
  have hq : 0 < ⟪M.weight Q, M.weight C⟫ := by
    rw [weight_inner]
    exact Finset.sum_pos (fun a _ => Finset.sum_pos (fun x _ =>
      mul_pos (mul_pos (M.edge_pos a x) (inv_pos.mpr (M.edge_pos a x))) zero_lt_one)
      Finset.univ_nonempty) Finset.univ_nonempty
  have hg (x : Sites n) : opticalGauss M.ne Q x = 0 := by
    have hc : (fun a y => M.ne a y * Q a y) = C :=
      funext fun a => funext fun y => mul_inv_cancel₀ (M.edge_pos a y).ne'
    rw [opticalGauss, hc]
    simp [C, divergence, diff]
  obtain ⟨P, A, hs, hp, _⟩ := M.split_kernel Q
  refine ⟨P, ?_, hp, fun x => ?_⟩
  · intro hz
    rw [hs, hz, zero_add, weighted_symmetric, hC, map_zero, inner_zero_right] at hq
    exact (lt_irrefl _) hq
  · rw [show P = Q - M.K A by rw [hs, add_sub_cancel_right], gauss_sub, hg, K_range_gauss,
      sub_zero]

theorem kernel_drift (dt : ℝ) {A E : LinkArray n} (ha : M.K A = 0) (he : M.K E = 0) (k : ℕ) :
    (opticalYeeStep dt M.ne M.np)^[k] (A, E) = (A - ((k : ℝ) * dt) • E, E) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_eq]
    simp only [map_sub, map_smul, ha, he, smul_zero, sub_zero, add_zero]
    apply Prod.ext
    · funext a x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
      ring
    · rfl

theorem drift_energy (dt : ℝ) {A E : LinkArray n} (ha : M.K A = 0) (he : M.K E = 0) (k : ℕ) :
    let sk := (opticalYeeStep dt M.ne M.np)^[k] (A, E)
    opticalEnergy M.ne M.np sk.1 sk.2 = M.mass E / 2 ∧
      sk.2 = E ∧ ∀ a b x, flux sk.1 a b x = 0 := by
  dsimp only
  rw [M.kernel_drift dt ha he]
  have hk : M.K (A - ((k : ℝ) * dt) • E) = 0 := by rw [map_sub, map_smul, ha, he]; simp
  refine ⟨?_, rfl, (M.K_zero_iff _).mp hk⟩
  rw [energy_eq, stiffness_eq, hk, map_zero, inner_zero_left, add_zero]

theorem drift_L2 (dt : ℝ) {P : LinkArray n} (hp : M.K P = 0) (k : ℕ) :
    linkL2 ((opticalYeeStep dt M.ne M.np)^[k] (0, P)).1 =
      (k : ℝ) * (|dt| * linkL2 P) := by
  rw [M.kernel_drift dt (map_zero M.K) hp]
  change linkL2 (0 - ((k : ℝ) * dt) • P) = _
  rw [zero_sub, ← neg_smul, linkL2_smul, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
    mul_assoc]

theorem drift_escape {dt : ℝ} (hd : dt ≠ 0) {P : LinkArray n} (hn : P ≠ 0)
    (hp : M.K P = 0) :
    Tendsto (fun k : ℕ => stateL2 ((opticalYeeStep dt M.ne M.np)^[k] (0, P))) atTop atTop := by
  have hs : 0 < |dt| * linkL2 P := mul_pos (abs_pos.mpr hd) (linkL2_pos hn)
  refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ) * (|dt| * linkL2 P))
    (fun k => ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const hs)
  rw [← M.drift_L2 dt hp k]
  exact first_le_stateL2 _

/-- Kontrprzykład dla stabilności surowej pary (A,E) nawet w sektorze Gaussa. -/
theorem full_gauss_bounded_iff (dt : ℝ) :
    (∀ s : State n, (∀ x, opticalGauss M.ne s.2 x = 0) →
      ∃ C : ℝ, ∀ k : ℕ, stateL2 ((opticalYeeStep dt M.ne M.np)^[k] s) ≤ C) ↔ dt = 0 := by
  constructor
  · intro hb
    by_contra hd
    obtain ⟨P, hn, hp, hg⟩ := M.harmonic_exists
    obtain ⟨C, hC⟩ := hb (0, P) hg
    obtain ⟨k, hk⟩ := ((M.drift_escape hd hn hp).eventually (eventually_gt_atTop C)).exists
    exact (not_lt.mpr (hC k)) hk
  · rintro rfl s _
    have hi : opticalYeeStep 0 M.ne M.np = id := by
      funext v
      rw [step_eq]
      simp
    exact ⟨stateL2 s, fun k => by rw [hi, Function.iterate_id]; exact le_rfl⟩

end Medium
end SeedCore.V5.B5CFL
