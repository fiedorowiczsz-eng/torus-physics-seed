import SeedCore.V5.Optics.B5CFLModes
import SeedCore.V5.Optics.B5CFLNorm

/-!
Geometria brzegu. Równość w oszacowaniu przez minima materiałowe wymusza
zmianę znaku przy każdym przesunięciu, a więc parzystość każdego boku.
Dla współczynników stałych warunek ten jest również wystarczający.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_CFLInstabilityAndNonlinearFermat

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Defekt w nierówności Hodge'a względem narożnika strefy Brillouina. -/
def cornerDefect (P : LinkArray n) : ℝ :=
  (∑ a, ∑ b, ∑ x, (P a (after b x) + P a x) ^ 2) + ∑ x, divergence P x ^ 2

def unitCurlSq (P : LinkArray n) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ x, flux P a b x ^ 2

theorem corner_identity (P : LinkArray n) :
    unitCurlSq P + cornerDefect P = 12 * linkL2 P ^ 2 := by
  have pair (a b : Fin 3) :
      (∑ x, (P a (after b x) - P a x) ^ 2) + (∑ x, (P a (after b x) + P a x) ^ 2) =
        4 * ∑ x, P a x ^ 2 := by
    have shift : (∑ x, P a (after b x) ^ 2) = ∑ x, P a x ^ 2 :=
      Equiv.sum_comp (translation (n := n) b) (fun x => P a x ^ 2)
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ x, (2 * P a (after b x) ^ 2 + 2 * P a x ^ 2) :=
        Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, shift]
        ring
  have hsum : (∑ a, ∑ b, ∑ x, (P a (after b x) - P a x) ^ 2) +
      (∑ a, ∑ b, ∑ x, (P a (after b x) + P a x) ^ 2) = 12 * linkL2 P ^ 2 := by
    rw [linkL2_sq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    simp_rw [pair]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  unfold unitCurlSq cornerDefect
  linarith only [flux_sq_add_div_sq_eq_diff_sq P, hsum]

theorem corner_nonneg (P : LinkArray n) : 0 ≤ cornerDefect P :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem corner_zero_iff (P : LinkArray n) :
    cornerDefect P = 0 ↔
      (∀ a b x, P a (after b x) = -P a x) ∧ (∀ x, divergence P x = 0) := by
  constructor
  · intro h
    let f := fun a b x => (P a (after b x) + P a x) ^ 2
    have hn (a b : Fin 3) (x : Sites n) : 0 ≤ f a b x := sq_nonneg _
    have hs : 0 ≤ ∑ a, ∑ b, ∑ x, f a b x :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun x _ => hn a b x
    have hd : 0 ≤ ∑ x, divergence P x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change (∑ a, ∑ b, ∑ x, f a b x) + (∑ x, divergence P x ^ 2) = 0 at h
    constructor
    · intro a b x
      have ha := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun y _ => hn i j y).mp
          (by linarith) a (Finset.mem_univ _)
      have hb := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Finset.sum_nonneg fun y _ => hn a j y).mp ha b (Finset.mem_univ _)
      have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hn a b y).mp hb x (Finset.mem_univ _)
      exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hx)
    · intro x
      have hz : (∑ y, divergence P y ^ 2) = 0 := by linarith
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun y _ => sq_nonneg (divergence P y)).mp hz x (Finset.mem_univ _))
  · rintro ⟨ha, hd⟩
    simp [cornerDefect, ha, hd]

open Fin.NatCast in
theorem alternating_requires_even {P : LinkArray n} (hp : P ≠ 0)
    (ha : ∀ a b x, P a (after b x) = -P a x) (b : Fin 3) : Even (n b) := by
  obtain ⟨a, x, hx⟩ : ∃ a x, P a x ≠ 0 := by
    by_contra! h
    exact hp (funext fun i => funext fun y => h i y)
  let shift (k : ℕ) : Sites n := Function.update x b (x b + (k : Fin (n b)))
  have he (k : ℕ) : P a (shift k) = (-1 : ℝ) ^ k * P a x := by
    induction k with
    | zero => simp [shift]
    | succ k ih =>
      have hnext : shift (k+1) = after b (shift k) := by
        simp only [shift, after, Function.update_self, Function.update_idem,
          Nat.cast_add, Nat.cast_one, add_assoc]
      rw [hnext, ha, ih, pow_succ]
      ring
  have hcycle : shift (n b) = x := by simp [shift]
  have hret := he (n b)
  rw [hcycle] at hret
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp
  exact mul_right_cancel₀ hx (by rw [one_mul]; exact hret.symm)

namespace Medium

variable (M : Medium n)

def electricSlack (e : ℝ) (P : LinkArray n) : ℝ :=
  ∑ a, ∑ x, (M.ne a x - e) * P a x ^ 2

def magneticSlack (p : ℝ) (P : LinkArray n) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ x,
    (M.np a b x - p) * flux P a b x ^ 2 / M.np a b x

omit [∀ a, NeZero (n a)] in
theorem electricSlack_nonneg {e : ℝ} (he : ∀ a x, e ≤ M.ne a x) (P : LinkArray n) :
    0 ≤ M.electricSlack e P :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (sub_nonneg.mpr (he a x)) (sq_nonneg _)

theorem magneticSlack_nonneg {p : ℝ} (hp : ∀ a b x, p ≤ M.np a b x) (P : LinkArray n) :
    0 ≤ M.magneticSlack p P :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun x _ => div_nonneg
      (mul_nonneg (sub_nonneg.mpr (hp a b x)) (sq_nonneg _)) (M.face_pos a b x).le)

theorem gap_identity (e p : ℝ) (P : LinkArray n) :
    12 * M.mass P - e * p * M.stiffness P =
      12 * M.electricSlack e P + e * (M.magneticSlack p P + cornerDefect P) := by
  have hm : M.mass P = M.electricSlack e P + e * linkL2 P ^ 2 := by
    rw [linkL2_sq, mass, electricSlack, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hs : unitCurlSq P = M.magneticSlack p P + p * M.stiffness P := by
    unfold unitCurlSq magneticSlack stiffness
    rw [mul_left_comm p, ← mul_add]
    apply congrArg ((1 / 2 : ℝ) * ·)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp [(M.face_pos a b x).ne']
    ring
  linear_combination 12 * hm + e * hs - e * corner_identity P

omit [∀ a, NeZero (n a)] in
theorem mass_mono {N : Medium n} (he : ∀ a x, M.ne a x ≤ N.ne a x) (P : LinkArray n) :
    M.mass P ≤ N.mass P :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (he a x) (sq_nonneg _)

theorem stiffness_antitone {N : Medium n} (hp : ∀ a b x, M.np a b x ≤ N.np a b x)
    (P : LinkArray n) : N.stiffness P ≤ M.stiffness P :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ =>
      div_le_div_of_nonneg_left (sq_nonneg _) (M.face_pos a b x) (hp a b x)) (by norm_num)

/-- Zwiększenie dowolnej z dodatnich wag nie zwiększa λmax. -/
theorem lambdaMax_antitone {N : Medium n} (he : ∀ a x, M.ne a x ≤ N.ne a x)
    (hp : ∀ a b x, M.np a b x ≤ N.np a b x) : N.lambdaMax ≤ M.lambdaMax := by
  apply (N.lambdaMax_le_iff _).mpr
  intro P
  exact (M.stiffness_antitone hp P).trans ((M.rayleigh_bound P).trans
    (mul_le_mul_of_nonneg_left (M.mass_mono he P) M.lambdaMax_nonneg))

theorem lambdaMax_le_cap {e p : ℝ} (he : 0 < e) (hp : 0 < p)
    (hem : ∀ a x, e ≤ M.ne a x) (hpm : ∀ a b x, p ≤ M.np a b x) :
    M.lambdaMax ≤ 12 / (e * p) :=
  (M.lambdaMax_le_iff _).mpr (optical_spectral_bound_of_ne_np_min he hp hem hpm)

/-- Równość w ograniczeniu przez minima zachodzi dokładnie wtedy, gdy wszystkie
trzy defekty znikają na wspólnym niezerowym polu. -/
theorem lambdaMax_eq_cap_iff {e p : ℝ} (he : 0 < e) (hp : 0 < p)
    (hem : ∀ a x, e ≤ M.ne a x) (hpm : ∀ a b x, p ≤ M.np a b x) :
    M.lambdaMax = 12 / (e * p) ↔
      ∃ P : LinkArray n, P ≠ 0 ∧ M.electricSlack e P = 0 ∧ M.magneticSlack p P = 0 ∧
        cornerDefect P = 0 := by
  constructor
  · intro h
    have hg := M.gap_identity e p M.topMode
    rw [topMode_mass, topMode_stiffness, h, mul_div_cancel₀ _ (mul_pos he hp).ne'] at hg
    have h1 := M.electricSlack_nonneg hem M.topMode
    have h2 := M.magneticSlack_nonneg hpm M.topMode
    have h3 := corner_nonneg M.topMode
    have hm : M.magneticSlack p M.topMode + cornerDefect M.topMode = 0 := by
      by_contra hx
      have ht := mul_pos he (lt_of_le_of_ne (add_nonneg h2 h3) (Ne.symm hx))
      linarith
    refine ⟨M.topMode, M.topMode_ne_zero, ?_, ?_, ?_⟩
    · rw [hm, mul_zero] at hg
      linarith
    · linarith
    · linarith
  · rintro ⟨P, hn, h1, h2, h3⟩
    refine le_antisymm (M.lambdaMax_le_cap he hp hem hpm) ?_
    have hg := M.gap_identity e p P
    rw [h1, h2, h3] at hg
    rw [div_le_iff₀ (mul_pos he hp)]
    apply le_of_mul_le_mul_right _ (M.mass_pos hn)
    linarith only [hg, mul_le_mul_of_nonneg_left (M.rayleigh_bound P) (mul_pos he hp).le]

theorem lt_cap_of_odd {e p : ℝ} (he : 0 < e) (hp : 0 < p)
    (hem : ∀ a x, e ≤ M.ne a x) (hpm : ∀ a b x, p ≤ M.np a b x)
    {b : Fin 3} (hb : Odd (n b)) : M.lambdaMax < 12 / (e * p) := by
  refine lt_of_le_of_ne (M.lambdaMax_le_cap he hp hem hpm) fun h => ?_
  obtain ⟨P, hP, _, _, h0⟩ := (M.lambdaMax_eq_cap_iff he hp hem hpm).mp h
  exact (Nat.not_even_iff_odd.mpr hb) (alternating_requires_even hP ((corner_zero_iff P).mp h0).1 b)

end Medium

def homogeneous (n : Fin 3 → ℕ) (e p : ℝ) (he : 0 < e) (hp : 0 < p) : Medium n where
  ne := fun _ _ => e
  np := fun _ _ _ => p
  edge_pos _ _ := he
  face_pos _ _ _ := hp
  face_symm _ _ _ := rfl

theorem checker_ne_zero (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    checkerField (n := n) ≠ 0 := by
  intro hz
  have h := congrFun (congrFun hz 0) (0 : Sites n)
  simp [checkerField, checkerSign] at h

theorem checker_K {e p : ℝ} (he : 0 < e) (hp : 0 < p) (hEven : ∀ a, Even (n a)) :
    (homogeneous n e p he hp).K checkerField = (12 / (e * p)) • checkerField := by
  funext a x
  exact checkerField_eigenmode hEven he hp a x

theorem homogeneous_top_iff (n : Fin 3 → ℕ) [∀ a, NeZero (n a)]
    {e p : ℝ} (he : 0 < e) (hp : 0 < p) :
    (homogeneous n e p he hp).lambdaMax = 12 / (e * p) ↔ ∀ a, Even (n a) := by
  let M := homogeneous n e p he hp
  have hem : ∀ a x, e ≤ M.ne a x := fun _ _ => le_rfl
  have hpm : ∀ a b x, p ≤ M.np a b x := fun _ _ _ => le_rfl
  constructor
  · intro h
    obtain ⟨P, hP, _, _, h0⟩ := (M.lambdaMax_eq_cap_iff he hp hem hpm).mp h
    exact alternating_requires_even hP ((corner_zero_iff P).mp h0).1
  · intro hEven
    obtain ⟨i, hi⟩ := M.eigenvalue_of_mode (checker_ne_zero n) (checker_K he hp hEven)
    exact le_antisymm (M.lambdaMax_le_cap he hp hem hpm) (hi ▸ M.eigenvalue_le_max i)

theorem Medium.lambdaMax_lower_even (M : Medium n) (hEven : ∀ a, Even (n a))
    {e p : ℝ} (he : 0 < e) (hp : 0 < p)
    (hem : ∀ a x, M.ne a x ≤ e) (hpm : ∀ a b x, M.np a b x ≤ p) :
    12 / (e * p) ≤ M.lambdaMax := by
  rw [← (homogeneous_top_iff n he hp).mpr hEven]
  exact M.lambdaMax_antitone (N := homogeneous n e p he hp) hem hpm

end SeedCore.V5.B5CFL
