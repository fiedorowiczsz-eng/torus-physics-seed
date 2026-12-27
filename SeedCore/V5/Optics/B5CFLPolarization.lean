import SeedCore.V5.Optics.B5CFLBoundary
import SeedCore.V5.Optics.B5CFLMultiplicity

/-!
Dwie polaryzacje poprzeczne w narożniku. W jednorodnym materiale na
parzystym torusie pełny krok na progu ma dokładnie dwa bloki przy −1.
Liczba −1 jest wtedy pierwiastkiem czterokrotnym pełnego wielomianu.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_SharpCFLAndFermatRay
open Module.End

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem alternating_before {P : LinkArray n} (ha : ∀ a b x, P a (after b x) = -P a x)
    (a b : Fin 3) (x : Sites n) : P a (before b x) = -P a x := by
  have h := ha a b (before b x)
  rw [show after b (before b x) = x from (translation (n := n) b).apply_symm_apply x] at h
  linarith

theorem transverse_iff {P : LinkArray n} (ha : ∀ a b x, P a (after b x) = -P a x)
    (x : Sites n) : divergence P x = 0 ↔ (∑ a, P a x) = 0 := by
  unfold divergence diff
  simp_rw [alternating_before ha]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

/-- Charakterystyka wszystkich modów saturujących próg jednorodny.
Nie wymaga wyboru wektora szachownicowego ani początkowej parzystości. -/
theorem corner_K_iff {e p : ℝ} (he : 0 < e) (hp : 0 < p) (P : LinkArray n) :
    (homogeneous n e p he hp).K P = (12 / (e * p)) • P ↔
      (∀ a b x, P a (after b x) = -P a x) ∧ (∀ x, (∑ a, P a x) = 0) := by
  let M := homogeneous n e p he hp
  constructor
  · intro h
    have hg := M.gap_identity e p P
    have h1 : M.electricSlack e P = 0 := by simp [M, Medium.electricSlack, homogeneous]
    have h2 : M.magneticSlack p P = 0 := by simp [M, Medium.magneticSlack, homogeneous]
    rw [M.stiffness_of_eigen h, ← mul_assoc (e * p) (12 / (e * p)),
      mul_div_cancel₀ _ (mul_pos he hp).ne', sub_self, h1, h2, mul_zero, zero_add, zero_add] at hg
    obtain ⟨ha, hd⟩ := (corner_zero_iff P).mp ((mul_eq_zero.mp hg.symm).resolve_left he.ne')
    exact ⟨ha, fun x => (transverse_iff ha x).mp (hd x)⟩
  · rintro ⟨ha, ht⟩
    funext a x
    change e⁻¹ * opticalCurlB (fun _ _ _ => p) P a x = 12 / (e * p) * P a x
    have hf (b : Fin 3) (y : Sites n) : flux P a b y = 2 * (P a y - P b y) := by
      rw [flux, ha, ha]
      ring
    have hcurl : opticalCurlB (fun _ _ _ => p) P a x =
        ∑ b, (4 / p) * (P a x - P b x) := by
      unfold opticalCurlB
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hf, hf, alternating_before ha, alternating_before ha]
      ring
    rw [hcurl, ← Finset.mul_sum, Finset.sum_sub_distrib, ht, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [he.ne', hp.ne']
    ring

theorem checkerSign_shift (hEven : ∀ a, Even (n a)) (b : Fin 3) (x : Sites n) :
    checkerSign (after b x) = -checkerSign x := by
  have h := (corner_K_iff (n := n) (e := 1) (p := 1) zero_lt_one zero_lt_one checkerField).mp
    (checker_K zero_lt_one zero_lt_one hEven)
  simpa only [checkerField, ite_true] using h.1 0 b x

/-- Współczynniki pola naprzemiennego wyznacza jeden węzeł. -/
theorem alternating_shape (hEven : ∀ a, Even (n a)) {P : LinkArray n}
    (ha : ∀ a b x, P a (after b x) = -P a x) (a : Fin 3) (x : Sites n) :
    P a x = checkerSign x * P a 0 := by
  let f : ScalarField n := fun y => checkerSign y * P a y
  have hf : electro f = 0 := by
    funext b y
    simp [electro, f, ha, checkerSign_shift hEven]
  have hx := no_slope f hf x
  have h0 : checkerSign (0 : Sites n) = 1 := by simp [checkerSign]
  have hs : checkerSign x * checkerSign x = 1 := by
    unfold checkerSign
    rw [← mul_pow]
    norm_num
  change checkerSign x * P a x = checkerSign (0 : Sites n) * P a 0 at hx
  rw [h0, one_mul] at hx
  rw [← hx, ← mul_assoc, hs, one_mul]

def polarized (u : ℝ × ℝ) : LinkArray n :=
  fun a x => checkerSign x * ![u.1, u.2, -u.1 - u.2] a

theorem polarized_origin (u : ℝ × ℝ) :
    (polarized (n := n) u 0 0, polarized (n := n) u 1 0) = u := by
  simp [polarized, checkerSign]

theorem corner_polarization (hEven : ∀ a, Even (n a)) {e p : ℝ}
    (he : 0 < e) (hp : 0 < p) (P : LinkArray n) :
    (homogeneous n e p he hp).K P = (12 / (e * p)) • P ↔
      P = polarized (P 0 0, P 1 0) := by
  rw [corner_K_iff he hp]
  constructor
  · rintro ⟨ha, ht⟩
    have hz := ht 0
    rw [Fin.sum_univ_three] at hz
    have h2 : P 2 0 = -P 0 0 - P 1 0 := by linarith
    funext a x
    rw [alternating_shape hEven ha]
    fin_cases a <;> simp [polarized, h2]
  · intro h
    constructor
    · intro a b x
      rw [h]
      simp [polarized, checkerSign_shift hEven]
    · intro x
      rw [h, Fin.sum_univ_three]
      simp [polarized]
      ring

theorem corner_negative_iff (hEven : ∀ a, Even (n a))
    {dt e p : ℝ} (he : 0 < e) (hp : 0 < p) (hc : 3 * dt ^ 2 = e * p) (s : State n) :
    s ∈ eigenspace ((homogeneous n e p he hp).yee dt) (-1) ↔
      s.1 = 0 ∧ s.2 = polarized (s.2 0 0, s.2 1 0) := by
  let M := homogeneous n e p he hp
  have h := corner_critical he hp hc
  have hd := (critical_nonzero h).1
  have hμ : 4 / dt ^ 2 = 12 / (e * p) :=
    (div_eq_iff (pow_ne_zero 2 hd)).mpr (h.symm.trans (mul_comm _ _))
  rw [M.negative_eigenspace_iff hd, mem_eigenspace_iff, M.normalizedK_weight,
    ← map_smul M.weight, M.weight.injective.eq_iff, hμ, corner_polarization hEven he hp]

/-- Izomorfizm przestrzeni własnej −1 z parą rzeczywistych amplitud. -/
def cornerAmplitudes (hEven : ∀ a, Even (n a))
    {dt e p : ℝ} (he : 0 < e) (hp : 0 < p) (hc : 3 * dt ^ 2 = e * p) :
    eigenspace ((homogeneous n e p he hp).yee dt) (-1) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun s := (s.val.2 0 0, s.val.2 1 0)
  invFun u := ⟨(0, polarized u), (corner_negative_iff hEven he hp hc _).mpr
    ⟨rfl, (congrArg (polarized (n := n)) (polarized_origin (n := n) u)).symm⟩⟩
  left_inv s := by
    obtain ⟨ha, hb⟩ := (corner_negative_iff hEven he hp hc _).mp s.property
    exact Subtype.ext (Prod.ext ha.symm hb.symm)
  right_inv u := polarized_origin (n := n) u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem homogeneous_multiplicities (hEven : ∀ a, Even (n a))
    {dt e p : ℝ} (he : 0 < e) (hp : 0 < p) (hc : 3 * dt ^ 2 = e * p) :
    let M := homogeneous n e p he hp
    Module.finrank ℝ (eigenspace (M.yee dt) (-1)) = 2 ∧
      (M.yee dt).charpoly.rootMultiplicity (-1) = 4 ∧
      Finset.card {i : ModeIndex n | dt ^ 2 * M.eigenvalue i = 4} = 2 := by
  intro M
  have hd := (critical_nonzero (corner_critical he hp hc)).1
  have hg : Module.finrank ℝ (eigenspace (M.yee dt) (-1)) = 2 := by
    rw [(cornerAmplitudes hEven he hp hc).finrank_eq, Module.finrank_prod]
    simp
  exact ⟨hg, by rw [M.yee_negative_multiplicities hd, hg],
    (M.yee_neg_geometric hd).symm.trans hg⟩

end SeedCore.V5.B5CFL
