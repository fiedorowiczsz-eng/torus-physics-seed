import SeedCore.V5.Zeeman.B7WilsonSimpleRows
import SeedCore.V5.Zeeman.B7WilsonTranslation

/-!
# B7.2. Prosty chiralny stan własny o niezerowym elemencie macierzowym

Cztery sektory translacji wyczerpują wszystkie pola na torusie 3 × 2 × 2.
Jednowymiarowość dotyczy pełnego hamiltonianu na polach 4-składnikowych,
bez ograniczania konkurencyjnych wektorów do jednego sektora β lub spinu.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

namespace SimpleExample

theorem symmetry_y : Symmetry 1 background := by
  intro b x
  rfl

theorem symmetry_z : Symmetry 2 background := by
  intro b x
  rfl

theorem twice_y (Ψ : DiracField box) : translate 1 (translate 1 Ψ) = Ψ := by
  funext x
  change Ψ (after 1 (after 1 x)) = Ψ x
  rw [← before_y (after 1 x), before_after]

theorem twice_z (Ψ : DiracField box) : translate 2 (translate 2 Ψ) = Ψ := by
  funext x
  change Ψ (after 2 (after 2 x)) = Ψ x
  rw [← before_z (after 2 x), before_after]

private theorem vanish_diff {a b : ℂ} (h : Complex.I * (a-b) = 0) : a = b :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left Complex.I_ne_zero)

private theorem row_solution {y z : ℂ} (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1)
    {l r p q : Triple} (h : Rows y z y l r p q) :
    (∀ i, l i = l 0 ∧ r i = l 0 ∧ p i = 0 ∧ q i = 0) ∧ (l 0 = 0 ∨ y = 1 ∧ z = 1) := by
  have ht : -y = 1 ∨ -y = -1 := by rcases hy with rfl | rfl <;> simp
  obtain ⟨hl, hp, hs⟩ := solve_block hy hz hy (rows_block h)
  obtain ⟨hq, hr, hd⟩ := solve_block hy hz ht (rows_block (rows_flip h))
  have hd0 : (p+q) 0 = 0 := by
    rcases hd with hd0 | ⟨ha, _, hb⟩
    · exact hd0
    · rw [ha] at hb
      norm_num at hb
  have he (i) : l i = r i := vanish_diff (hr i)
  have hf (i) : p i = q i := vanish_diff (hp i)
  constructor
  · intro i
    have hu := hl i
    have hv := (hq i).trans hd0
    simp only [Pi.add_apply] at hu hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (hu + he i - he 0) / 2
    · linear_combination (hu - he i - he 0) / 2
    · linear_combination (hv + hf i) / 2
    · linear_combination (hv - hf i) / 2
  · rcases hs with hs | ⟨hy',hz',_⟩
    · left
      rw [Pi.add_apply] at hs
      linear_combination (hs + he 0) / 2
    · exact Or.inr ⟨hy',hz'⟩

private theorem from_slice {Ψ : DiracField box} {y z c : ℂ} {b : DiracSpinor}
    (hy : Parity 1 y Ψ) (hz : Parity 2 z Ψ)
    (h0 : ∀ i, Ψ (site i 0 0) = c • b)
    (hs : c = 0 ∨ y = 1 ∧ z = 1) : ∀ x, Ψ x = c • b := by
  have hby : y • (c • b) = c • b := by rcases hs with h | h <;> simp [h]
  have hbz : z • (c • b) = c • b := by rcases hs with h | h <;> simp [h]
  have hz0 (i : Fin 3) (k : Fin 2) : Ψ (site i 0 k) = c • b := by
    fin_cases k
    · exact h0 i
    · change Ψ (site i 0 (0+1)) = _
      rw [← site_z, hz.apply, h0, hbz]
  have hy0 (i : Fin 3) (j k : Fin 2) : Ψ (site i j k) = c • b := by
    fin_cases j
    · exact hz0 i k
    · change Ψ (site i (0+1) k) = _
      rw [← site_y, hy.apply, hz0, hby]
  intro x
  rw [← site_eta x]
  exact hy0 _ _ _

theorem sector {Ψ : DiracField box} (he : Eigen 2 1 1 background 4 Ψ)
    {y z : ℂ} (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1)
    (hY : Parity 1 y Ψ) (hZ : Parity 2 z Ψ) : ∃ c : ℂ, Ψ = c • mode 1 := by
  obtain ⟨h,hs⟩ := row_solution hy hz (eigen_rows he hY.apply hZ.apply)
  let c := firstRow (left Ψ) 0
  let b : DiracSpinor := ((1,0),(1,0))
  have h0 (i : Fin 3) : Ψ (site i 0 0) = c • b := by
    obtain ⟨h1,h2,h3,h4⟩ := h i
    apply Prod.ext <;> apply Prod.ext <;> simp only [b, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_one, mul_zero]
    · exact h1
    · exact h3
    · exact h2
    · exact h4
  have heq : mode 1 = fun _ => b := by
    funext x
    simp [mode, pack, up, b]
  refine ⟨c, ?_⟩
  rw [heq]
  exact funext (from_slice hY hZ h0 hs)

theorem one_direction {Ψ : DiracField box} (he : Eigen 2 1 1 background 4 Ψ)
    {y : ℂ} (hy : y = 1 ∨ y = -1) (hY : Parity 1 y Ψ) : ∃ c : ℂ, Ψ = c • mode 1 := by
  have hv := he.translate_of symmetry_z
  exact recover_span
    (sector (he.add hv) hy (Or.inl rfl) (hY.plus 2) (parity_plus (twice_z Ψ)))
    (sector (he.sub hv) hy (Or.inr rfl) (hY.minus 2) (parity_minus (twice_z Ψ)))

theorem unique (Ψ : DiracField box) (he : Eigen 2 1 1 background 4 Ψ) :
    ∃ c : ℂ, Ψ = c • mode 1 := by
  have hv := he.translate_of symmetry_y
  exact recover_span
    (one_direction (he.add hv) (Or.inl rfl) (parity_plus (twice_y Ψ)))
    (one_direction (he.sub hv) (Or.inr rfl) (parity_minus (twice_y Ψ)))

theorem at_four : Eigen 2 1 1 background 4 (mode 1) := by
  have h := mode_eigen 2 1 (s := 1) (by norm_num)
  norm_num at h
  exact h

theorem rank_one :
    Module.finrank ℂ (Module.End.eigenspace (operator 2 1 1 background).toLinearMap 4) = 1 := by
  simpa only [Complex.ofReal_ofNat] using simple_of_unique (mode_ne 1) at_four unique

theorem simple_nonzero :
    background ≠ 0 ∧ mode 1 ≠ 0 ∧ Chiral 1 (mode 1) ∧ Eigen 2 1 1 background 4 (mode 1) ∧
    Module.finrank ℂ (Module.End.eigenspace (operator 2 1 1 background).toLinearMap 4) = 1 ∧
    innerD (mode 1) (dWilson 1 1 background landau (mode 1)) ≠ 0 ∧
    (innerD (mode 1) (dH 1 1 background landau (mode 1))).re / normD2 (mode 1) = -1/3 := by
  have hs : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hc := mode_chiral hs
  have h := slope hs 1
  rw [mul_one] at h
  refine ⟨background_ne, mode_ne 1, hc, at_four, rank_one, ?_, ?_⟩
  · rw [chiral_dWilson 1 1 background landau hc, ne_eq, Complex.ofReal_eq_zero]
    intro hz
    rw [hz, zero_div] at h
    norm_num at h
  · rw [chiral_dH 1 1 background landau hs hc, Complex.ofReal_re, h]

/-- Wniosek o każdej lokalnej gałęzi w tym kierunku. Wystarcza ciągłość
i niezerowość stanu początkowego. Normalizacja i faza są dowolne. -/
theorem branch_slope {Ψ : ℝ → DiracField box} {E : ℝ → ℝ}
    (hc : ContinuousAt Ψ 0) (hn : Ψ 0 ≠ 0) (hE : E 0 = 4)
    (he : ∀ᶠ B in 𝓝 (0 : ℝ), Eigen 2 1 1 (path background landau B) (E B) (Ψ B)) :
    HasDerivAt E (-1/3) 0 := by
  have he0 := he.self_of_nhds
  rw [path_zero, hE] at he0
  obtain ⟨c,hc0⟩ := unique _ he0
  have hh := hellmann_feynman (path_hasDerivAt background landau 0) hc hn he
  have hp := projected_hf (path_hasDerivAt background landau 0) hc hh he (mode 1)
    (by rw [path_zero, hE]; exact at_four)
  have hlin : dH 1 1 background landau (c • mode 1) = c • dH 1 1 background landau (mode 1) :=
    map_smul (dOperator 1 1 background landau) c (mode 1)
  have hcn : c ≠ 0 := by
    rintro rfl
    exact hn (hc0.trans (zero_smul _ _))
  refine hh.congr_deriv ?_
  generalize (innerD (Ψ 0) (dH 1 1 (path background landau 0) landau (Ψ 0))).re /
    normD2 (Ψ 0) = e at hp ⊢
  rw [path_zero, hc0, hlin, innerD_smul, innerD_smul, innerD_self] at hp
  have hs := mul_left_cancel₀ hcn (hp.trans (mul_left_comm _ _ _))
  have hr := congrArg Complex.re hs
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hr
  have h := simple_nonzero.2.2.2.2.2.2
  rwa [hr, mul_div_cancel_right₀ _ (normD2_pos (mode_ne 1)).ne'] at h

end SimpleExample

end SeedCore.V5.B7Wilson
