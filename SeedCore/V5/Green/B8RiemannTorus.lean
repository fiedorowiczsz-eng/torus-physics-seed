import SeedCore.V5.Green.B8RiemannFourier

/-!
# The finite kernel is the response to a neutralized point charge

The calculation uses the same cyclic residues as the spatial shift
operators of SEED and keeps the background term -1/N³.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

theorem character_zero (k : Grid N) : character k 0 = 1 := by
  simp [character]

theorem character_symm (k y : Grid N) : character k y = character y k :=
  Finset.prod_congr rfl fun _ _ => congrArg ZMod.stdAddChar (mul_comm _ _)

theorem character_add (k y z : Grid N) :
    character k (y + z) = character k y * character k z := by
  simp only [character, Pi.add_apply, map_add, mul_add, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

theorem wave_neg (x : Site) (ξ : Freq) : wave (-x) ξ = conj (wave x ξ) := by
  simp only [wave, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    Complex.ofReal_neg, neg_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem character_neg (k y : Grid N) : character k (-y) = conj (character k y) := by
  have hw : wrap N (-indices y) = -y := by
    rw [← zero_sub, wrap_sub, wrap_zero, wrap_indices, zero_sub]
  have hw' := wave_neg (indices y) (raw k)
  rwa [wave_raw, wave_raw, hw, wrap_indices] at hw'

theorem character_neg_left (k y : Grid N) : character (-k) y = conj (character k y) := by
  rw [character_symm, character_neg, character_symm k]

theorem eigenvalue_neg (k : Grid N) : eigenvalue (-k) = eigenvalue k := by
  simp only [eigenvalue_char, character_neg_left, Complex.conj_re]

theorem character_axis (k : Grid N) (i : Fin 3) :
    character k (wrap N (axis i)) = ZMod.stdAddChar (ZMod.finEquiv N (k i)) := by
  rw [character, wrap_axis, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem character_sum_ne {k : Grid N} (hk : k ≠ 0) : ∑ y, character k y = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := Function.ne_iff.mp hk
  let e := wrap N (axis i)
  have he : character k e ≠ 1 := by
    change character k (wrap N (axis i)) ≠ 1
    rw [character_axis]
    intro heq
    have hz := ZMod.injective_stdAddChar
      (heq.trans (ZMod.stdAddChar (N := N)).map_zero_eq_one.symm)
    exact hi ((ZMod.finEquiv N).injective (hz.trans (map_zero (ZMod.finEquiv N)).symm))
  have hs : character k e * ∑ y, character k y = ∑ y, character k y := by
    rw [Finset.mul_sum]
    simp_rw [← character_add]
    exact Equiv.sum_comp (Equiv.addLeft e) (character k)
  exact (mul_eq_zero.mp (show (character k e - 1) * (∑ y, character k y) = 0 by
    rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr he)

theorem character_sum (y : Grid N) :
    (∑ k, character k y) = if y = 0 then (N : ℂ) ^ 3 else 0 := by
  by_cases h : y = 0
  · subst y
    simp [character_zero, Grid]
  · rw [ite_eq_right h]
    exact (Finset.sum_congr rfl fun k _ => character_symm k y).trans (character_sum_ne h)

theorem torusGreen_mean (N : ℕ) [NeZero N] : ∑ y, torusGreen N y = 0 := by
  unfold torusGreen
  rw [← Finset.mul_sum, Finset.sum_comm]
  suffices (∑ k ∈ (Finset.univ : Finset (Grid N)).erase 0,
      ∑ y, character k y / (eigenvalue k : ℂ)) = 0 by rw [this, mul_zero]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← Finset.sum_div, character_sum_ne (Finset.mem_erase.mp hk).1, zero_div]

theorem torusGreen_all (y : Grid N) :
    torusGreen N y = (1 / (N : ℂ) ^ 3) * ∑ k, character k y / (eigenvalue k : ℂ) := by
  unfold torusGreen
  refine congrArg (fun z : ℂ => 1 / (N : ℂ) ^ 3 * z) ?_
  have he := Finset.add_sum_erase (Finset.univ : Finset (Grid N))
    (fun k => character k y / (eigenvalue k : ℂ)) (Finset.mem_univ 0)
  simpa only [eigenvalue_zero, Complex.ofReal_zero, div_zero, zero_add] using he

theorem torusGreen_real (y : Grid N) : ((torusGreen N y).re : ℂ) = torusGreen N y := by
  apply Complex.conj_eq_iff_re.mp
  rw [torusGreen_all]
  simp only [map_mul, map_div₀, map_pow, map_one, map_natCast, map_sum, Complex.conj_ofReal]
  refine congrArg (fun z : ℂ => 1 / (N : ℂ) ^ 3 * z) ?_
  refine Fintype.sum_equiv (Equiv.neg (Grid N)) _ _ fun k => ?_
  change conj (character k y) / (eigenvalue k : ℂ) =
    character (-k) y / (eigenvalue (-k) : ℂ)
  rw [character_neg_left, eigenvalue_neg]

theorem infiniteGreen_real (x : Site) : ((infiniteGreen x).re : ℂ) = infiniteGreen x := by
  have h := torusGreen_tendsto x
  exact tendsto_nhds_unique
    (((Complex.continuous_ofReal.comp Complex.continuous_re).tendsto _).comp h)
    (h.congr fun n => (torusGreen_real (wrap (n + 1) x)).symm)

/-- Positive seven-point stencil. -/
def stencil (f : Grid N → ℂ) (y : Grid N) : ℂ :=
  ∑ i, (2 * f y - f (y + wrap N (axis i)) - f (y - wrap N (axis i)))

theorem stencil_character (k y : Grid N) :
    stencil (character k) y = (eigenvalue k : ℂ) * character k y := by
  rw [stencil, eigenvalue_char, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg y, character_add, character_add, character_neg,
    Complex.ofReal_sub, ← Complex.add_conj, Complex.ofReal_ofNat]
  ring

theorem stencil_const_mul (c : ℂ) (f : Grid N → ℂ) (y : Grid N) :
    stencil (fun z => c * f z) y = c * stencil f y := by
  rw [stencil, stencil, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem stencil_torusGreen (y : Grid N) :
    stencil (torusGreen N) y = (1 / (N : ℂ) ^ 3) *
      ∑ k ∈ (Finset.univ : Finset (Grid N)).erase 0, character k y := by
  unfold torusGreen
  rw [stencil_const_mul]
  refine congrArg (fun z : ℂ => 1 / (N : ℂ) ^ 3 * z) ?_
  simp only [stencil, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h0 := Complex.ofReal_ne_zero.mpr (eigenvalue_pos (Finset.mem_erase.mp hk).1).ne'
  simp only [← mul_div_assoc, ← sub_div, ← Finset.sum_div]
  change stencil (character k) y / (eigenvalue k : ℂ) = character k y
  rw [stencil_character, mul_div_cancel_left₀ _ h0]

/-- Point source with the constant background needed by the periodic problem. -/
def charge (N : ℕ) [NeZero N] (y : Grid N) : ℝ :=
  (if y = 0 then 1 else 0) - 1 / (N : ℝ) ^ 3

theorem torusGreen_poisson (y : Grid N) :
    stencil (torusGreen N) y = (charge N y : ℂ) := by
  have he := Finset.add_sum_erase (Finset.univ : Finset (Grid N)) (fun k => character k y)
    (Finset.mem_univ 0)
  rw [character_symm 0, character_zero, character_sum] at he
  rw [stencil_torusGreen, eq_sub_of_add_eq' he, charge]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  split_ifs <;> push_cast <;> field_simp
  ring

omit [NeZero N] in
theorem wrap_eventually_zero_iff (x : Site) :
    ∀ᶠ n : ℕ in atTop, wrap (n + 1) x = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx, wrap_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  filter_upwards [eventually_ge_atTop (x i).natAbs] with n hn
  refine iff_of_false ?_ hx
  intro he
  have hh := wrap_apply (N := n + 1) x i
  rw [he, Pi.zero_apply, map_zero, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  exact hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by simpa only [Int.natAbs_natCast] using Nat.lt_succ_of_le hn))

omit [NeZero N] in
theorem charge_tendsto (x : Site) :
    Tendsto (fun n : ℕ => charge (n + 1) (wrap (n + 1) x)) atTop
      (𝓝 (if x = 0 then 1 else 0)) := by
  have he : Tendsto (fun n : ℕ => 1 / ((↑(n + 1) : ℝ) ^ 3)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, div_pow, one_pow, zero_pow (by decide : 3 ≠ 0)] using h.pow 3
  have hh := he.const_sub (if x = 0 then 1 else 0)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [wrap_eventually_zero_iff x] with n hn
  simp only [charge, hn]

omit [NeZero N] in
/-- The infinite-volume integral solves the actual lattice point-source equation. -/
theorem infiniteGreen_poisson (x : Site) :
    (∑ i, (2 * infiniteGreen x - infiniteGreen (x + axis i) - infiniteGreen (x - axis i))) =
      if x = 0 then 1 else 0 := by
  have ht : Tendsto (fun n : ℕ => stencil (torusGreen (n + 1)) (wrap (n + 1) x)) atTop
      (𝓝 (∑ i, (2 * infiniteGreen x - infiniteGreen (x + axis i) -
        infiniteGreen (x - axis i)))) := by
    simp only [stencil, ← wrap_add, ← wrap_sub]
    apply tendsto_finsetSum
    intro i _
    exact (((torusGreen_tendsto x).const_mul 2).sub (torusGreen_tendsto (x + axis i))).sub
      (torusGreen_tendsto (x - axis i))
  refine tendsto_nhds_unique ht ?_
  simp only [torusGreen_poisson]
  simpa only [Function.comp_def, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    using (Complex.continuous_ofReal.tendsto _).comp (charge_tendsto x)

end SeedCore.V5.B8Riemann

end
