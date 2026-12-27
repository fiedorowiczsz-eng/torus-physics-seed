import SeedCore.V5.Hydrogen.B6CoverAction
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Surjektywność przez odbicia

Odbicie o jednostkowej normalnej u to q ↦ −u q* u. Złożenie dwóch
takich odbić jest działaniem pary kwaternionów. Redukcja słowa z twierdzenia
Cartana–Dieudonnégo uwzględnia zerowe normalne jako identyczność.
Wyznacznik wyklucza pozostawienie pojedynczego odbicia.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover

open Submodule Module
open scoped Quaternion RealInnerProductSpace

/-- Odbicie w hiperpłaszczyźnie prostopadłej do podanego wektora. -/
def mirror (v : ℍ) : QIso := (ℝ ∙ v)ᗮ.reflection

theorem mirror_zero : mirror 0 = 1 := by
  apply LinearIsometryEquiv.ext
  intro q
  exact reflection_mem_subspace_eq_self (by simp : q ∈ (ℝ ∙ (0 : ℍ))ᗮ)

theorem mirror_cases (v : ℍ) :
    mirror v = 1 ∨ ∃ u : UnitQuat, mirror v = mirror u.val := by
  by_cases hv : v = 0
  · exact Or.inl (hv ▸ mirror_zero)
  right
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨⟨‖v‖⁻¹ • v, (mem_unitQuat_iff_norm _).mpr hn⟩, ?_⟩
  change mirror v = mirror (‖v‖⁻¹ • v)
  exact congrArg (fun K : Submodule ℝ ℍ => Kᗮ.reflection)
    (span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr hv)).isUnit v).symm

theorem mirror_apply (u : UnitQuat) (q : ℍ) :
    mirror u.val q = -(u.val * star q * u.val) := by
  rw [mirror, reflection_orthogonal_apply, reflection_singleton_apply, unitQuat_norm,
    RCLike.ofReal_one, one_pow, div_one, Quaternion.inner_def, two_smul, ← add_smul,
    ← two_mul, ← Quaternion.coe_mul_eq_smul, ← Quaternion.self_add_star', add_mul,
    star_mul, star_star, mul_assoc q, u.property.1, mul_one, add_sub_cancel_right]

theorem mirror_mul_mirror (u v : UnitQuat) :
    mirror u.val * mirror v.val = sandwich (u * v⁻¹, u⁻¹ * v) := by
  apply LinearIsometryEquiv.ext
  intro q
  change mirror u.val (mirror v.val q) =
    u.val * star v.val * q * star (star u.val * v.val)
  rw [mirror_apply, mirror_apply]
  simp only [star_neg, star_mul, star_star, mul_neg, neg_mul, neg_neg, mul_assoc]

theorem det_mirror (u : UnitQuat) : LinearMap.det (mirror u.val).toLinearMap = -1 := by
  have hu : u.val ≠ 0 := by
    intro h
    have hn := unitQuat_norm u
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  rw [mirror, det_reflection, orthogonal_orthogonal, finrank_span_singleton hu, pow_one]

theorem det_qiso_mul (S T : QIso) :
    LinearMap.det (S * T).toLinearMap =
      LinearMap.det S.toLinearMap * LinearMap.det T.toLinearMap :=
  map_mul (LinearMap.det : Module.End ℝ ℍ →* ℝ) S.toLinearMap T.toLinearMap

theorem mirrors_dichotomy (l : List ℍ) :
    (∃ p : QPair, (l.map mirror).prod = sandwich p) ∨
    (∃ (u : UnitQuat) (p : QPair), (l.map mirror).prod = mirror u.val * sandwich p) := by
  induction l with
  | nil => exact Or.inl ⟨1, sandwich_one.symm⟩
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases mirror_cases v with h | ⟨u, h⟩
    · rw [h, one_mul]
      exact ih
    rw [h]
    rcases ih with ⟨p, hp⟩ | ⟨w, p, hp⟩
    · exact Or.inr ⟨u, p, by rw [hp]⟩
    · left
      refine ⟨(u * w⁻¹, u⁻¹ * w) * p, ?_⟩
      rw [hp, ← mul_assoc, mirror_mul_mirror, sandwich_mul]

/-- Każda izometria liniowa kwaternionów o wyznaczniku jeden ma postać u q v*. -/
theorem exists_sandwich (T : QIso) (hT : LinearMap.det T.toLinearMap = 1) :
    ∃ p : QPair, T = sandwich p := by
  obtain ⟨l, _, hl⟩ := T.reflections_generate_dim
  change T = (l.map mirror).prod at hl
  rcases mirrors_dichotomy l with ⟨p, hp⟩ | ⟨u, p, hp⟩
  · exact ⟨p, hl.trans hp⟩
  · rw [hl, hp, det_qiso_mul, det_mirror, det_sandwich, mul_one] at hT
    norm_num at hT

theorem cover_surjective : Function.Surjective cover := by
  intro A
  obtain ⟨p, hp⟩ := exists_sandwich (ofRotation A) (det_ofRotation A)
  obtain ⟨g, hg⟩ := quatPair.surjective p
  refine ⟨g, Subtype.ext ?_⟩
  rw [cover_val, hg, ← hp, matrixOf_ofRotation]

end SeedCore.V5.B6Cover
