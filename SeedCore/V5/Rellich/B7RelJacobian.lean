import SeedCore.V5.Rellich.B7RelSpectral
import SeedCore.V5.Rellich.B7RelEquation

/-!
# Invertibility and local spectral separation

The scalar component of a kernel element vanishes by symmetry. Simplicity and
the normalization then kill the vector component. Injectivity suffices in finite
dimension. Near the initial pair we reuse the same invertible linearization at
a *trial* eigenvalue to control all its eigenvectors, irrespective of their size.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open Module

namespace SeedCore.V5.B7Rel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : E →L[ℂ] E} {u r : E} {e : ℝ}

theorem jacobian_injective (hA : A.toLinearMap.IsSymmetric) (hu : ⟪r, u⟫_ℂ = 1)
    (he : A u = (e : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace A.toLinearMap (e : ℂ)) = 1) :
    Function.Injective (jacobian r (A, (e : ℂ), u)) := by
  apply (injective_iff_map_eq_zero _).2
  rintro ⟨c, w⟩ h
  have hw : ⟪r, w⟫_ℂ = 0 ∧ A w = (e : ℂ) • w + c • u := by
    simpa only [jacobian_apply, Prod.mk_eq_zero, sub_eq_zero] using h
  have hc : c = 0 := by
    have hleft : ⟪u, A w⟫_ℂ = (e : ℂ) * ⟪u, w⟫_ℂ := inner_eigen_apply hA he w
    rw [hw.2, inner_add_right, inner_smul_right, inner_smul_right] at hleft
    have hz : c * ⟪u, u⟫_ℂ = 0 := add_left_cancel (hleft.trans (add_zero _).symm)
    exact (mul_eq_zero.mp hz).resolve_right (inner_self_ne_zero.mpr (ne_zero_of_overlap hu))
  have hew : A w = (e : ℂ) • w := by simpa only [hc, zero_smul, add_zero] using hw.2
  obtain ⟨d, rfl⟩ := (simple_iff_spans (A := A.toLinearMap)
    (ne_zero_of_overlap hu) he).mp hs w hew
  have hd : d = 0 := by simpa only [inner_smul_right, hu, mul_one] using hw.1
  simp [hc, hd]

theorem jacobian_invertible [FiniteDimensional ℂ E]
    (hA : A.toLinearMap.IsSymmetric) (hu : ⟪r, u⟫_ℂ = 1) (he : A u = (e : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace A.toLinearMap (e : ℂ)) = 1) :
    (jacobian r (A, (e : ℂ), u)).IsInvertible := by
  let L := (jacobian r (A, (e : ℂ), u)).toLinearMap
  have hi : Function.Injective L := jacobian_injective hA hu he hs
  have hb : Function.Bijective L := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective L hb).toContinuousLinearEquiv, rfl⟩

/-- At a nearby trial value μ the derivative still detects every possible competing
eigenvector. This does not assume that `w` is close to `u` or even that it is normalized. -/
theorem rigidity_of_invertible {z μ : ℂ} {v w : E}
    (hi : (jacobian u (A, μ, v)).IsInvertible)
    (hn : ⟪u, v⟫_ℂ = 1) (he : A v = z • v)
    (hw : w ≠ 0) (hm : A w = μ • w) :
    μ = z ∧ w = ⟪u, w⟫_ℂ • v := by
  let a := ⟪u, w⟫_ℂ
  have h₁ : jacobian u (A, μ, v) (0, w) = (a, 0) := by
    rw [jacobian_apply, hm, zero_smul, add_zero, sub_self]
  have h₂ : jacobian u (A, μ, v) (a * z - μ * a, a • v) = (a, 0) := by
    rw [jacobian_apply, inner_smul_right, hn, mul_one, map_smul, he, smul_smul,
      smul_smul, ← add_smul, add_sub_cancel, sub_self]
  have hwv : w = a • v := congrArg Prod.snd (hi.injective (h₁.trans h₂.symm))
  refine ⟨smul_left_injective ℂ hw ?_, hwv⟩
  change μ • w = z • w
  rw [← hm, hwv, map_smul, he, smul_comm a z]

end SeedCore.V5.B7Rel
