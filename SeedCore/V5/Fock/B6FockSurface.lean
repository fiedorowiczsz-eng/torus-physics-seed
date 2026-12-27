import SeedCore.V5.Fock.B6FockGeometry
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# B6.3. Standardowa miara kątowa i izometrie sfery

Normalizacja miary jest wyznaczona przez objętość kuli jednostkowej.
Wszystkie izometrie liniowe zachowują miarę, w tym obroty właściwe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

abbrev surface : Measure S := (volume : Measure V).toSphere

def sector (s : Set S) : Set V := Ioo (0 : ℝ) 1 • (Subtype.val '' s)

theorem surface_apply {s : Set S} (hs : MeasurableSet s) :
    surface s = 4 * volume (sector s) := by
  rw [surface, Measure.toSphere_apply' _ hs, finrank_euclideanSpace_fin]
  norm_num [sector]

theorem surface_singleton (u : S) : surface {u} = 0 := by
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_one]; exact one_ne_zero)
  have ht : Submodule.span ℝ ({u.val} : Set V) ≠ ⊤ := by
    intro e
    have h := finrank_span_singleton (K := ℝ) hn
    rw [e, finrank_top, finrank_euclideanSpace_fin] at h
    contradiction
  have hsub : sector {u} ⊆ (Submodule.span ℝ ({u.val} : Set V) : Set V) := by
    rintro _ ⟨r, _, _, ⟨v, hv, rfl⟩, rfl⟩
    rw [mem_singleton_iff.mp hv]
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  rw [surface_apply (measurableSet_singleton u),
    measure_mono_null hsub (Measure.addHaar_submodule volume _ ht), mul_zero]

theorem ae_ne (u : S) : ∀ᵐ v ∂surface, v ≠ u := by
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_eq_eq_singleton] using surface_singleton u

theorem volume_orthogonal_image {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (R : E ≃ₗᵢ[ℝ] F) (s : Set E) : volume (R '' s) = volume s := by
  have he : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  rw [← R.measurePreserving.map_eq, he.map_apply, preimage_image_eq _ R.injective]

def turn (R : V ≃ₗᵢ[ℝ] V) : S ≃ₜ S where
  toFun x := ⟨R x.val, by rw [mem_sphere, dist_zero_right, R.norm_map, norm_one]⟩
  invFun x := ⟨R.symm x.val, by rw [mem_sphere, dist_zero_right, R.symm.norm_map, norm_one]⟩
  left_inv x := Subtype.ext (R.symm_apply_apply _)
  right_inv x := Subtype.ext (R.apply_symm_apply _)
  continuous_toFun := (R.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (R.symm.continuous.comp continuous_subtypeVal).subtype_mk _

@[simp] theorem turn_val (R : V ≃ₗᵢ[ℝ] V) (x : S) : (turn R x).val = R x.val := rfl

theorem turn_chord (R : V ≃ₗᵢ[ℝ] V) (x y : S) :
    chord (turn R x) (turn R y) = chord x y := by
  rw [chord, chord, turn_val, turn_val, ← map_sub, R.norm_map]

theorem sector_preimage (R : V ≃ₗᵢ[ℝ] V) (s : Set S) :
    sector (turn R ⁻¹' s) = R.symm '' sector s := by
  ext z
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r • R x.val, ⟨r, hr, _, ⟨turn R x, hx, rfl⟩, rfl⟩,
      by rw [map_smul, R.symm_apply_apply]⟩
  · rintro ⟨_, ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨r, hr, _, ⟨(turn R).symm x, ?_, rfl⟩, ?_⟩
    · simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hx
    · exact (map_smul R.symm r x.val).symm

theorem turn_preserving (R : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving (turn R) surface surface := by
  refine ⟨(turn R).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (turn R).measurable hs, surface_apply ((turn R).measurable hs),
    surface_apply hs, sector_preimage, volume_orthogonal_image]

end SeedCore.V5.B6Fock
