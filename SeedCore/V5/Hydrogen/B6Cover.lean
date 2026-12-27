import SeedCore.V5.Hydrogen.B6CoverKernel
import SeedCore.V5.Hydrogen.B6CoverSurjective
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Podwójne pokrycie SU(2) × SU(2) → SO(4) i zejście reprezentacji

`cover` jest ciągłym surjektywnym homomorfizmem. Jest też pokryciem
w znaczeniu topologicznym i każde jego włókno ma dwa elementy.
`descend` działa dla dowolnego monoidu docelowego, w tym endomorfizmów
i izometrii. Wystarczy sprawdzić jeden centralny element `minusOne`.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover

open Topology

theorem fiber_card (A : SO4) : (cover ⁻¹' {A}).ncard = 2 := by
  obtain ⟨g, rfl⟩ := cover_surjective A
  rw [fiber_cover]
  apply Set.ncard_pair
  intro h
  exact minusOne_ne_one (mul_right_cancel (h.symm.trans (one_mul g).symm))

theorem compact_su2 : CompactSpace SU2 := by
  have : CompactSpace UnitQuat := unitQuat_compact
  exact Function.Surjective.compactSpace continuous_toSU2 toSU2.surjective

theorem compact_so4 : CompactSpace SO4 := by
  have : CompactSpace SU2 := compact_su2
  exact Function.Surjective.compactSpace continuous_cover cover_surjective

theorem pathConnected_su2 : PathConnectedSpace SU2 := by
  have : PathConnectedSpace UnitQuat := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    rw [unitQuat_sphere]
    exact isPathConnected_sphere (by rw [Quaternion.rank_eq_four]; norm_num) _ zero_le_one
  exact toSU2.surjective.pathConnectedSpace continuous_toSU2

theorem pathConnected_so4 : PathConnectedSpace SO4 := by
  have : PathConnectedSpace SU2 := pathConnected_su2
  exact cover_surjective.pathConnectedSpace continuous_cover

theorem topologicalGroup_su2 : IsTopologicalGroup SU2 where
  continuous_mul := by
    have h₁ : Continuous (fun p : Spin4 => p.1.val) := continuous_fst.subtypeVal
    have h₂ : Continuous (fun p : Spin4 => p.2.val) := continuous_snd.subtypeVal
    exact (h₁.matrix_mul h₂).subtype_mk _
  continuous_inv := by
    have h : Continuous (fun U : SU2 => U.val) := continuous_subtypeVal
    exact h.matrix_conjTranspose.subtype_mk _

theorem topologicalGroup_so4 : IsTopologicalGroup SO4 where
  continuous_mul := by
    have h₁ : Continuous (fun p : SO4 × SO4 => p.1.val) := continuous_fst.subtypeVal
    have h₂ : Continuous (fun p : SO4 × SO4 => p.2.val) := continuous_snd.subtypeVal
    exact (h₁.matrix_mul h₂).subtype_mk _
  continuous_inv := by
    have h : Continuous (fun A : SO4 => A.val) := continuous_subtypeVal
    exact h.matrix_transpose.subtype_mk _

theorem isQuotientMap_cover : IsQuotientMap cover := by
  have : CompactSpace SU2 := compact_su2
  exact continuous_cover.isClosedMap.isQuotientMap continuous_cover cover_surjective

theorem discrete_ker_cover : IsDiscrete (cover.ker : Set Spin4) := by
  rw [ker_cover]
  exact ((Set.finite_singleton _).insert _).isDiscrete

theorem isQuotientCoveringMap_cover : IsQuotientCoveringMap cover cover.ker := by
  have : IsTopologicalGroup SU2 := topologicalGroup_su2
  exact isQuotientMap_cover.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom discrete_ker_cover

theorem isCoveringMap_cover : IsCoveringMap cover :=
  isQuotientCoveringMap_cover.isCoveringMap

theorem isOpenMap_cover : IsOpenMap cover := isCoveringMap_cover.isOpenMap

/-- Jawny izomorfizm grupy ilorazowej na pełną SO(4). -/
def quotientEquiv : (Spin4 ⧸ cover.ker) ≃* SO4 :=
  QuotientGroup.liftEquiv cover.ker cover_surjective rfl

@[simp] theorem quotientEquiv_mk (g : Spin4) :
    quotientEquiv (g : Spin4 ⧸ cover.ker) = cover g := rfl

/-- Izomorfizm grup jest zarazem homeomorfizmem dla topologii ilorazowej. -/
def quotientTopEquiv : (Spin4 ⧸ cover.ker) ≃ₜ* SO4 where
  __ := quotientEquiv
  continuous_toFun := (QuotientGroup.isQuotientMap_mk cover.ker).continuous_iff.mpr continuous_cover
  continuous_invFun := by
    change Continuous quotientEquiv.symm
    rw [isQuotientMap_cover.continuous_iff]
    have he : quotientEquiv.symm ∘ cover = (QuotientGroup.mk : Spin4 → Spin4 ⧸ cover.ker) := by
      funext g
      exact quotientEquiv.symm_apply_apply (g : Spin4 ⧸ cover.ker)
    rw [he]
    exact QuotientGroup.continuous_mk

/-- Nie istnieje ciągły globalny wybór jednego z dwóch podniesień każdego obrotu. -/
theorem no_continuous_section :
    ¬ ∃ s : SO4 → Spin4, Continuous s ∧ Function.RightInverse s cover := by
  rintro ⟨s, hs, h⟩
  have : IsTopologicalGroup SU2 := topologicalGroup_su2
  have : PathConnectedSpace SU2 := pathConnected_su2
  let d : Spin4 → Spin4 := fun g => g * (s (cover g))⁻¹
  have hc : Continuous d := continuous_id.mul (hs.comp continuous_cover).inv
  have hm : Set.MapsTo d Set.univ (cover.ker : Set Spin4) := by
    intro g _
    change cover (g * (s (cover g))⁻¹) = 1
    rw [map_mul, map_inv, h (cover g), mul_inv_cancel]
  have he := isPreconnected_univ.constant_of_mapsTo discrete_ker_cover hc.continuousOn hm
    (Set.mem_univ minusOne) (Set.mem_univ (1 : Spin4))
  change minusOne * (s (cover minusOne))⁻¹ = 1 * (s (cover 1))⁻¹ at he
  rw [cover_minusOne, map_one] at he
  exact minusOne_ne_one (mul_right_cancel he)

section Descent

variable {M : Type*} [Monoid M]

theorem ker_le_iff (ρ : Spin4 →* M) : cover.ker ≤ ρ.ker ↔ ρ minusOne = 1 := by
  refine ⟨fun h => h (show minusOne ∈ cover.ker from cover_minusOne), fun h g hg => ?_⟩
  rcases (cover_eq_one_iff g).mp hg with rfl | rfl
  · exact map_one ρ
  · exact h

/-- Zejście przez iloraz, bez wymagania wyboru zgodnych podniesień obrotów. -/
def descend (ρ : Spin4 →* M) (h : ρ minusOne = 1) : SO4 →* M :=
  (QuotientGroup.lift cover.ker ρ ((ker_le_iff ρ).mpr h)).comp quotientEquiv.symm.toMonoidHom

@[simp] theorem descend_cover (ρ : Spin4 →* M) (h : ρ minusOne = 1) (g : Spin4) :
    descend ρ h (cover g) = ρ g := by
  change QuotientGroup.lift cover.ker ρ ((ker_le_iff ρ).mpr h)
    (quotientEquiv.symm (cover g)) = ρ g
  rw [← quotientEquiv_mk, MulEquiv.symm_apply_apply, QuotientGroup.lift_mk]

@[simp] theorem descend_comp_cover (ρ : Spin4 →* M) (h : ρ minusOne = 1) :
    (descend ρ h).comp cover = ρ :=
  MonoidHom.ext (descend_cover ρ h)

theorem descend_unique (ρ : Spin4 →* M) (h : ρ minusOne = 1)
    (τ : SO4 →* M) (hτ : τ.comp cover = ρ) : τ = descend ρ h := by
  apply MonoidHom.ext
  intro A
  obtain ⟨g, rfl⟩ := cover_surjective A
  rw [descend_cover]
  exact DFunLike.congr_fun hτ g

theorem descends_iff (ρ : Spin4 →* M) :
    (∃! τ : SO4 →* M, τ.comp cover = ρ) ↔ ρ minusOne = 1 := by
  constructor
  · rintro ⟨τ, hτ, _⟩
    rw [← hτ, MonoidHom.comp_apply, cover_minusOne, map_one]
  · intro h
    exact ⟨descend ρ h, descend_comp_cover ρ h, descend_unique ρ h⟩

/-- Przeniesienie własności wszystkich operatorów, np. przemienności z hamiltonianem. -/
theorem forall_descend_iff (ρ : Spin4 →* M) (h : ρ minusOne = 1) (P : M → Prop) :
    (∀ A : SO4, P (descend ρ h A)) ↔ ∀ g : Spin4, P (ρ g) := by
  rw [cover_surjective.forall]
  simp only [descend_cover]

/-- Kryterium obejmuje ciągłość silną po ustaleniu dowolnego wektora. -/
theorem continuous_descend_eval_iff {Y : Type*} [TopologicalSpace Y]
    (ρ : Spin4 →* M) (h : ρ minusOne = 1) (f : M → Y) :
    Continuous (fun A => f (descend ρ h A)) ↔ Continuous (fun g => f (ρ g)) := by
  rw [isQuotientMap_cover.continuous_iff]
  simp only [Function.comp_def, descend_cover]

/-- Ciągłość łączna działania po zejściu, bez założenia ciągłości w normie operatorowej. -/
theorem continuous_descend_action_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ρ : Spin4 →* M) (h : ρ minusOne = 1) (f : M → X → Y) :
    Continuous (fun p : SO4 × X => f (descend ρ h p.1) p.2) ↔
      Continuous (fun p : Spin4 × X => f (ρ p.1) p.2) := by
  have hq : IsOpenQuotientMap (Prod.map cover (id : X → X)) :=
    isQuotientCoveringMap_cover.isOpenQuotientMap.prodMap .id
  rw [hq.isQuotientMap.continuous_iff]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, descend_cover, id_eq]

theorem continuous_descend [TopologicalSpace M] (ρ : Spin4 →* M) (h : ρ minusOne = 1)
    (hc : Continuous ρ) : Continuous (descend ρ h) :=
  (continuous_descend_eval_iff ρ h id).mpr hc

end Descent

end SeedCore.V5.B6Cover
