import SeedCore.V5.EYMH.B4EYBFM
import SeedCore.V5.EYMH.B4EYStationary

/-! # Stacjonarność i układ BFM na pierścieniu -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord

variable {a b αG : ℝ} {f : Fields}

/-- Dokładnie dwie prawe strony SEED v4 odpowiadają wariacjom metryki.
Sprzężenie może być zerowe. -/
theorem geometry_stationary_iff_v4 (αG lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Regular a b f) :
    StationaryIn geometry αG lam a b f ↔ ∀ r ∈ Ioo a b, GravityAt αG lam f r := by
  rw [stationary_geometry_iff_euler αG lam ha hab hf]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  have h := mem_Icc_of_Ioo hr
  exact gravity_iff_v4 αG lam f (radial_ne ha h) ((hf mass).diff r h) ((hf logA).diff r h)

theorem matter_stationary_iff (hα : αG ≠ 0) (lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Regular a b f) :
    StationaryIn matter αG lam a b f ↔ ∀ r ∈ Ioo a b, MatterAt lam f r := by
  rw [stationary_matter_iff_euler αG lam ha hab hf]
  exact forall_congr' fun _ => forall_congr' fun hr =>
    matter_components_iff hα lam f (radial_ne ha (mem_Icc_of_Ioo hr))

/-- Oba kierunki równoważności przy niezerowym sprzężeniu.
Nie ma wymogu, aby `N` miało jeden znak, ani dzielenia przez `N`. -/
theorem stationary_iff_bfm (hα : αG ≠ 0) (lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Regular a b f) :
    Stationary αG lam a b f ↔ ∀ r ∈ Ioo a b, BFMAt αG lam f r := by
  rw [stationary_iff_euler αG lam ha hab hf]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  have h := mem_Icc_of_Ioo hr
  exact euler_iff_bfm hα lam f (radial_ne ha h) ((hf mass).diff r h) ((hf logA).diff r h)

/-- Dla `αG = 0` unormowanie działania przez sprzężenie usuwa cały sektor materii. -/
theorem stationary_zero_iff_v4 (lam : ℝ) (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    Stationary 0 lam a b f ↔ ∀ r ∈ Ioo a b, GravityAt 0 lam f r := by
  rw [stationary_iff_euler 0 lam ha hab hf]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  have h := mem_Icc_of_Ioo hr
  exact euler_zero_iff_gravity lam f (radial_ne ha h) ((hf mass).diff r h) ((hf logA).diff r h)

/-- Jedno twierdzenie dla wszystkich sprzężeń. -/
theorem stationary_iff_system (αG lam : ℝ) (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    Stationary αG lam a b f ↔
      (∀ r ∈ Ioo a b, GravityAt αG lam f r) ∧ (αG ≠ 0 → ∀ r ∈ Ioo a b, MatterAt lam f r) := by
  by_cases hα : αG = 0
  · subst αG
    simp [stationary_zero_iff_v4 lam ha hab hf]
  · rw [stationary_iff_bfm hα lam ha hab hf]
    exact ⟨fun h => ⟨fun r hr => (h r hr).1, fun _ r hr => (h r hr).2⟩,
      fun h r hr => ⟨h.1 r hr, h.2 hα r hr⟩⟩

end SeedCore.V5.B4EY
