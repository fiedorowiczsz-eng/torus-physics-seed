import SeedCore.V5.Monopole.B3HomHedgehog
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# B3.1. Od homotopii na rozmaitości z brzegiem do rodziny kątowej

Odwzorowanie `s ↦ (1 + sin s) / 2` jest gładką surjekcją na cały domknięty
przedział. Po złożeniu otrzymujemy rodzinę na pełnej przestrzeni parametrów
bez żądania od homotopii jakiegokolwiek przedłużenia.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open SeedCore.L5_BPSHedgehog Real
open scoped Manifold ContDiff

/-- Zmiana czasu o obrazie równym `[0,1]`, wraz z końcami. -/
def intervalTime (s : ℝ) : unitInterval :=
  ⟨(1 + sin s) / 2, by
    constructor
    · linarith [neg_one_le_sin s]
    · linarith [sin_le_one s]⟩

theorem intervalTime_surjective : Function.Surjective intervalTime := by
  intro t
  refine ⟨arcsin (2 * (t : ℝ) - 1), Subtype.ext ?_⟩
  change (1 + sin (arcsin (2 * (t : ℝ) - 1))) / 2 = (t : ℝ)
  rw [sin_arcsin (by linarith [t.property.1]) (by linarith [t.property.2])]
  ring

theorem intervalTime_contMDiff {m : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ) (𝓡∂ 1) m intervalTime := by
  have hc : ContDiff ℝ m (fun s : ℝ => (1 + sin s) / 2) := by fun_prop
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  exact ⟨hc.continuous.subtype_mk (fun s => (intervalTime s).property), hc.contMDiff⟩

theorem sphereParam_contMDiff {m : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) m (fun x : ℝ × ℝ => sphereParam x.1 x.2) := by
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  exact (spherePoint_contDiff (m := m)).contMDiff.codRestrict_sphere (n := 2)
    (fun x => (sphereParam x.1 x.2).property)

theorem sphereVal_contMDiff {m : WithTop ℕ∞} :
    ContMDiff (𝓡 2) 𝓘(ℝ, Space) m (fun x : S2 => (x : Space)) := by
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  exact contMDiff_coe_sphere (n := 2)

/-- Parametryzacja homotopii, z wartościami w przestrzeni euklidesowej. -/
def homotopyLift (H : unitInterval × S2 → S2) (x : ℝ × ℝ × ℝ) : Space :=
  H (intervalTime x.1, sphereParam x.2.1 x.2.2)

variable {H : unitInterval × S2 → S2}

theorem homotopyLift_contDiff {m : WithTop ℕ∞}
    (hH : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) m H) :
    ContDiff ℝ m (homotopyLift H) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) m
      (fun x : ℝ × ℝ × ℝ => intervalTime x.1) :=
    intervalTime_contMDiff.comp contDiff_fst.contMDiff
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) m
      (fun x : ℝ × ℝ × ℝ => sphereParam x.2.1 x.2.2) :=
    sphereParam_contMDiff.comp contDiff_snd.contMDiff
  exact (sphereVal_contMDiff.comp (hH.comp (hs.prodMk hp))).contDiff

theorem homotopyLift_unit (H : unitInterval × S2 → S2) (x : ℝ × ℝ × ℝ) :
    ‖homotopyLift H x‖ = 1 := by
  simpa only [S2, Metric.mem_sphere, dist_zero_right, homotopyLift] using
    (H (intervalTime x.1, sphereParam x.2.1 x.2.2)).property

theorem sphereParam_north (φ : ℝ) : sphereParam 0 φ = sphereParam 0 0 := by
  apply Subtype.ext
  exact (spherePoint_zero φ).trans (spherePoint_zero 0).symm

theorem sphereParam_south (φ : ℝ) : sphereParam π φ = sphereParam π 0 := by
  apply Subtype.ext
  exact (spherePoint_pi φ).trans (spherePoint_pi 0).symm

theorem sphereParam_seam (θ : ℝ) : sphereParam θ (2 * π) = sphereParam θ 0 :=
  Subtype.ext (spherePoint_seam θ)

theorem homotopyLift_north (H : unitInterval × S2 → S2) (s φ : ℝ) :
    homotopyLift H (s, 0, φ) = homotopyLift H (s, 0, 0) := by
  simp only [homotopyLift, sphereParam_north φ]

theorem homotopyLift_south (H : unitInterval × S2 → S2) (s φ : ℝ) :
    homotopyLift H (s, π, φ) = homotopyLift H (s, π, 0) := by
  simp only [homotopyLift, sphereParam_south φ]

theorem homotopyLift_seam (H : unitInterval × S2 → S2) (s θ : ℝ) :
    homotopyLift H (s, θ, 2 * π) = homotopyLift H (s, θ, 0) := by
  simp only [homotopyLift, sphereParam_seam]

end SeedCore.V5.B3Hom
end
