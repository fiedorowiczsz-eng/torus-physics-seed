import SeedCore.L5_BPSMinimum3D

/-!
# Stopień kierunku Higgsa i strumień w konwencji SEED

Kąty w kolejności biegunowy, azymutalny. Stopień jest tu funkcjonałem
rzeczywistym. Jego całkowitość i stałość dla deformacji są oddzielnymi
twierdzeniami topologicznymi. Parametryzacja zachowuje orientację zewnętrzną.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection
open Filter Topology Real
open scoped RealInnerProductSpace

/-- Sfera jednostkowa w dodatniej orientacji. -/
def sphere (θ φ : ℝ) : Space :=
  !₂[sin θ * cos φ, sin θ * sin φ, cos θ]

/-- Iloczyn mieszany w bazie kartezjańskiej. -/
def det3 (a b c : Space) : ℝ := ⟪adjCross b c, a⟫

/-- Całka z cofnięcia znormalizowanej formy powierzchniowej. -/
def degree (n : ℝ → ℝ → Space) : ℝ :=
  (1 / (4 * π)) * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
    det3 (n θ φ) (deriv (fun t => n t φ) θ) (deriv (fun t => n θ t) φ)

/-- Kierunek w przestrzeni. Przy zerze pola wzór daje zero.
Interpretacja sferyczna wymaga niezerowego pola na badanej sferze. -/
def unitHiggs (p : SpatialFields) (x : Space) : Space :=
  ‖p.higgs x‖⁻¹ • p.higgs x

/-- Kierunek na sferze w wybranych współrzędnych. -/
def direction (p : SpatialFields) (R θ φ : ℝ) : Space :=
  unitHiggs p (R • sphere θ φ)

/-- Rzeczywista całka stopnia na sferze o promieniu R. -/
def sphereDegree (p : SpatialFields) (R : ℝ) : ℝ :=
  degree (direction p R)

/-- Zbieżność w nieskończoności przestrzennej, jednolita względem kierunku.
Definicja nie narzuca tempa zbieżności. -/
def Vacuum (p : SpatialFields) : Prop :=
  Tendsto (fun x => ‖p.higgs x‖) (cocompact Space) (𝓝 1)

end SeedCore.V5.B3Flux
