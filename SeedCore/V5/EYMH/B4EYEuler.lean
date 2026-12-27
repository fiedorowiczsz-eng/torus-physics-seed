import SeedCore.V5.EYMH.B4EYJet

/-! # Równania Eulera–Lagrange’a w postaci pochodnych cząstkowych -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Filter Coord
open scoped Topology

def radialMomentum (αG : ℝ) (f : Fields) (i : Coord) (r : ℝ) : ℝ :=
  momentum αG r (jet f r) i

def radialForce (αG lam : ℝ) (f : Fields) (i : Coord) (r : ℝ) : ℝ :=
  force αG lam r (jet f r) i

/-- Równanie `d/dr (∂L/∂qᵢ') = ∂L/∂qᵢ` wymaga istnienia pochodnej po lewej. -/
def EulerComponent (αG lam : ℝ) (f : Fields) (r : ℝ) (i : Coord) : Prop :=
  HasDerivAt (fun x => dSlope αG lam x (jet f x) i)
    (dValue αG lam r (jet f r) i) r

def EulerLagrangeAt (αG lam : ℝ) (f : Fields) (r : ℝ) : Prop :=
  ∀ i, EulerComponent αG lam f r i

/-- Przejście od definicji przez pochodne cząstkowe do obliczonych współczynników
korzysta z równości w otoczeniu, a nie tylko w jednym punkcie. -/
theorem euler_component_iff (αG lam : ℝ) (f : Fields) {r : ℝ} (hr : r ≠ 0) (i : Coord) :
    EulerComponent αG lam f r i ↔
      HasDerivAt (radialMomentum αG f i) (radialForce αG lam f i r) r := by
  have he : (fun x => dSlope αG lam x (jet f x) i) =ᶠ[𝓝 r] radialMomentum αG f i := by
    filter_upwards [eventually_ne_nhds hr] with x hx
    exact dSlope_eq αG lam hx (jet f x) i
  unfold EulerComponent
  rw [dValue_eq αG lam hr]
  exact ⟨fun h => h.congr_of_eventuallyEq he.symm, fun h => h.congr_of_eventuallyEq he⟩

theorem euler_components (αG lam : ℝ) (f : Fields) (r : ℝ) :
    EulerLagrangeAt αG lam f r ↔
      (EulerComponent αG lam f r mass ∧ EulerComponent αG lam f r logA) ∧
      (EulerComponent αG lam f r yangMills ∧ EulerComponent αG lam f r higgs) := by
  constructor
  · exact fun h => ⟨⟨h mass, h logA⟩, h yangMills, h higgs⟩
  · rintro ⟨⟨hm, hd⟩, hw, hh⟩ i
    cases i
    · exact hm
    · exact hd
    · exact hw
    · exact hh

end SeedCore.V5.B4EY
