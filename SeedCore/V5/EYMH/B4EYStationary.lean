import SeedCore.V5.EYMH.B4EYComponents
import SeedCore.V5.EYMH.B4EYWeak

/-!
# Stacjonarność i równania Eulera–Lagrange’a

Wariacje mogą być ograniczone do dowolnego zbioru zmiennych, w szczególności
do dwóch funkcji metryki. Główna równoważność na wnętrzu wymaga tylko C¹.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord

/-- Dopuszczamy jednoczesne wariacje wszystkich składowych z `s`. -/
def StationaryIn (s : Set Coord) (αG lam a b : ℝ) (f : Fields) : Prop :=
  ∀ v, Regular a b v → FixedEnds a b v → (∀ i, i ∉ s → v i = 0) →
    HasDerivAt (fun t => action αG lam a b (vary f v t)) 0 0

def geometry : Set Coord := {mass, logA}

def matter : Set Coord := {yangMills, higgs}

theorem stationary_univ (αG lam a b : ℝ) (f : Fields) :
    Stationary αG lam a b f ↔ StationaryIn univ αG lam a b f :=
  ⟨fun h v hv he _ => h v hv he, fun h v hv he => h v hv he (fun i hi => (hi (mem_univ i)).elim)⟩

variable {a b : ℝ} {f : Fields}

theorem stationaryIn_iff_weak (s : Set Coord) (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hf : Regular a b f) :
    StationaryIn s αG lam a b f ↔
      ∀ i ∈ s, WeakEL a b (radialMomentum αG f i) (radialForce αG lam f i) := by
  constructor
  · intro hs i hi φ hφ h₁ h₂
    have hz : ∀ j, j ∉ s → single i φ j = 0 := by
      intro j hj
      have hn : j ≠ i := fun h => hj (h.symm ▸ hi)
      simp [single, hn]
    exact (first_variation_single αG lam ha hab hf i hφ).unique
      (hs _ (regular_single hφ i) (fixed_single h₁ h₂ i) hz)
  · intro hw v hv he hz
    refine (first_variation_components αG lam ha hab hf hv).congr_deriv (sumFour_zero ?_)
    intro i
    by_cases hi : i ∈ s
    · exact hw i hi (v i) (hv i) (he i).1 (he i).2
    · simp [componentForm, hz i hi]

theorem stationaryIn_iff_euler (s : Set Coord) (αG lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Regular a b f) :
    StationaryIn s αG lam a b f ↔ ∀ r ∈ Ioo a b, ∀ i ∈ s, EulerComponent αG lam f r i := by
  rw [stationaryIn_iff_weak s αG lam ha hab.le hf]
  have h : ∀ i, WeakEL a b (radialMomentum αG f i) (radialForce αG lam f i) ↔
      ∀ r ∈ Ioo a b, EulerComponent αG lam f r i := by
    intro i
    rw [weak_iff_derivative hab (hf.cont_momentum ha αG i) (hf.cont_force ha αG lam i)]
    exact forall_congr' fun r => forall_congr' fun hr =>
      (euler_component_iff αG lam f (radial_ne ha (mem_Icc_of_Ioo hr)) i).symm
  exact ⟨fun hw r hr i hi => (h i).mp (hw i hi) r hr,
    fun he i hi => (h i).mpr fun r hr => he r hr i hi⟩

/-- Pełna równoważność w klasie C¹. Stacjonarność dostarcza istnienia
pochodnych pędów na przedziale otwartym. -/
theorem stationary_iff_euler (αG lam : ℝ) (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    Stationary αG lam a b f ↔ ∀ r ∈ Ioo a b, EulerLagrangeAt αG lam f r := by
  rw [stationary_univ, stationaryIn_iff_euler univ αG lam ha hab hf]
  exact ⟨fun h r hr i => h r hr i (mem_univ i), fun h r hr i _ => h r hr i⟩

theorem stationary_geometry_iff_euler (αG lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Regular a b f) :
    StationaryIn geometry αG lam a b f ↔ ∀ r ∈ Ioo a b,
      EulerComponent αG lam f r mass ∧ EulerComponent αG lam f r logA := by
  rw [stationaryIn_iff_euler geometry αG lam ha hab hf]
  simp [geometry]

theorem stationary_matter_iff_euler (αG lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Regular a b f) :
    StationaryIn matter αG lam a b f ↔ ∀ r ∈ Ioo a b,
      EulerComponent αG lam f r yangMills ∧ EulerComponent αG lam f r higgs := by
  rw [stationaryIn_iff_euler matter αG lam ha hab hf]
  simp [matter]

end SeedCore.V5.B4EY
