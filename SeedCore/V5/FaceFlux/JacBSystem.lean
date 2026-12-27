import SeedCore.V5.FaceFlux.JacBForce
import SeedCore.V5.YangMills.B1ModifiedHamilton

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.JacB

open SeedCore.V5.B1YM
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1Change
open SeedCore.V5.B1Restrict.Regular (C11)

/-! Testujemy dokładnie wymianę energii Wilsona na niezależne pole B.
Pozostają kanoniczne łącza, dynamiczny Higgs i fermiony JR z 36A.
Równania są tu zadane na poziomie wektora stycznego. Ich bilans energii
nie jest dowodem istnienia formy symplektycznej. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def removeWilson (U : Links n) : ℝ := -wilson U

theorem removeWilson_regular : C11 (removeWilson (n := n)) :=
  C11.of_two wilson_smooth.neg

theorem removeWilson_invariant : Invariant (removeWilson (n := n)) := by
  intro g U
  simp only [removeWilson, wilson, wilsonPlaquetteAction_gauge_invariant g.val g.unitary]

def total (c : Couplings) (s : Phase n) (B : Faces n) : ℝ :=
  energy c removeWilson s + faceEnergy B

theorem total_eq (c : Couplings) (s : Phase n) (B : Faces n) :
    total c s B = kinetic s.2 + spatial s.1.1 s.1.2.1 + quartic c s.1.2.1 +
      matter c s.1 + faceEnergy B := by
  unfold total energy hamiltonian potential bosonic removeWilson
  ring

def coupled (c : Couplings) (r : Side) (κ : ℝ) {s : Phase n} (hs : Physical s)
    (B : Faces n) : Variation n :=
  tangentVector c removeWilson s + (0, 0, faceForce r κ hs B)

theorem coupled_config (c : Couplings) (r : Side) (κ : ℝ) {s : Phase n} (hs : Physical s)
    (B : Faces n) : (coupled c r κ hs B).1 = s.2 := by simp [coupled, tangentVector]

/-- Znaki obu sprzężeń są powiązane bilansem mocy. Pochodna pełnej
energii jest zerowa przy każdej dopuszczalnej wartości pól. -/
theorem total_rate (c : Couplings) (r : Side) (κ : ℝ) {z : ℝ → Phase n} {B : ℝ → Faces n}
    {t : ℝ} (hs : Physical (z t))
    (hz : HasDerivAt z (velocity (z t) (coupled c r κ hs (B t))) t)
    (hb : HasDerivAt B (κ • curl r hs (z t).2.1) t) :
    HasDerivAt (fun u => total c (z u) (B u)) 0 t := by
  have he := differential c removeWilson_regular hz
  have hw (X : Variation n) : omega (z t) X X = 0 := by
    linarith [omega_skew (z t) X X]
  refine (he.add (faceEnergy_rate hb)).congr_deriv ?_
  rw [coupled, omega_add, hw, zero_add, omega_momentum, metric_comm]
  exact power_balance r κ hs (B t)

/-- Wkład do pochodnej testu Gaussa ma źródło wyłącznie w nowej sile. -/
theorem coupled_gauss (c : Couplings) (r : Side) (κ : ℝ) {s : Phase n} (hs : Physical s)
    (B : Faces n) (K : Scalar n) :
    omega s (coupled c r κ hs B) (gaugeGenerator hs K) =
      κ * facePair B (curl r hs (orbitMom s.1 hs.unitary K).1) := by
  rw [coupled, omega_skew, omega_add, omega_momentum, omega_skew _ _ (tangentVector _ _ _),
    gauge_zero c removeWilson_regular removeWilson_invariant hs K,
    metric_comm, faceForce_pair]
  simp [gaugeGenerator]

/-- Pochodne w jednej chwili, bez założenia rozwiązywalności równania
na przedziale. Wektor jest zawsze reprezentowany przez krzywą fizyczną. -/
def InitialRate (c : Couplings) (r : Side) (κ : ℝ) {s : Phase n} (hs : Physical s)
    (B : Faces n) (z : ℝ → Phase n) (b : ℝ → Faces n) : Prop :=
  z 0 = s ∧ b 0 = B ∧ (∀ t, Physical (z t)) ∧
    HasDerivAt z (velocity s (coupled c r κ hs B)) 0 ∧
    HasDerivAt b (κ • curl r hs s.2.1) 0

theorem initialRate_exists (c : Couplings) (r : Side) (κ : ℝ) {s : Phase n}
    (hs : Physical s) (B : Faces n) : ∃ z b, InitialRate c r κ hs B z b := by
  obtain ⟨z, he, hu, hd⟩ := velocity_curve hs (coupled c r κ hs B)
  exact ⟨z, (fun t : ℝ => B + t • (κ • curl r hs s.2.1)), he, by simp, hu, hd,
    affine_path_rate _ _⟩

end SeedCore.V5.JacB
