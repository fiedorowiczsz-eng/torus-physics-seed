import SeedCore.V5.LiePotential.BchAAxial
import SeedCore.V5.LiePotential.BchAPlate

/-!
# Dokładny defekt energii łącznie z Higgsem i dubletem JR

Zachowujemy składniki modelu 36A i zastępujemy energię Wilsona energią
kwadratową rotacji potencjału. Dopuszczamy dowolny nowy pęd. Zera pędów
nie można wykorzystać do skompensowania dodatniej zmiany energii.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open SeedCore.L5_JRChiralReduction
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]

def fieldCost (c : Couplings) (U : Links n) (Φ : Scalar n) (Ψ : DoubletField n) : ℝ :=
  spatial U Φ + quartic c Φ + matter c (U,Φ,Ψ)

def total (q : ℝ) (c : Couplings) (A : Potential n) (Φ : Scalar n)
    (Ψ : DoubletField n) (p : Mom n) : ℝ :=
  kinetic p + energy A + fieldCost c (project q A) Φ Ψ

def moveHiggs (g : Gauge n) (Φ : Scalar n) : Scalar n :=
  fun x => adj (g.unitary x) (Φ x)

def moveSpin (g : Gauge n) (Ψ : DoubletField n) : DoubletField n :=
  fun x => isoActSpinor (g.val x) (Ψ x)

theorem cost_gauge (g : Gauge n) (c : Couplings) (U : Links n)
    (Φ : Scalar n) (Ψ : DoubletField n) :
    fieldCost c (nonAbelianGaugeTransform g.val U) (moveHiggs g Φ) (moveSpin g Ψ) =
      fieldCost c U Φ Ψ := by
  have hp := potential_gauge c g (U, Φ, Ψ)
  have hw : wilson (nonAbelianGaugeTransform g.val U) = wilson U := by
    simp only [wilson, wilsonPlaquetteAction_gauge_invariant g.val g.unitary]
  simp only [potential, bosonic, gaugeFields_apply, hw] at hp
  unfold fieldCost moveHiggs moveSpin
  linarith

theorem total_change {q : ℝ} {g : Gauge n} {A B : Potential n} (hl : Lifts q g A B)
    (c : Couplings) (Φ : Scalar n) (Ψ : DoubletField n) (p r : Mom n) :
    total q c B (moveHiggs g Φ) (moveSpin g Ψ) r - total q c A Φ Ψ p =
      energy B - energy A + (kinetic r - kinetic p) := by
  rw [Lifts] at hl
  rw [total, total, hl, cost_gauge]
  ring

theorem canonical_momentum_change {q : ℝ} {g : Gauge n} {A B : Potential n} (hl : Lifts q g A B)
    (c : Couplings) (Φ : Scalar n) (Ψ : DoubletField n) (p : Mom n) :
    total q c B (moveHiggs g Φ) (moveSpin g Ψ) (gaugeMom g p) - total q c A Φ Ψ p =
      energy B - energy A := by
  rw [total_change hl, kinetic, kinetic, metric_gauge, sub_self, add_zero]

/-- Żadne przekształcenie pędów nie uratuje całości na tej orbicie, nawet
gdy otrzymane pędy nie transformują się według reprezentacji dołączonej. -/
theorem full_gap {a b : Fin 3} (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    {t q : ℝ} (hp : 0 < t) (ht : t < Real.pi / 2) (hq : q ≠ 0)
    (c : Couplings) (Φ : Scalar n) (Ψ : DoubletField n)
    {B : Potential n} (hl : Lifts q (plateGauge a b t) 0 B) (r : Mom n) :
    total q c 0 Φ Ψ 0 <
      total q c B (moveHiggs (plateGauge a b t) Φ) (moveSpin (plateGauge a b t) Ψ) r := by
  have he := ((pure_gauge_gap hab ha hb hp ht hq).2 B hl).2.2
  rw [← sub_pos, total_change hl, energy_zero, sub_zero, kinetic, kinetic, map_zero,
    zero_div, sub_zero]
  exact add_pos_of_pos_of_nonneg he (div_nonneg (metric_nonneg r) (by norm_num))

/-- Na osi wystarczy rzeczywista zmiana potencjału przez gradient.
Pozostałe pola mogą być dowolne, obracamy je w zwykły sposób. -/
theorem full_axis (q : ℝ) (c : Couplings) {u : SeedPair} (hu : normSq u = 1)
    (h : Sites n → ℝ) (A : LinkArray n) (Φ : Scalar n) (Ψ : DoubletField n) (p : Mom n) :
    let g := axialGauge hu q h
    total q c (axialField u (gaugeLinks h A)) (moveHiggs g Φ) (moveSpin g Ψ) (gaugeMom g p) =
      total q c (axialField u A) Φ Ψ p := by
  obtain ⟨hl,_,he⟩ := axial_symmetry hu q h A
  exact sub_eq_zero.mp ((canonical_momentum_change hl c Φ Ψ p).trans (sub_eq_zero.mpr he))

end SeedCore.V5.BchA
