import SeedCore.V5.LiePotential.BchAAxes
import SeedCore.V5.LiePotential.BchAField
import SeedCore.V5.YangMills.B1RestrictNoGo

/-!
# Lokalna symetria osiowa i nieograniczony strumień

Na potencjałach rzeczywistych działa addytywna grupa h. Na łączach i
materii są to obroty U(1) wokół Hᵤ. Wybór reprezentantów kątów zmienia
rzeczywisty gradient, chociaż nie zmienia rotacji ani energii.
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

open SeedCore.L4_DiracWilsonMaxwell SeedCore.L4_DiracWilsonConservation
open SeedCore.V5.B1Restrict (axis_self emEnergy_faces linkPair spike spike_flux)
variable {n : Fin 3 → ℕ} {u : SeedPair}

def axialField (u : SeedPair) (A : LinkArray n) : Potential n :=
  fun i x => A i x • fromSeed u

theorem project_axis (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    project q (axialField u A) = embed u q A :=
  funext fun _ => funext fun _ => link_axis hu _ _

theorem axial_field_range (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0) (U : Links n) :
    (∃ A : LinkArray n, project q (axialField u A) = U) ↔
      ∀ a x, IsSU2Mat (U a x) ∧ U a x * blochHiggs u * (U a x)ᴴ = blochHiggs u := by
  simp only [project_axis hu]
  constructor
  · rintro ⟨A,rfl⟩
    exact embed_stabilizes hu q A
  · exact embed_surjective hu hq U

def axialGauge (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) : Gauge n :=
  ⟨residual u q h, fun x => (residual_stabilizes hu q h x).1⟩

theorem axial_gauge_range (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0) (g : Gauge n) :
    (∃ h : Sites n → ℝ, axialGauge hu q h = g) ↔
      ∀ x, g.val x * blochHiggs u * (g.val x)ᴴ = blochHiggs u := by
  constructor
  · rintro ⟨h,rfl⟩ x
    exact (residual_stabilizes hu q h x).2
  · intro hg
    obtain ⟨h,hh⟩ := residual_surjective hu hq g.val (fun x => ⟨g.property x,hg x⟩)
    exact ⟨h, Subtype.ext hh⟩

theorem axial_gauge_add (hu : normSq u = 1) (q : ℝ) (h k : Sites n → ℝ) (x : Sites n) :
    (axialGauge hu q (h+k)).val x =
      (axialGauge hu q h).val x * (axialGauge hu q k).val x := by
  simp only [axialGauge, SeedCore.L5_HopfEmbedding.residual, Pi.add_apply, hopf_add hu, mul_add, neg_add]

theorem axial_length (hu : normSq u = 1) (t : ℝ) :
    trPair (t • fromSeed u).val (t • fromSeed u).val = t ^ 2 := by
  have he : trPair (fromSeed u).val (fromSeed u).val = 1 := axis_self hu
  rw [Submodule.coe_smul, trPair_smul_left, trPair_smul, he, mul_one, sq]

variable [∀ i, NeZero (n i)]

theorem curl_axis (u : SeedPair) (A : LinkArray n) (i j : Fin 3) (x : Sites n) :
    curl (axialField u A) i j x = flux A i j x • fromSeed u := by
  apply Subtype.ext
  ext p r : 2
  simp only [curl, axialField, flux, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

theorem energy_axis (hu : normSq u = 1) (A : LinkArray n) :
    energy (axialField u A) = emEnergy A 0 := by
  rw [emEnergy_faces]
  simp only [energy, curl_axis, axial_length hu, linkPair, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_div, zero_add]

theorem axial_shift_add (h k : Sites n → ℝ) (A : LinkArray n) :
    gaugeLinks (h+k) A = gaugeLinks h (gaugeLinks k A) := by
  funext i x
  simp only [gaugeLinks, Pi.add_apply]
  ring

/-- Jedna tożsamość dla łączy, niezwiniętej rotacji i pełnej kwadratowej
energii magnetycznej. Nie wymaga q ≠ 0 ani ograniczenia kąta. -/
theorem axial_symmetry (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (A : LinkArray n) :
    Lifts q (axialGauge hu q h) (axialField u A) (axialField u (gaugeLinks h A)) ∧
    curl (axialField u (gaugeLinks h A)) = curl (axialField u A) ∧
    energy (axialField u (gaugeLinks h A)) = energy (axialField u A) := by
  constructor
  · rw [Lifts, project_axis hu, project_axis hu]
    exact (embed_gauge hu q h A).symm
  constructor
  · funext i j x
    rw [curl_axis, curl_axis, flux_gauge_invariant]
  · rw [energy_axis hu, energy_axis hu, emEnergy_gauge_invariant]

/-- Strumień o dowolnej zadanej wartości rzeczywistej, także po zmianie
cechowania i dla dowolnych rozmiarów pozostałych kierunków. -/
theorem arbitrary_flux (u : SeedPair) {a b : Fin 3} (hab : b ≠ a) (hb : 1 < n b)
    (r : ℝ) (h : Sites n → ℝ) :
    curl (axialField u (gaugeLinks h (spike a 0 r))) a b 0 = r • fromSeed u := by
  rw [curl_axis, flux_gauge_invariant, spike_flux hab hb]

end SeedCore.V5.BchA
