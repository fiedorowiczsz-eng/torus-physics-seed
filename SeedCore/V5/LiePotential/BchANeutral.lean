import SeedCore.V5.LiePotential.BchAHamiltonian
import SeedCore.V5.YangMills.B1YMSpinData
import SeedCore.V5.YangMills.B1YMGauss

/-!
# Próba na danych z fermionami i zerowym zwartym więzem

Używamy jawnego dubletu Balanced z 36A. Każda jego składowa ma
gęstość 5 nawet po dowolnej zmianie ram. Źródło Gaussa jest zerowe,
a prąd w odpowiednim jednostkowym kierunku ma wartość 6.
To sprawdzenie danych, bez wnioskowania o ich późniejszym ruchu.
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

open SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
variable {n : Fin 3 → ℕ} {q : ℝ} {g k : Gauge n}

def population (k : Gauge n) : DoubletField n := moveSpin k (fun _ => Balanced.spin)

theorem population_charge (k : Gauge n) (x : Sites n) : charge (population k x) = 0 := by
  have he : charge Balanced.spin = 0 := by
    apply color_ext
    intro K
    rw [charge_pair,Balanced.iso_trace,traceless]
    simp [trPair]
  change charge (isoActSpinor (k.val x) Balanced.spin) = 0
  rw [charge_gauge (k.unitary x),he]
  apply Subtype.ext
  simp [adj]

theorem population_density (k : Gauge n) (x : Sites n) (i : Fin 2) :
    diracDensity (population k x i) = 5 := by
  have he := congrArg Complex.re (congrFun (congrFun (k.unitary x).2 i) i)
  simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at he
  change diracDensity (isoActSpinor (k.val x) Balanced.spin i) = 5
  norm_num [actSpinor_apply,Balanced.spin,diracDensity,normSq,norm_mul]
  nlinarith

theorem population_move {m : Gauge n} (he : ∀ x, m.val x = g.val x * k.val x) :
    moveSpin g (population k) = population m := by
  funext x
  simp only [moveSpin,population,he,actSpinor_mul]

variable [∀ i, NeZero (n i)]

def NeutralCurrent (q : ℝ) (A : Potential n) (Ψ : DoubletField n) : Prop :=
  (∀ Φ : Scalar n, GaussLaw ((project q A,Φ,Ψ),0)) ∧ (∀ x, charge (Ψ x) = 0) ∧
  (∀ x i, diracDensity (Ψ x i) = 5) ∧
  (∀ (r : ℝ) (x : Sites n), ∃ K : Color, trPair K.val K.val = 1 ∧
    jrCurrent K.val r (project q A) Ψ 2 x = 6)

theorem neutral_on_pure {A : Potential n} (h : Lifts q k 0 A) :
    NeutralCurrent q A (population k) := by
  refine ⟨?_,population_charge k,population_density k,?_⟩
  · intro Φ x
    simp [gauss,covDivE,bracket,population_charge]
  intro r x
  refine ⟨adj (k.unitary x) Balanced.axis,?_,?_⟩
  · have hu : trPair Balanced.axis.val Balanced.axis.val = 1 := by
      rw [trPair,Balanced.axis_sq]
      norm_num [Matrix.trace_fin_two]
    exact (trPair_conjugate (k.unitary x) _ _).trans hu
  · have h0 : project q (0 : Potential n) = fun _ _ => 1 := by
      funext i y
      simp [project,link_zero]
    rw [Lifts,h0] at h
    rw [h]
    exact (jrCurrent_gauge Balanced.axis.val r (fun _ _ => 1) (fun _ => Balanced.spin)
      k.val k.unitary 2 x).trans (Balanced.link_value r x)

theorem projected_gauss {A B : Potential n} (hl : Lifts q g A B)
    {Φ : Scalar n} {Ψ : DoubletField n} {p : Mom n}
    (h : GaussLaw ((project q A,Φ,Ψ),p)) :
    GaussLaw ((project q B,moveHiggs g Φ,moveSpin g Ψ),gaugeMom g p) := by
  rw [Lifts] at hl
  rw [hl]
  exact h.gauge_transform g

end SeedCore.V5.BchA
