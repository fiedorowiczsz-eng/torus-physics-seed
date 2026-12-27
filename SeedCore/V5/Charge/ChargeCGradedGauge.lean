import SeedCore.V5.Charge.ChargeCSpectral

/-!
# Lokalna kowariancja rozszczepionego transportu

Po obu stronach łącza mogą występować różne rozkłady na sektory.
Kowariancję sprawdzamy dla niezależnych parametrów G i χ w każdym
węźle i dla dowolnego potencjału rzeczywistego.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

variable {Y : DiracSpinor → DiracSpinor}

theorem colour_yukawa (hy : SpinLinear Y) (q : ℝ) {G : Mat2} (hg : IsSU2Mat G)
    (t : ℝ) (Φ : Mat2) (X : IsoSpinor) :
    isoActSpinor (G * Φ * Gᴴ) (onSpin Y (vectorRep q G t X)) =
      vectorRep q G t (isoActSpinor Φ (onSpin Y X)) := by
  rw [vector_formula,vector_formula,onSpin_scale hy,onSpin_comm hy,act_scale,
    ← actSpinor_mul,← actSpinor_mul,Matrix.mul_assoc (G * Φ),hg.1,Matrix.mul_one]

theorem vector_full_pair (q : ℝ) {G : Mat2} (hg : IsSU2Mat G) (t : ℝ) (X Z : IsoSpinor) :
    jrInner (vectorRep q G t X) (vectorRep q G t Z) = jrInner X Z := by
  rw [← coupled_action,← coupled_action,
    jrInner_unitary (coupled_unitary q ⟨hg.1,hg.2.1⟩ t)]

theorem Grading.full_pair {Q : Internal} (h : Grading Q) (q : ℝ) {G : Mat2}
    (hg : IsSU2Mat G) (t : ℝ) (X Z : IsoSpinor) :
    jrInner (gradedRep Q q G t X) (gradedRep Q q G t Z) = jrInner X Z := by
  rw [← h.pair,h.positive,h.positive,h.negative,h.negative,vector_full_pair _ hg,
    vector_full_pair _ hg,h.pair]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ} {Q : Sites n → Internal}

theorem vector_full_covariance (hy : SpinLinear Y) (m r g q : ℝ) (G : GaugeField n 2)
    (hG : ∀ x, IsSU2Mat (G x)) (χ : Sites n → ℝ) (U : Links n) (A : LinkArray n)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) :
    fullH Y m r g (productLinks q (nonAbelianGaugeTransform G U) (gaugeLinks χ A))
      (fun z => G z * Φ z * (G z)ᴴ) (fun z => vectorRep q (G z) (χ z) (Ψ z)) x =
    vectorRep q (G x) (χ x) (fullH Y m r g (productLinks q U A) Φ Ψ x) := by
  rw [fullH,fullH,product_jr_covariance _ _ _ _ G hG,colour_yukawa hy q (hG x),
    map_add,map_smul]

theorem graded_covariance (h : SiteBlocks Y m r g Q) (hy : SpinLinear Y)
    (hg : ∀ x, Grading (Q x)) (q : ℝ) (G : GaugeField n 2) (hG : ∀ x, IsSU2Mat (G x))
    (χ : Sites n → ℝ) (U : Links n) (A : LinkArray n) (Φ : Sites n → Mat2)
    (hΦ : ∀ x, IsSu2Alg (Φ x)) (Ψ : DoubletField n) (x : Sites n) :
    gradedH Y m r g q Q (nonAbelianGaugeTransform G U) (gaugeLinks χ A)
      (fun z => G z * Φ z * (G z)ᴴ) (fun z => gradedRep (Q z) q (G z) (χ z) (Ψ z)) x =
    gradedRep (Q x) q (G x) (χ x) (gradedH Y m r g q Q U A Φ Ψ x) := by
  obtain ⟨hp,hn⟩ := graded_output h hy hg q U A Φ hΦ Ψ x
  have ep : spectralField Q (fun z => gradedRep (Q z) q (G z) (χ z) (Ψ z)) =
      fun z => vectorRep q (G z) (χ z) (spectralField Q Ψ z) :=
    funext fun z => (hg z).positive q (G z) (χ z) (Ψ z)
  have en : spectralField (-Q) (fun z => gradedRep (Q z) q (G z) (χ z) (Ψ z)) =
      fun z => vectorRep (-q) (G z) (χ z) (spectralField (-Q) Ψ z) :=
    funext fun z => (hg z).negative q (G z) (χ z) (Ψ z)
  rw [graded_apply (Q x),hp,hn,gradedH,ep,en,vector_full_covariance hy _ _ _ _ G hG,
    vector_full_covariance hy _ _ _ _ G hG]

def gradedEnergy (Y : DiracSpinor → DiracSpinor) (m r g q : ℝ) (Q : Sites n → Internal)
    (U : Links n) (A : LinkArray n) (Φ : Sites n → Mat2) (Ψ : DoubletField n) : ℝ :=
  spinPair Ψ (gradedH Y m r g q Q U A Φ Ψ)

theorem graded_energy_gauge (h : SiteBlocks Y m r g Q) (hy : SpinLinear Y)
    (hg : ∀ x, Grading (Q x)) (q : ℝ) (G : GaugeField n 2) (hG : ∀ x, IsSU2Mat (G x))
    (χ : Sites n → ℝ) (U : Links n) (A : LinkArray n) (Φ : Sites n → Mat2)
    (hΦ : ∀ x, IsSu2Alg (Φ x)) (Ψ : DoubletField n) :
    gradedEnergy Y m r g q Q (nonAbelianGaugeTransform G U) (gaugeLinks χ A)
      (fun z => G z * Φ z * (G z)ᴴ) (fun z => gradedRep (Q z) q (G z) (χ z) (Ψ z)) =
    gradedEnergy Y m r g q Q U A Φ Ψ := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [graded_covariance h hy hg q G hG χ U A Φ hΦ,(hg x).full_pair _ (hG x)]

end SeedCore.V5.ChargeC
