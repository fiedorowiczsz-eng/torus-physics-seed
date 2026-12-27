import SeedCore.V5.Charge.ChargeCProduct

/-!
# Dopuszczone działanie lokalne i transport

Jedna kopia ma jeden wspólny ładunek. Mnożymy macierz transportu
przez sprzężenie gridLink, zgodnie ze znakiem w różnicy kowariantnej
L4. To nadal dwa niezależne pola łączy, z jednym operatorem materii.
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

def coupledMatrix (q : ℝ) (G : Mat2) (t : ℝ) : Mat2 := phase q t • G

theorem coupled_action (q : ℝ) (G : Mat2) (t : ℝ) (X : IsoSpinor) :
    isoActSpinor (coupledMatrix q G t) X = vectorRep q G t X := by
  rw [coupledMatrix, actSpinor_smul, vector_formula]

theorem coupled_unitary (q : ℝ) {G : Mat2} (hG : IsUnitaryMat G) (t : ℝ) :
    IsUnitaryMat (coupledMatrix q G t) := by
  constructor
  · rw [coupledMatrix, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hG.1,
      smul_smul, (phase_character q).unitary, one_smul]
  · rw [coupledMatrix, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hG.2,
      smul_smul, mul_comm, (phase_character q).unitary, one_smul]

theorem coupled_higgs (q : ℝ) (G : Mat2) (t : ℝ) (Φ : Mat2) :
    coupledMatrix q G t * Φ * (coupledMatrix q G t)ᴴ = G * Φ * Gᴴ := by
  rw [coupledMatrix, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_comm, (phase_character q).unitary, one_smul]

theorem phase_shift (q a s t : ℝ) :
    star (phase q (a + (t-s))) = phase q s * star (phase q a) * star (phase q t) := by
  have hn : phase q (-s) = star (phase q s) := by
    rw [phase, phase, mul_neg, phase_neg]
  rw [sub_eq_add_neg, (phase_character q).add, (phase_character q).add, hn,
    star_mul', star_mul', star_star]
  ring

variable {n : Fin 3 → ℕ}

def productLinks (q : ℝ) (U : NonAbelianLinks n 2) (A : LinkArray n) : NonAbelianLinks n 2 :=
  fun a x => star (gridLink q A a x) • U a x

theorem product_zero_charge (U : NonAbelianLinks n 2) (A : LinkArray n) :
    productLinks 0 U A = U := by
  funext a x
  change star (phase 0 (A a x)) • U a x = _
  rw [phase_zero, star_one, one_smul]

theorem product_zero_field (q : ℝ) (U : NonAbelianLinks n 2) : productLinks q U 0 = U := by
  funext a x
  change star (phase q 0) • U a x = _
  rw [(phase_character q).start, star_one, one_smul]

variable [∀ a, NeZero (n a)]

theorem product_links_gauge (q : ℝ) (G : GaugeField n 2) (χ : Sites n → ℝ)
    (U : NonAbelianLinks n 2) (A : LinkArray n) :
    productLinks q (nonAbelianGaugeTransform G U) (gaugeLinks χ A) =
      nonAbelianGaugeTransform (fun x => coupledMatrix q (G x) (χ x)) (productLinks q U A) := by
  funext a x
  change star (phase q (A a x + (χ (after a x) - χ x))) •
    (G x * U a x * (G (after a x))ᴴ) =
      (phase q (χ x) • G x) * (star (phase q (A a x)) • U a x) *
        (phase q (χ (after a x)) • G (after a x))ᴴ
  rw [phase_shift, conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]
  congr 1
  ring

/-- Pełna lokalna kowariancja operatora jednego gatunku, włącznie
z niezerową Yukawą, dla dowolnych rzeczywistych potencjałów. -/
theorem product_jr_covariance (m r g q : ℝ) (G : GaugeField n 2)
    (hG : ∀ x, IsSU2Mat (G x)) (χ : Sites n → ℝ)
    (U : NonAbelianLinks n 2) (A : LinkArray n) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) :
    jrDiracH m r g (productLinks q (nonAbelianGaugeTransform G U) (gaugeLinks χ A))
      (fun y => G y * Φ y * (G y)ᴴ) (fun y => vectorRep q (G y) (χ y) (Ψ y)) x =
    vectorRep q (G x) (χ x) (jrDiracH m r g (productLinks q U A) Φ Ψ x) := by
  have hc (y : Sites n) : IsUnitaryMat (coupledMatrix q (G y) (χ y)) :=
    coupled_unitary q ⟨(hG y).1,(hG y).2.1⟩ _
  rw [product_links_gauge]
  simpa only [coupled_higgs, coupled_action] using
    jrDiracH_su2_gauge_covariant m r g _ hc (productLinks q U A) Φ Ψ x

theorem product_energy_gauge (m r g q : ℝ) (G : GaugeField n 2)
    (hG : ∀ x, IsSU2Mat (G x)) (χ : Sites n → ℝ)
    (U : NonAbelianLinks n 2) (A : LinkArray n) (Φ : Sites n → Mat2) (Ψ : DoubletField n) :
    jrEnergy m r g (productLinks q (nonAbelianGaugeTransform G U) (gaugeLinks χ A))
      (fun y => G y * Φ y * (G y)ᴴ) (fun y => vectorRep q (G y) (χ y) (Ψ y)) =
    jrEnergy m r g (productLinks q U A) Φ Ψ := by
  unfold jrEnergy
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [product_jr_covariance m r g q G hG]
  simp only [← coupled_action, jrInner_unitary (coupled_unitary q ⟨(hG x).1,(hG x).2.1⟩ (χ x))]

end SeedCore.V5.ChargeC
