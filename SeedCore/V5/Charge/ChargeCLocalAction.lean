import SeedCore.V5.Charge.ChargeCPinning

/-!
# Lokalna faza ustalona przez transport w modelu Product

Jednakowy czynnik działa na wszystkich ośmiu amplitudach każdego
smaku. Sprawdzamy energię przy dowolnych potencjałach i w obu trybach
Yukawy. Jest to kierunek wystarczający kryterium jednoznaczności.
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

variable {ι : Type}

abbrev LocalAction (n : Fin 3 → ℕ) (ι : Type) :=
  Sites n → ℝ → Multiplet ι → Multiplet ι

variable {n : Fin 3 → ℕ}

def localPhase (d : Model ι) : LocalAction n ι :=
  fun _ t X i => phase (d.Q i) t • X i

def localFields (R : LocalAction n ι) (χ : Sites n → ℝ) (Ψ : ι → DoubletField n) :=
  siteMap (fun x => R x (χ x)) Ψ

theorem scalar_unitary (q t : ℝ) (X Y : IsoSpinor) :
    jrInner (phase q t • X) (phase q t • Y) = jrInner X Y := by
  simpa only [vector_formula,actSpinor_one] using (vector_product q).unitary t X Y

theorem onsite_phase (q t : ℝ) (b : Mode) (y : ℝ) (Φ : Color) (X : IsoSpinor) :
    jrInner (phase q t • X) (onsiteY b y Φ (phase q t • X)) =
      jrInner X (onsiteY b y Φ X) := by
  rw [onsiteY,onsiteY,onSpin_scale (mass_linear b),act_scale,smul_comm (y : ℂ),scalar_unitary]

variable [∀ a, NeZero (n a)]

theorem phase_matter (d : Model ι) (U : Links n) (Φ : Scalar n) (A : LinkArray n)
    (χ : Sites n → ℝ) (Ψ : ι → DoubletField n) (i : ι) :
    matterTerm d ((U,Φ),gaugeLinks χ A,localFields (localPhase d) χ Ψ) i =
      matterTerm d ((U,Φ),A,Ψ) i := by
  have he := product_energy_gauge d.c.m d.c.r 0 (d.Q i) (fun _ => 1)
    (fun _ => identity_su2) χ U A (asMatrices Φ) (Ψ i)
  have hu : nonAbelianGaugeTransform (fun _ => 1) U = U := by
    funext a x
    simp [nonAbelianGaugeTransform]
  rw [hu] at he
  simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,vector_formula,actSpinor_one] at he
  rw [matter_formula,matter_formula]
  simp only [localFields,siteMap,localPhase,onsite_phase]
  exact congrArg (· + _) he

variable [Fintype ι]

theorem local_phase_energy (d : Model ι) (U : Links n) (Φ : Scalar n) (A : LinkArray n)
    (χ : Sites n → ℝ) (Ψ : ι → DoubletField n) :
    vEnergy d ((U,Φ),gaugeLinks χ A,localFields (localPhase d) χ Ψ) =
      vEnergy d ((U,Φ),A,Ψ) := by
  simp only [vEnergy,bare,phase_matter]

/-- Warunek minimalny. Wystarczy zbadać działanie od A = 0 przy
ustalonym Φ, dowolnym polu materii i wszystkich fizycznych łączach U.
Nie zakładamy z góry prawa grupowego ani niezależności smaków. -/
structure LocalGaugeTest (d : Model ι) (Φ : Scalar n) (R : LocalAction n ι) : Prop where
  start : ∀ x X, R x 0 X = X
  energy : ∀ (χ : Sites n → ℝ) (U : Links n), (∀ a x, IsSU2Mat (U a x)) →
    ∀ Ψ : ι → DoubletField n,
      vEnergy d ((U,Φ),gaugeLinks χ 0,localFields R χ Ψ) = vEnergy d ((U,Φ),0,Ψ)

theorem local_phase_test (d : Model ι) (Φ : Scalar n) :
    LocalGaugeTest d Φ (localPhase d) := by
  refine ⟨fun _ X => ?_,fun χ U _ Ψ => local_phase_energy d U Φ 0 χ Ψ⟩
  funext i
  rw [localPhase,(phase_character _).start,one_smul]

end SeedCore.V5.ChargeC
