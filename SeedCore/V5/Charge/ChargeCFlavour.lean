import SeedCore.V5.Charge.ChargeCTransport
import SeedCore.V5.Charge.ChargeCGauss

/-!
# Dwa smaki dwóch pełnych dubletów

Smak pierwszy ma ładunek −q na obu liniach, drugi +q na obu.
Jest to reprezentacja iloczynu prostego i dwa bloki kowariantnego JR na
tych samych polach. Nie wnioskujemy stąd o znikaniu prądu nieabelowego.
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
open SeedCore.L5_DiracMaxwellTwoSpecies

abbrev Flavour := IsoSpinor × IsoSpinor

def flavourRep (q : ℝ) (G : Mat2) (t : ℝ) (X : Flavour) : Flavour :=
  (vectorRep (-q) G t X.1, vectorRep q G t X.2)

theorem flavour_product (q : ℝ) {G H : Mat2} (hG : IsSU2Mat G) (hH : IsSU2Mat H)
    (s t : ℝ) (X : Flavour) :
    flavourRep q (G * H) (s+t) X = flavourRep q G s (flavourRep q H t X) :=
  Prod.ext ((vector_product (-q)).mul G H hG hH s t X.1)
    ((vector_product q).mul G H hG hH s t X.2)

theorem flavour_identity (q : ℝ) (X : Flavour) : flavourRep q 1 0 X = X := by
  exact Prod.ext ((vector_product (-q)).real.start X.1) ((vector_product q).real.start X.2)

theorem flavour_charges (q t : ℝ) (X : Flavour) :
    flavourRep q 1 t X = (phase (-q) t • X.1,phase q t • X.2) := by
  simp only [flavourRep,vector_formula,actSpinor_one]

theorem flavour_colour (q : ℝ) {G : Mat2} (hG : IsSU2Mat G) (X : Flavour) :
    flavourRep q G 0 X = (isoActSpinor G X.1,isoActSpinor G X.2) :=
  Prod.ext ((vector_product (-q)).fundamental G hG X.1)
    ((vector_product q).fundamental G hG X.2)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def flavourH (m r g q : ℝ) (U : NonAbelianLinks n 2) (A : LinkArray n)
    (Φ : Sites n → Mat2) (Ψ : Sites n → Flavour) (x : Sites n) : Flavour :=
  (jrDiracH m r g (productLinks (-q) U A) Φ (fun y => (Ψ y).1) x,
   jrDiracH m r g (productLinks q U A) Φ (fun y => (Ψ y).2) x)

/-- Żadnego ograniczenia amplitudy A, orientacji łączy ani pól Ψ. -/
theorem flavour_covariance (m r g q : ℝ) (G : GaugeField n 2) (hG : ∀ x, IsSU2Mat (G x))
    (χ : Sites n → ℝ) (U : NonAbelianLinks n 2) (A : LinkArray n)
    (Φ : Sites n → Mat2) (Ψ : Sites n → Flavour) (x : Sites n) :
    flavourH m r g q (nonAbelianGaugeTransform G U) (gaugeLinks χ A)
      (fun y => G y * Φ y * (G y)ᴴ) (fun y => flavourRep q (G y) (χ y) (Ψ y)) x =
    flavourRep q (G x) (χ x) (flavourH m r g q U A Φ Ψ x) :=
  Prod.ext (product_jr_covariance m r g (-q) G hG χ U A Φ (fun y => (Ψ y).1) x)
    (product_jr_covariance m r g q G hG χ U A Φ (fun y => (Ψ y).2) x)

def flavourGauss (q : ℝ) (Ψ : Sites n → Flavour) (E : LinkArray n) : Sites n → ℝ :=
  fun x => divergence E x -
    (chargeDensity (chiral ((-q : ℝ) : ℂ) ((-q : ℝ) : ℂ)) (Ψ x).1 +
      chargeDensity (chiral (q : ℂ) (q : ℂ)) (Ψ x).2)

theorem flavour_total (q : ℝ) (Ψ : Sites n → Flavour) (E : LinkArray n) :
    (∑ x, flavourGauss q Ψ E x) =
      q * ((∑ x, jrDensity (Ψ x).1) - ∑ x, jrDensity (Ψ x).2) := by
  simp only [flavourGauss, scalar_density, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, divergence_sum]
  ring

/-- Osadzenie dwóch pól Diraca jako dwóch niezależnych smaków.
Pojedynczy smak wykorzystuje jedną linię jedynie na tym wybranym włożeniu. -/
def splitFlavours (u : SeedPair) (P D : DiracField n) : Sites n → Flavour :=
  fun x => (mix u (P x) 0, mix u 0 (D x))

theorem flavour_gauss_split {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (P D : DiracField n) (E : LinkArray n) :
    flavourGauss q (splitFlavours u P D) E = twoSpeciesGauss q D P E := by
  have hz : diracDensity 0 = 0 := by simp [diracDensity,normSq]
  funext x
  simp only [flavourGauss, splitFlavours, scalar_density, jrDensity_mix hu, hz, twoSpeciesGauss]
  ring

omit [∀ a, NeZero (n a)] in
theorem flavour_gauge_split (u : SeedPair) (q : ℝ) (χ : Sites n → ℝ)
    (P D : DiracField n) (x : Sites n) :
    flavourRep q 1 (χ x) (splitFlavours u P D x) =
      splitFlavours u (gaugeSpinor (-q) χ P) (gaugeSpinor q χ D) x := by
  simp only [flavour_charges, splitFlavours, mix_smul, smul_zero]
  rfl

end SeedCore.V5.ChargeC
