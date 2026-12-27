import SeedCore.V5.Charge.ChargeCVariation

/-!
# Pełny test lokalnej symetrii rzeczywistej energii Product

Na każdym torusie o co najmniej dwóch punktach dopuszczamy dowolne
surjekcje w poszczególnych węzłach. Zakładamy zachowanie liczby JR
i zachowanie formy symplektycznej przez różniczkę w zerze. Liniowość,
unitarność i komutowanie z kolorem są wnioskami z tych założeń i samej
energii przy zerowym potencjale abelowym.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model Unit}
variable {F : Sites n → IsoSpinor → IsoSpinor} {T : Sites n → Internal}

def FibreInvariance (d : Model Unit) (F : Sites n → IsoSpinor → IsoSpinor) : Prop :=
  ∀ (Φ : Scalar n) (U : Links n), (∀ a x, IsSU2Mat (U a x)) → ∀ Ψ : DoubletField n,
    vEnergy d ((U,Φ),0,fun _ x => F x (Ψ x)) = vEnergy d ((U,Φ),0,fun _ => Ψ)

/-- Wersja przy jednym, dowolnym Φ. F wolno zależeć od Φ, lecz musi
być to samo, gdy zmienia się U. -/
theorem fibre_at_background {x y : Sites n} (hxy : x ≠ y) (Φ : Scalar n)
    (ho : ∀ z, Function.Surjective (F z)) (hn : ∀ z X, jrDensity (F z X) = jrDensity X)
    (hs : ∀ z, CanonicalAtZero (F z))
    (he : ∀ U : Links n, (∀ a z, IsSU2Mat (U a z)) → ∀ Ψ : DoubletField n,
      vEnergy d ((U,Φ),0,fun _ z => F z (Ψ z)) = vEnergy d ((U,Φ),0,fun _ => Ψ))
    (z : Sites n) : ColourEquivariant (F z) ∧ (∃! L : Internal, ∀ X, L X = F z X) := by
  have hu := (product_family he).unitary hxy ho hn hs
  exact ⟨product_energy_colour d 0 Φ ho hu
    (fun _ hm => he _ (probe_su2 n 0 hm.physical)) z,linear_of_unitary (ho z) (hu z)⟩

theorem single_energy_op (d : Model Unit) (U : Links n) (Φ : Scalar n) (Ψ : DoubletField n) :
    vEnergy d ((U,Φ),0,fun _ => Ψ) = bosonic d.c (U,Φ,0) +
      d.weight * spinPair Ψ (op d.mode d.c.m d.c.r (d.y ()) U Φ Ψ) := by
  simp only [vEnergy,bare,Fintype.sum_unique,matterTerm,spinH,linksAt,parallel_product,
    product_zero_field,spinPair]

/-- Kryterium dla operatorów liniowych. Dotyczy też torusa jednopunktowego. -/
theorem linear_fibre_iff
    (ho : ∀ z, Function.Surjective (T z))
    (hu : ∀ z X Z, jrInner (T z X) (T z Z) = jrInner X Z) :
    FibreInvariance d (fun x => T x) ↔
      SiteSymmetry (massOp d.mode) d.c.m d.c.r (d.y ()) T := by
  constructor
  · intro he
    apply pointwise_iff.mp
    intro U hU Φ hΦ Ψ x
    let V : Scalar n := fun z => ⟨Φ z,hΦ z⟩
    have hc := product_family (he V) U hU
    exact congrFun (fibre_gradient ho hu
      (F := fun W => jrEnergy d.c.m d.c.r 0 U (asMatrices V) W + onsiteSum d V W)
      (H := op d.mode d.c.m d.c.r (d.y ()) U V) (product_rate d U V) hc Ψ) x
  · intro h Φ U hU Ψ
    have ht : op d.mode d.c.m d.c.r (d.y ()) U Φ (fun z => T z (Ψ z)) =
        fun z => T z (op d.mode d.c.m d.c.r (d.y ()) U Φ Ψ z) :=
      funext fun z => (h.2 U hU (asMatrices Φ) (fun u => (Φ u).property) Ψ z).symm
    rw [single_energy_op,single_energy_op,ht]
    simp only [spinPair,hu]

/-- Postać hipotez bez przyjmowania liniowości ani zachowania
iloczynu skalarnego pomiędzy różnymi punktami przestrzeni spinorów. -/
structure FibreSymmetry (d : Model Unit) (F : Sites n → IsoSpinor → IsoSpinor) : Prop where
  onto : ∀ x, Function.Surjective (F x)
  number : ∀ x X, jrDensity (F x X) = jrDensity X
  area : ∀ x, CanonicalAtZero (F x)
  energy : FibreInvariance d F

omit [∀ a, NeZero (n a)] in
theorem linear_onto {L : Internal} (hu : ∀ X Z, jrInner (L X) (L Z) = jrInner X Z) :
    Function.Surjective L := by
  apply LinearMap.surjective_of_injective
  intro X Y he
  apply inner_separates
  intro Z
  rw [← hu,← hu Z Y,he]

omit [∀ a, NeZero (n a)] in
theorem linear_area {L : Internal} (hu : ∀ X Z, jrInner (L X) (L Z) = jrInner X Z) :
    CanonicalAtZero L := by
  have hd : fderiv ℝ L 0 = (L.restrictScalars ℝ).toContinuousLinearMap :=
    (L.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.fderiv
  intro X Z
  rw [hd]
  change 2 * (jrInner (L X) (L Z)).im = _
  rw [hu]

theorem fibre_symmetry_iff {x y : Sites n} (hxy : x ≠ y) :
    FibreSymmetry d F ↔ ∃ T : Sites n → Internal,
      (∀ z X, T z X = F z X) ∧ (∀ z X Z, jrInner (T z X) (T z Z) = jrInner X Z) ∧
      SiteSymmetry (massOp d.mode) d.c.m d.c.r (d.y ()) T := by
  constructor
  · intro h
    have hu := (product_family (h.energy 0)).unitary hxy h.onto h.number h.area
    choose S hs using fun z => (linear_of_unitary (h.onto z) (hu z)).exists
    have he : (fun z => (S z : IsoSpinor → IsoSpinor)) = F := funext fun z => funext (hs z)
    have ho (z : Sites n) : Function.Surjective (S z) := by
      rw [show (S z : IsoSpinor → IsoSpinor) = F z from funext (hs z)]
      exact h.onto z
    have hS (z : Sites n) (X Z : IsoSpinor) : jrInner (S z X) (S z Z) = jrInner X Z := by
      rw [hs,hs,hu]
    refine ⟨S,hs,hS,(linear_fibre_iff ho hS).mp ?_⟩
    rw [he]
    exact h.energy
  · rintro ⟨S,hs,hu,h⟩
    have he : F = fun z => (S z : IsoSpinor → IsoSpinor) := (funext fun z => funext (hs z)).symm
    rw [he]
    have ho (z : Sites n) := linear_onto (hu z)
    refine ⟨ho,?_,fun z => linear_area (hu z),(linear_fibre_iff ho hu).mpr h⟩
    intro z X
    exact Complex.ofReal_injective (by rw [← jrInner_self,← jrInner_self,hu])

end SeedCore.V5.ChargeC
