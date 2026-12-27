import SeedCore.V5.Charge.ChargeCEnergy
import SeedCore.V5.Charge.ChargeCHiggs
import SeedCore.V5.Charge.ChargeCMoment
import SeedCore.V5.Charge.ChargeCTransport

/-!
# Architektura III w klasie standardowego dubletu JR

Dane wejściowe są własnościami reprezentacji, energii i momentu.
Nie zakładamy skalarności generatora, rozdzielenia skoków, żadnej
konkretnej postaci sprzężenia dla a ≠ 0, ani braku arbitralnie dużych
strumieni. Drugi czynnik zachowuje pole łączy SU(2) i działa na
jednym rzeczywistym tryplecie Higgsa. Jedna reprezentacja włókna
jest stosowana w każdym węźle.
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
open SeedCore.V5.B1YM (Color)

structure HiggsAction (B : ℝ → Color → Color) : Prop where
  start : ∀ A, B 0 A = A
  add : ∀ s t A, B (s+t) A = B s (B t A)
  commute : ∀ t, AdjointEquivariant (B t)
  length : ∀ t, PreservesLength (B t)

theorem HiggsAction.fixed {B : ℝ → Color → Color} (h : HiggsAction B) (t : ℝ)
    (Φ : Color) : B t Φ = Φ := adjoint_neutral h.start h.add h.commute h.length t Φ

abbrev Energy (n : Fin 3 → ℕ) :=
  NonAbelianLinks n 2 → LinkArray n → (Sites n → Color) → DoubletField n → ℝ

/-- Warunki konieczne dla standardowej lokalnej energii. W zerowym
potencjale abelowym dozwolony jest dowolny dodatek niezależny od materii.
Z pełnego cechowania wystarcza tu niezmienniczość względem czynnika ℝ. -/
structure StandardEnergy {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (m r g : ℝ)
    (A : ProductRep) (B : ℝ → Color → Color) (F : Energy n) : Prop where
  at_zero : ∀ U : NonAbelianLinks n 2, (∀ a x, IsSU2Mat (U a x)) →
    ∀ Φ : Sites n → Color, ∃ d : ℝ, ∀ Ψ : DoubletField n,
    F U 0 Φ Ψ = d + jrEnergy m r g U (fun x => (Φ x).val) Ψ
  local_invariance : ∀ U : NonAbelianLinks n 2, (∀ a x, IsSU2Mat (U a x)) →
    ∀ (a : LinkArray n) (Φ : Sites n → Color) (Ψ : DoubletField n) (χ : Sites n → ℝ),
    F U (gaugeLinks χ a) (fun x => B (χ x) (Φ x)) (fun x => A 1 (χ x) (Ψ x)) = F U a Φ Ψ

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {m r g : ℝ} {A : ProductRep} {B : ℝ → Color → Color} {F : Energy n}

theorem StandardEnergy.symmetry (hF : StandardEnergy m r g A B F) (hB : HiggsAction B)
    (t : ℝ) : EnergySymmetry n m r g (A 1 t) := by
  intro U hU Φ hΦ Ψ
  let V : Sites n → Color := fun x => ⟨Φ x,hΦ x⟩
  have he := hF.local_invariance U hU 0 V Ψ (fun _ => t)
  have hz : gaugeLinks (fun _ : Sites n => t) 0 = 0 := by
    funext a x
    simp [gaugeLinks]
  obtain ⟨d,hd⟩ := hF.at_zero U hU V
  simp only [hz,hB.fixed,hd] at he
  exact add_left_cancel he

/-- Żadne założenie o postaci operatora dla a ≠ 0 nie jest potrzebne. -/
theorem StandardEnergy.normal (hF : StandardEnergy m r g A B F) (hA : ProductAction A)
    (hB : HiggsAction B) (t : ℝ) : NormalForm m r g (A 1 t) :=
  (energy_symmetry_iff hA t).mp (hF.symmetry hB t)

theorem StandardEnergy.unique_charge (hF : StandardEnergy m r g A B F)
    (hA : ProductAction A) (hB : HiggsAction B) (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0) :
    ∃! q : ℝ, (∀ G, IsSU2Mat G → ∀ t X, A G t X = phase q t • isoActSpinor G X) ∧
      Generates (A 1) (chiral (q : ℂ) (q : ℂ)) := by
  obtain ⟨q,⟨he,hq⟩,_⟩ := hA.real.scalar_generator (hF.normal hA hB) hnd
  refine ⟨q,⟨fun G hG t X => ?_,hq⟩,?_⟩
  · rw [hA.factor hG, he, chiralAction, chiral_same]
  · intro d hd
    exact Complex.ofReal_injective (chiral_unique (hd.2.unique hq)).1

/-- Kowariancja na pojedynczej krawędzi. Wartości parametru na obu
końcach są niezależne. Na pętli długości jeden jest to dodatkowa
hipoteza, nie konsekwencja stałego cechowania. -/
def EdgeCovariant (R : ℝ → Internal) (D : ℝ → IsoSpinor → IsoSpinor) : Prop :=
  ∀ a s t X, D (a + (t-s)) (R t X) = R s (D a X)

omit [∀ a, NeZero (n a)] in
theorem edge_constant {R : ℝ → Internal} (hr : ∀ t X, R t X = X)
    {D : ℝ → IsoSpinor → IsoSpinor} (hD : EdgeCovariant R D) (a : ℝ) :
    D a = D 0 := by
  funext X
  simpa only [hr, sub_zero, zero_add] using hD 0 0 a X

/-- Główne twierdzenie. Można dopuścić dowolne lokalne funkcje momentu
z zerową całkowitą stałą. Zerowe tło w każdym węźle wystarcza. -/
theorem architectureIII_no_go (hA : ProductAction A) (hB : HiggsAction B)
    (hF : StandardEnergy m r g A B F) (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0)
    {Q : Internal} (hg : Generates (A 1) Q)
    {ρ : Sites n → IsoSpinor → ℝ} (hρ : ∀ x, MatterMoment Q (ρ x))
    (hbg : (∑ x, ρ x 0) = 0) {Ψ : DoubletField n} {E : LinkArray n}
    (hG : ∀ x, divergence E x = ρ x (Ψ x)) :
    Ψ = 0 ∨ (Q = 0 ∧ (∀ t X, A 1 t X = X) ∧
      ∀ D, EdgeCovariant (A 1) D → ∀ a, D a = D 0) := by
  obtain ⟨q,⟨he,hq⟩,_⟩ := hA.real.scalar_generator (hF.normal hA hB) hnd
  have eq := hg.unique hq
  have hh : HermitianCharge Q := by rw [eq]; exact chiral_hermitian q q
  have ht := gauss_with_constants hρ hh hG
  rw [hbg, add_zero, eq] at ht
  simp only [scalar_density, ← Finset.mul_sum] at ht
  rcases mul_eq_zero.mp ht with hz | hz
  · have hr (t : ℝ) (X : IsoSpinor) : A 1 t X = X := by
      rw [he,hz,chiral_trivial]
    right
    refine ⟨?_,hr,fun _ hD => edge_constant hr hD⟩
    rw [eq, hz]
    exact LinearMap.ext (by intro X; simp [chiral_same])
  · left
    by_contra hn
    exact (ne_of_gt (jrTotalNorm_pos hn)) hz

/-- Świadek niesprzeczności założeń o energii dla każdego q. -/
theorem product_standard (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r g q : ℝ) :
    StandardEnergy (n := n) m r g (vectorRep q) (fun _ V => V)
      (fun U a Φ Ψ => jrEnergy m r g (productLinks q U a) (fun x => (Φ x).val) Ψ) := by
  constructor
  · intro U _ Φ
    exact ⟨0,fun Ψ => by rw [product_zero_field, zero_add]⟩
  · intro U _ a Φ Ψ χ
    have hu : nonAbelianGaugeTransform (fun _ => 1) U = U := by
      funext i x
      simp [nonAbelianGaugeTransform]
    have hΦ : (fun y => (1 : Mat2) * (Φ y).val * (1 : Mat2)ᴴ) =
        (fun y => (Φ y).val) := by
      funext y
      simp
    have he := product_energy_gauge (n := n) m r g q (fun _ => 1)
      (fun _ => identity_su2) χ U a (fun x => (Φ x).val) Ψ
    rw [hu,hΦ] at he
    exact he

end SeedCore.V5.ChargeC
