import SeedCore.V5.Charge.ChargeCForms

/-!
# Pełny operator na ustalonym torusie

Używamy oryginalnego jrDiracH z L5. Pomocniczy parametr Y pozwala
przeprowadzić jeden dowód także dla oryginalnego scalarYukawaH.
Warunek komutowania używa jednego wewnętrznego T w każdym węźle.
Pochodzi z podgrupy stałych parametrów lokalnego cechowania
iloczynu prostego, przy zerowym abelowym potencjale.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def fullH (Y : DiracSpinor → DiracSpinor) (m r g : ℝ)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) :
    IsoSpinor :=
  jrDiracH m r 0 U Φ Ψ x + (g : ℂ) • isoActSpinor (Φ x) (onSpin Y (Ψ x))

theorem full_axial (m r g : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) :
    fullH axial m r g U Φ Ψ x = jrDiracH m r g U Φ Ψ x := by
  rw [fullH, jrDiracH_hopping, jrDiracH_hopping]
  simp only [onsite, Complex.ofReal_zero, zero_smul, add_zero]
  abel

theorem full_beta (m r g : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) :
    fullH betaSpin m r g U Φ Ψ x = scalarYukawaH m r g U Φ Ψ x := by
  rw [fullH, ← onSpin_comm betaSpin_linear]
  rfl

theorem full_hopping (Y : DiracSpinor → DiracSpinor) (m r g : ℝ)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) :
    fullH Y m r g U Φ Ψ x = siteBlock Y m r g (Φ x) (Ψ x) +
      (2 : ℂ)⁻¹ • ∑ a : Fin 3,
        (isoActSpinor (U a x) (onSpin (hop r 1 a) (Ψ (after a x))) +
         isoActSpinor (U a (before a x))ᴴ (onSpin (hop r (-1) a) (Ψ (before a x)))) := by
  rw [fullH, jrDiracH_hopping]
  simp only [onsite, siteBlock, Complex.ofReal_zero, zero_smul, add_zero]
  abel

/-- Symetria całego operatora dla wszystkich fizycznych teł na tej samej
kracie. Nie wpisujemy tu osobnego warunku dla skoków ani dla masy. -/
def InternalSymmetry (n : Fin 3 → ℕ) [∀ a, NeZero (n a)]
    (Y : DiracSpinor → DiracSpinor) (m r g : ℝ) (T : Internal) : Prop :=
  ColourEquivariant T ∧ ∀ (U : NonAbelianLinks n 2), (∀ a x, IsSU2Mat (U a x)) →
    ∀ Φ : Sites n → Mat2, (∀ x, IsSu2Alg (Φ x)) →
    ∀ (Ψ : DoubletField n) (x : Sites n),
      T (fullH Y m r g U Φ Ψ x) = fullH Y m r g U Φ (fun y => T (Ψ y)) x

variable {Y : DiracSpinor → DiracSpinor} {m r g : ℝ} {T : Internal}

omit [∀ a, NeZero (n a)] in
/-- Liniowość zespolona rozszerza komutowanie na dowolną macierz łącza. -/
theorem equivariant_matrix (h : ColourEquivariant T) (M : Mat2) (X : IsoSpinor) :
    T (isoActSpinor M X) = isoActSpinor M (T X) := by
  rw [equivariant_spin h, equivariant_spin h, onSpin_comm (spin_linear _)]

theorem Blocks.full (h : Blocks Y m r g T) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, IsSu2Alg (Φ x)) (Ψ : DoubletField n) (x : Sites n) :
    T (fullH Y m r g U Φ Ψ x) = fullH Y m r g U Φ (fun y => T (Ψ y)) x := by
  rw [full_hopping, full_hopping, map_add, h.local_eq _ (hΦ x), map_smul, map_sum]
  simp only [map_add, equivariant_matrix h.colour, h.forward, h.backward]

theorem Blocks.symmetry (h : Blocks Y m r g T) : InternalSymmetry n Y m r g T :=
  ⟨h.colour,fun U _ Φ hΦ => h.full U Φ hΦ⟩

end SeedCore.V5.ChargeC
