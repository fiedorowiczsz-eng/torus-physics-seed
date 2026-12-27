import SeedCore.V5.Charge.ChargeCMultiplicity
import SeedCore.L5_DiracMaxwellTwoSpecies

/-!
# Dolne ograniczenie dla liniowego podniesienia wszystkich danych DW

Na torusie z co najmniej dwoma punktami można zadać rozdzielony dipol
o dowolnym spinorze na obydwu końcach. Z rozwiązania prawa Gaussa DW
oraz zachowania obu więzów po podniesieniu wynikają osobno zanik
koloru i wierne przeniesienie ładunku na każdej gałęzi.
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
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Rozkład na dwa ograniczenia dowolnego liniowego podniesienia
pary spinorów. L działa na P, R działa na D. Zależność od x dozwolona. -/
def lifted (L R : Sites n → Branch ι) (P D : DiracField n) (i : ι) (x : Sites n) : IsoSpinor :=
  L x (P x) i + R x (D x) i

/-- Ustalone pola U, Φ, A, zerowe pędy nieabelowe i niezmienione E.
Badamy wszystkie dane DW spełniające więz, nie tylko neutralność punktową.
Nie zakładamy injektywności żadnej gałęzi, dopasowania operatora, prądów
ani wartości energii. Wagi i źródła są dokładnie takie jak w modelu. -/
structure GaussLift (d : Model ι) (q : ℝ) (U : Links n) (Φ : Scalar n) (A : LinkArray n)
    (L R : Sites n → Branch ι) : Prop where
  minus : ∀ x, Carries d (-q) (L x)
  plus : ∀ x, Carries d q (R x)
  law : ∀ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 →
    Law d (((U,Φ),A,lifted L R P D),0,E)

variable {d : Model ι} {q : ℝ} {U : Links n} {Φ : Scalar n} {A : LinkArray n}
variable {L R : Sites n → Branch ι}

theorem GaussLift.local_equations (h : GaussLift d q U Φ A L R)
    {P D : DiracField n} {E : LinkArray n} (hg : twoSpeciesGauss q D P E = 0) (x : Sites n) :
    (∑ i, (charge (lifted L R P D i x)).val) = 0 ∧
    d.weight * ∑ i, d.Q i * jrDensity (lifted L R P D i x) =
      q * (diracDensity (D x) - diracDensity (P x)) := by
  obtain ⟨hc,he⟩ := h.law P D E hg
  constructor
  · have hs : d.weight • (∑ i, (charge (lifted L R P D i x)).val) = (0 : Mat2) := by
      simpa [gaussSU,covDivE,bracket] using hc x
    exact (smul_right_inj d.positive.ne').mp (hs.trans (smul_zero d.weight).symm)
  · have hd : divergence E x = q * (diracDensity (D x) - diracDensity (P x)) :=
      sub_eq_zero.mp (congrFun hg x)
    exact (sub_eq_zero.mp (he x)).symm.trans hd

/-- Zmieniamy amplitudę całego spinora, więc testujemy cztery
zespolone wymiary, a nie tylko jeden z góry ustalony stan. -/
def pointSpin (x : Sites n) (p : DiracSpinor) : DiracField n := fun z => if z = x then p else 0

omit [∀ a, NeZero (n a)] in
theorem point_number (x : Sites n) (p : DiracSpinor) :
    (∑ z, diracDensity (pointSpin x p z)) = diracDensity p := by
  have he (z : Sites n) :
      diracDensity (pointSpin x p z) = if z = x then diracDensity p else 0 := by
    by_cases h : z = x
    · simp [pointSpin,h]
    · simp [pointSpin,h,diracDensity,normSq]
  simp [he]

theorem GaussLift.minus_data (h : GaussLift d q U Φ A L R) {x y : Sites n} (hxy : x ≠ y)
    (p : DiracSpinor) : (∑ i, (charge (L x p i)).val) = 0 ∧
      d.weight * ∑ i, d.Q i * jrDensity (L x p i) = -q * diracDensity p := by
  obtain ⟨E,⟨he,_⟩,_⟩ := twoSpecies_neutral_gauss_solvable q (pointSpin y p) (pointSpin x p)
    (by rw [point_number,point_number])
  have hz : diracDensity 0 = 0 := (spin_zero_iff _).mpr rfl
  simpa [lifted,pointSpin,hxy,hz] using h.local_equations he x

theorem GaussLift.plus_data (h : GaussLift d q U Φ A L R) {x y : Sites n} (hxy : x ≠ y)
    (p : DiracSpinor) : (∑ i, (charge (R x p i)).val) = 0 ∧
      d.weight * ∑ i, d.Q i * jrDensity (R x p i) = q * diracDensity p := by
  obtain ⟨E,⟨he,_⟩,_⟩ := twoSpecies_neutral_gauss_solvable q (pointSpin x p) (pointSpin y p)
    (by rw [point_number,point_number])
  have hz : diracDensity 0 = 0 := (spin_zero_iff _).mpr rfl
  simpa [lifted,pointSpin,hxy,hz] using h.local_equations he x

theorem GaussLift.multiplicities (h : GaussLift d q U Φ A L R) (hq : q ≠ 0)
    {x y : Sites n} (hxy : x ≠ y) :
    (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ i j, i ≠ j ∧ d.Q i = q ∧ d.Q j = q) := by
  refine ⟨two_copies_of_sector (h.minus x) ?_ (fun p => (h.minus_data hxy p).1),
    two_copies_of_sector (h.plus x) ?_ (fun p => (h.plus_data hxy p).1)⟩
  · exact faithful_from_density (d := d) (neg_ne_zero.mpr hq) fun p => (h.minus_data hxy p).2
  · exact faithful_from_density (d := d) hq fun p => (h.plus_data hxy p).2

/-- Dolna granica w klasie GaussLift. Pojedynczy neutralny świadek
lub warunek ρP = ρD w każdym węźle nie wystarcza do tego wniosku. -/
theorem GaussLift.four_le (h : GaussLift d q U Φ A L R) (hq : q ≠ 0)
    {x y : Sites n} (hxy : x ≠ y) : 4 ≤ Fintype.card ι :=
  four_indices (d := d) hq (h.multiplicities hq hxy).1 (h.multiplicities hq hxy).2

end SeedCore.V5.ChargeC
