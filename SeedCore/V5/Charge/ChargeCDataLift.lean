import SeedCore.V5.Charge.ChargeCFit
import SeedCore.V5.Charge.ChargeCVacuumLift

/-!
# Lokalna mapa danych z testem obserwabli na torusie

W argumentach funkcji F dwa spinory gatunków P,D są zapisane
jako wektor długości dwa. W wyniku każdy smak ma dwa kolory.
Test obejmuje wyłącznie dane spełniające równanie Gaussa DW.
Pozostawiamy A,E bez zmian i przyjmujemy U = I, zerowe pędy
nieabelowe oraz dowolny ustalony Higgs.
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

variable {ι : Type} {n : Fin 3 → ℕ}

abbrev SiteEncoding (n : Fin 3 → ℕ) (ι : Type) := Sites n → IsoSpinor → Multiplet ι

def onData (F : SiteEncoding n ι) (P D : DiracField n) (i : ι) (x : Sites n) : IsoSpinor :=
  F x ![P x,D x] i

def dataWorld (F : SiteEncoding n ι) (Φ : Scalar n) (P D : DiracField n)
    (A E : LinkArray n) : World n ι :=
  ((((fun _ _ => 1),Φ),A,onData F P D),0,E)

def pairNumber (P D : DiracField n) : ℝ :=
  (∑ x, diracDensity (P x)) + ∑ x, diracDensity (D x)

variable [Fintype ι] [∀ a, NeZero (n a)]

/-- Warunki na dwóch obserwablach. Nie ma warunku na działanie
cechowania, różniczkowalność, injektywność ani próżnię. -/
structure Observables (d : Model ι) (q : ℝ) (Φ : Scalar n) (F : SiteEncoding n ι) : Prop where
  number : ∀ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 →
    particles d (dataWorld F Φ P D 0 E) = pairNumber P D
  electric : ∀ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 →
    ∀ A, currentR d (dataWorld F Φ P D A E).1 = q • twoSpeciesCurrent d.c.r q A D P

structure CurrentLift (d : Model ι) (q : ℝ) (Φ : Scalar n) (F : SiteEncoding n ι) : Prop
    extends Observables d q Φ F where
  law : ∀ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 →
    Law d (dataWorld F Φ P D 0 E)

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem third_site (h3 : 3 ≤ Fintype.card (Sites n)) (x y : Sites n) :
    ∃ z, x ≠ z ∧ y ≠ z := by
  by_contra! h
  have he : Function.Surjective (fun i : Bool => if i then x else y) := by
    intro z
    by_cases hz : x = z
    · exact ⟨true,hz⟩
    · exact ⟨false,h z hz⟩
  have hc := Fintype.card_le_of_surjective _ he
  rw [Fintype.card_bool] at hc
  omega

variable {F : SiteEncoding n ι} {d : Model ι} {q : ℝ} {Φ : Scalar n}

omit [∀ a, NeZero (n a)] in
theorem particles_local (d : Model ι) (F : SiteEncoding n ι) (Φ : Scalar n)
    (P D : DiracField n) (A E : LinkArray n) :
    particles d (dataWorld F Φ P D A E) =
      d.weight * ∑ x, fibrePair (F x ![P x,D x]) (F x ![P x,D x]) := by
  simp only [particles,dataWorld,SeedCore.V5.B1YM.number,onData,fibre_self]
  rw [Finset.sum_comm]

theorem Observables.zero (h : Observables d q Φ F) (z : Sites n) : F z 0 = 0 := by
  have hg : twoSpeciesGauss (n := n) q 0 0 0 = 0 := by
    funext x
    simp [twoSpeciesGauss,divergence,diff]
  have he := h.number 0 0 0 hg
  rw [particles_local] at he
  have hz : (![0,0] : IsoSpinor) = 0 := by funext i; fin_cases i <;> rfl
  simp only [pairNumber,Pi.zero_apply,hz,(spin_zero_iff _).mpr rfl,
    Finset.sum_const_zero,add_zero] at he
  have hh := (mul_eq_zero.mp he).resolve_left d.positive.ne'
  exact (fibre_zero _).mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => fibre_nonneg (F x 0))).mp hh z (Finset.mem_univ _))

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem as_pair (X : IsoSpinor) : ![X 0,X 1] = X := by
  funext i
  fin_cases i <;> rfl

end SeedCore.V5.ChargeC
