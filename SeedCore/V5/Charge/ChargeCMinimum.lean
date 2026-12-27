import SeedCore.V5.Charge.ChargeCCopies

/-!
# Ostre kryterium dla liniowego podniesienia więzów

Dwie niezależne kopie o każdym znaku wystarczają i są konieczne.
Wynik dotyczy całej klasy GaussLift. Nie dotyczy pojedynczego
rozwiązania, stanów z warunkiem ρP = ρD w każdym węźle ani dowolnego
nieliniowego kodowania. Nie wymaga hipotez o przepływie.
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

variable {ι : Type} [Fintype ι] {q : ℝ} {d : Model ι} {L R : Branch ι}

/-- Różne ładunki wykluczają wyrazy mieszane w dowolnej obserwabli
będącej sumą po smakach i znikającej w pustym stanie. -/
theorem sum_disjoint {B : Type} [AddCommMonoid B] (hq : q ≠ 0)
    (hl : Carries d (-q) L) (hr : Carries d q R)
    (f : ι → IsoSpinor → B) (hf : ∀ i, f i 0 = 0) (p v : DiracSpinor) :
    (∑ k, f k (L p k + R v k)) = (∑ k, f k (L p k)) + ∑ k, f k (R v k) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : L p k = 0
  · rw [hp,zero_add,hf,zero_add]
  · have hv : R v k = 0 := by
      by_contra hv
      have he := (Carries.support hl hp).symm.trans (Carries.support hr hv)
      exact hq (by linarith)
    rw [hv,add_zero,hf,add_zero]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Świadek górnej granicy z osadzeniem w dowolnych czterech
właściwych smakach, bez wprowadzania tła elektrycznego. -/
theorem copy_gauss_lift {u : SeedPair} (hu : normSq u = 1) (hq : q ≠ 0)
    {i j k l : ι} (hij : i ≠ j) (hi : d.Q i = -q) (hj : d.Q j = -q)
    (hkl : k ≠ l) (hk : d.Q k = q) (hl : d.Q l = q)
    (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    GaussLift d q U Φ A (fun _ => pairCopies d u i j) (fun _ => pairCopies d u k l) := by
  have hn := copies_carry (u := u) hi hj
  have hp := copies_carry (u := u) hk hl
  refine ⟨fun _ => hn,fun _ => hp,?_⟩
  intro P D E he
  constructor
  · intro x
    have hc := sum_disjoint hq hn hp (fun _ X => (charge X).val)
      (by intro a; rw [empty_charge]; rfl) (P x) (D x)
    rw [copies_no_colour hu hij,copies_no_colour hu hkl,add_zero] at hc
    simp [gaussSU,covDivE,bracket,lifted,hc]
  · intro x
    have hc := sum_disjoint hq hn hp (fun a X => d.Q a * jrDensity X)
      (by intro a; rw [(density_zero_iff _).mpr rfl,mul_zero]) (P x) (D x)
    have hx : divergence E x = q * (diracDensity (D x) - diracDensity (P x)) :=
      sub_eq_zero.mp (congrFun he x)
    simp only [gaussR,lifted,hc,hx,mul_add,copies_density hu hij hi hj,copies_density hu hkl hk hl]
    ring

/-- Właściwe kryterium jest silniejsze niż sama dolna granica liczby
smaków. Wymaga dwóch wystąpień każdego z dokładnie zadanych ładunków. -/
theorem gauss_lift_iff (d : Model ι) (hq : q ≠ 0) {x y : Sites n} (hxy : x ≠ y)
    (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    (∃ L R : Sites n → Branch ι, GaussLift d q U Φ A L R) ↔
      (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q) := by
  constructor
  · rintro ⟨L,R,h⟩
    exact h.multiplicities hq hxy
  · rintro ⟨⟨i,j,hij,hi,hj⟩,⟨k,l,hkl,hk,hl⟩⟩
    exact ⟨_,_,copy_gauss_lift pole_unit hq hij hi hj hkl hk hl U Φ A⟩

end SeedCore.V5.ChargeC
