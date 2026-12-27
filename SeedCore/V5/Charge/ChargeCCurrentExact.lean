import SeedCore.V5.Charge.ChargeCCopySignal
import SeedCore.V5.Charge.ChargeCCurrentBound

/-!
# Dokładne kryterium podniesienia z prądem i liczbą

Konstrukcja działa na wszystkich polach, także poza powierzchnią
więzów, dla obu trybów, dowolnego potencjału i każdej dodatniej wagi.
Warunki wiążą źródło Maxwella z dwoma gatunkami. Nie twierdzimy
tutaj, że dowolny taki obraz jest niezmienniczy względem ruchu JR.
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
variable {d : Model ι} {q : ℝ} {i j k l : ι} {u : SeedPair}

def copyData (d : Model ι) (u : SeedPair) (i j k l : ι) : SiteEncoding n ι :=
  fun _ X => pairCopies d u i j (X 0) + pairCopies d u k l (X 1)

omit [∀ a, NeZero (n a)] in
theorem copyData_number (hu : normSq u = 1) (hq : q ≠ 0)
    (hij : i ≠ j) (hi : d.Q i = -q) (hj : d.Q j = -q)
    (hkl : k ≠ l) (hk : d.Q k = q) (hl : d.Q l = q) (Φ : Scalar n)
    (P D : DiracField n) (A E : LinkArray n) :
    particles d (dataWorld (copyData d u i j k l) Φ P D A E) = pairNumber P D := by
  rw [particles_local,Finset.mul_sum,pairNumber,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fibre_self]
  have hn := copies_carry (u := u) hi hj
  have hp := copies_carry (u := u) hk hl
  have ht := sum_disjoint hq hn hp (fun _ X => jrDensity X)
    (fun _ => (density_zero_iff _).mpr rfl) (P x) (D x)
  simp only [copyData,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.add_apply,ht,mul_add,
    copies_number hu hij,copies_number hu hkl]

theorem copyData_current (hu : normSq u = 1) (hq : q ≠ 0)
    (hij : i ≠ j) (hi : d.Q i = -q) (hj : d.Q j = -q)
    (hkl : k ≠ l) (hk : d.Q k = q) (hl : d.Q l = q) (Φ : Scalar n)
    (P D : DiracField n) (A E : LinkArray n) :
    currentR d (dataWorld (copyData d u i j k l) Φ P D A E).1 =
      q • twoSpeciesCurrent d.c.r q A D P := by
  funext a x
  have hn := copies_carry (u := u) hi hj
  have hp := copies_carry (u := u) hk hl
  have ht := sum_disjoint_link hq hn hp
    (fun z X Y => linkSignal (d.Q z) (jrInner X (onSpin (hop d.c.r 1 a) Y)) (A a x))
    (fun z => signal_left_zero _ _ _) (P x) (D x) (P (after a x)) (D (after a x))
  simp only [dataWorld,signal_JR,onData,copyData,Matrix.cons_val_zero,Matrix.cons_val_one,
    Pi.add_apply,ht,mul_add,copies_signal hu hij hi hj,copies_signal hu hkl hk hl,
    signal_DW,Pi.smul_apply,smul_eq_mul,twoSpeciesCurrent]
  ring

theorem copy_current_lift (hu : normSq u = 1) (hq : q ≠ 0)
    (hij : i ≠ j) (hi : d.Q i = -q) (hj : d.Q j = -q)
    (hkl : k ≠ l) (hk : d.Q k = q) (hl : d.Q l = q) (Φ : Scalar n) :
    CurrentLift d q Φ (copyData d u i j k l) :=
  ⟨⟨fun P D E _ => copyData_number hu hq hij hi hj hkl hk hl Φ P D 0 E,
    fun P D E _ A => copyData_current hu hq hij hi hj hkl hk hl Φ P D A E⟩,
    (copy_gauss_lift hu hq hij hi hj hkl hk hl (fun _ _ => 1) Φ 0).law⟩

theorem current_lift_iff (d : Model ι) (hq : q ≠ 0)
    (h3 : 3 ≤ Fintype.card (Sites n)) (Φ : Scalar n) :
    (∃ F, CurrentLift d q Φ F) ↔
      (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q) := by
  refine ⟨fun ⟨_,h⟩ => h.multiplicities hq h3,?_⟩
  rintro ⟨⟨i,j,hij,hi,hj⟩,⟨k,l,hkl,hk,hl⟩⟩
  exact ⟨_,copy_current_lift pole_unit hq hij hi hj hkl hk hl Φ⟩

end SeedCore.V5.ChargeC
