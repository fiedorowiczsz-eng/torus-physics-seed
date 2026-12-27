import SeedCore.V5.Charge.ChargeCSphereLine

/-!
# Dwie kopie z testu na jednej sferze

Równania gęstości koloru, ładunku elektrycznego i cechowania
wystarczą na spinorach o gęstości jeden. Przedłużenie jest narzędziem
dowodowym i nie modyfikuje modelu fizycznego.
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

variable {ι : Type} [Fintype ι] {d : Model ι} {s : ℝ} {F G : PairMap ι}

theorem SphereTest.multiplicity (h : SphereTest d.weight F G) (hs : s ≠ 0)
    (hφ : ∀ p, diracDensity p = 1 → ∀ t,
      F (phase s t • p) 0 = turnFamily d.Q t (F p 0))
    (hc : ∀ p, diracDensity p = 1 → (∑ i, (charge (F p 0 i)).val) = 0)
    (he : ∀ p, diracDensity p = 1 → d.weight * ∑ i, d.Q i * jrDensity (F p 0 i) = s) :
    ∃ i j, i ≠ j ∧ d.Q i = s ∧ d.Q j = s := by
  obtain ⟨B,hB⟩ := h.line d.positive
  let L : ι → RealFibre := fun i => (LinearMap.proj i).comp B
  have hl (i : ι) (p : DiracSpinor) : L i p = extendUnit F p i := congrFun (hB p) i
  apply real_multiplicity (d := d) (L := L) hs
  · intro i t p
    rw [hl,hl]
    exact extendUnit_phase (d := d) hφ t p i
  · intro p u _
    have hz := axis_sum_zero (hc _ (direction_unit p)) u
    simp only [hl,extendUnit,Pi.smul_apply,colour_square,← Finset.mul_sum,hz,mul_zero]
  · intro p
    have hh := he _ (direction_unit p)
    have hm (i : ι) : d.Q i * jrDensity (L i p) =
        diracDensity p * (d.Q i * jrDensity (F (unitDirection p) 0 i)) := by
      rw [hl,extendUnit,Pi.smul_apply,density_square,length_sq,mul_left_comm]
    simp only [hm,← Finset.mul_sum]
    rw [mul_left_comm,hh,mul_comm]

end SeedCore.V5.ChargeC
