import SeedCore.V5.Charge.ChargeCPolar
import SeedCore.V5.Charge.ChargeCCharacter
import SeedCore.V5.Unification.UniData

/-!
# Krotność jednego ładunku dla wiernego podniesienia bez koloru

Do zachowania obu więzów na całej przestrzeni amplitud potrzebne są
co najmniej dwa wystąpienia danego ładunku. Dopuszczamy dowolne
zespolone mieszanie izospinu, spinu i smaku w podniesieniu.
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

abbrev Branch (ι : Type) := DiracSpinor →ₗ[ℂ] (ι → IsoSpinor)

variable {ι : Type} {q : ℝ} {d : Model ι} {L : Branch ι}

/-- Warunek na działanie skończone addytywnego czynnika w jednym włóknie. -/
def Carries (d : Model ι) (q : ℝ) (L : Branch ι) : Prop :=
  ∀ (t : ℝ) (p : DiracSpinor) (i : ι), L (phase q t • p) i = phase (d.Q i) t • L p i

theorem Carries.support (h : Carries d q L) {p : DiracSpinor} {i : ι}
    (hi : L p i ≠ 0) : d.Q i = q := by
  apply phase_unique
  intro t
  apply (smul_left_inj hi).mp
  rw [← h t p i,map_smul,Pi.smul_apply]

theorem empty_charge : charge 0 = 0 := by
  apply color_ext
  intro K
  rw [charge_pair]
  simp [jrInner,diracInner,pairInner,trPair]

variable [Fintype ι]

theorem two_copies_of_sector (h : Carries d q L) (hi : Function.Injective L)
    (hc : ∀ p, (∑ i, (charge (L p i)).val) = 0) :
    ∃ i j, i ≠ j ∧ d.Q i = q ∧ d.Q j = q := by
  have he : ∃ i, d.Q i = q := by
    by_contra hn
    let p : DiracSpinor := ((1,0),0)
    have h0 : L p = 0 := by
      funext i
      by_contra hne
      exact hn ⟨i,Carries.support h hne⟩
    have hz := hi (h0.trans (map_zero L).symm)
    simp [p] at hz
  obtain ⟨i,hi'⟩ := he
  by_contra hh
  have hz (j : ι) (hj : j ≠ i) (p : DiracSpinor) : L p j = 0 := by
    by_contra hne
    exact hh ⟨i,j,hj.symm,hi',Carries.support h hne⟩
  let B : DiracSpinor →ₗ[ℂ] IsoSpinor := (LinearMap.proj i).comp L
  have hb (p : DiracSpinor) : charge (B p) = 0 := by
    apply Subtype.ext
    have e := hc p
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj,empty_charge]; rfl)
      (by simp)] at e
    exact e
  apply no_colourless_injection B hb
  intro p v hev
  apply hi
  funext j
  by_cases hj : j = i
  · subst j
    exact hev
  · rw [hz _ hj,hz _ hj]

/-- Żadne założenie o injektywności nie jest potrzebne, jeśli już
odtwarzamy niezerową wagę ładunku w więzie abelowym. -/
theorem faithful_from_density (hq : q ≠ 0)
    (hd : ∀ p, d.weight * ∑ i, d.Q i * jrDensity (L p i) = q * diracDensity p) :
    Function.Injective L := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have he := (hd p).symm
  have hz : jrDensity 0 = 0 := (density_zero_iff _).mpr rfl
  simp only [hp, Pi.zero_apply, hz, mul_zero, Finset.sum_const_zero] at he
  exact (spin_zero_iff _).mp ((mul_eq_zero.mp he).resolve_left hq)

/-- Wagi q i −q muszą mieć rozłączne nośniki, gdy q ≠ 0. -/
theorem four_indices (hq : q ≠ 0) (hn : ∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q)
    (hp : ∃ i j, i ≠ j ∧ d.Q i = q ∧ d.Q j = q) : 4 ≤ Fintype.card ι := by
  obtain ⟨i,j,hij,hi,hj⟩ := hn
  obtain ⟨k,l,hkl,hk,hl⟩ := hp
  have hne : -q ≠ q := by intro h; exact hq (by linarith)
  have different (a b : ι) (ha : d.Q a = -q) (hb : d.Q b = q) : a ≠ b :=
    fun e => hne (ha.symm.trans ((congrArg d.Q e).trans hb))
  have hik := different _ _ hi hk
  have hil := different _ _ hi hl
  have hjk := different _ _ hj hk
  have hjl := different _ _ hj hl
  have hf : Function.Injective (![i,j,k,l] : Fin 4 → ι) := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hij,hik,hil,hjk,hjl,hkl,hij.symm,hik.symm,hil.symm,hjk.symm,hjl.symm,hkl.symm]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hf

end SeedCore.V5.ChargeC
