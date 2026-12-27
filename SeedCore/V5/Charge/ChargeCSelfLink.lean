import SeedCore.V5.Charge.ChargeCCycleBound
import SeedCore.V5.Charge.ChargeCPartners

/-!
# Ostry test liczby i prądu na samopętli

Dwa przeciwne wektory własne α₂ mają taki sam wkład w prąd ładunku.
Zmiana potencjału wymusza nasycenie oszacowania przez całą liczbę
cząstek. Na tym stanie mogą wystąpić tylko smaki Qᵢ² = q².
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

def fastPair : IsoSpinor := ![((0,1),0),((1,0),0)]

theorem fast_density : jrDensity fastPair = 2 := by
  norm_num [jrDensity,Fin.sum_univ_two,fastPair,diracDensity,normSq]

theorem fast_step {q : ℝ} (hq : q ≠ 0) :
    onSpin (kineticStep 2) (turnDW q (Real.pi / 2 / q) fastPair) = fastPair := by
  have hp : phase q (Real.pi / 2 / q) = Complex.I := by
    simp [phase,mul_div_cancel₀ _ hq,fourierPhase_eq,rot]
  funext i
  fin_cases i <;>
    simp [fastPair,onSpin,kineticStep,turnDW,phase_negate,hp,hop,pauli,linearStep]

variable {ι : Type} [Fintype ι] {d : Model ι} {q : ℝ}

theorem fast_saturates {U : Multiplet ι} (h : MatchesLink d q 1 2 U U fastPair fastPair)
    (hq : q ≠ 0) (hn : magnitude d.weight U = 2) :
    magnitude d.weight (pickCharge d.Q q U) = 2 := by
  let t := Real.pi / 2 / q
  let Y := turnDW q t fastPair
  have hy : onSpin (kineticStep 2) Y = fastPair := fast_step hq
  have hp := matched_pair (d := d) (q := q) (F := fun _ => U) (G := fun _ => U)
    (a := 2) (X := fastPair) (Y := Y) hq (by rw [hy]; exact h)
    (by rw [hy]; exact h.reverse) t
  change pairing d.weight (turnFamily d.Q t U) (manyHop 0 (-1) 2 (pickCharge d.Q q U)) =
    (jrInner (turnDW q t fastPair) (turnDW q t fastPair)).re at hp
  rw [turnDW_norm,jrInner_self,Complex.ofReal_re,fast_density] at hp
  have he := (pairing_small d.positive (turnFamily d.Q t U)
    (manyHop 0 (-1) 2 (pickCharge d.Q q U))).1
  rw [hp,turnFamily_norm,kinetic_many_norm,hn] at he
  have hb : magnitude d.weight (pickCharge d.Q q U) ≤ magnitude d.weight U :=
    mul_le_mul_of_nonneg_left (fibre_pick_le d.Q q U) d.positive.le
  linarith

theorem fast_supported {U : Multiplet ι} (h : MatchesLink d q 1 2 U U fastPair fastPair)
    (hq : q ≠ 0) (hn : magnitude d.weight U = 2) {i : ι} (hi : U i ≠ 0) :
    d.Q i = q ∨ d.Q i = -q := by
  have he := (fast_saturates h hq hn).trans hn.symm
  have hh := mul_left_cancel₀ d.positive.ne' he
  change fibrePair (pickCharge d.Q q U) (pickCharge d.Q q U) = fibrePair U U at hh
  rw [fibre_self,fibre_self] at hh
  have hf (k : ι) : 0 ≤ jrDensity (U k) - jrDensity (pickCharge d.Q q U k) := by
    by_cases hk : d.Q k ^ 2 = q^2
    · rw [pickCharge,ite_eq_left hk,sub_self]
    rw [pickCharge,ite_eq_right hk,(density_zero_iff _).mpr rfl,sub_zero]
    exact Finset.sum_nonneg fun _ _ => spin_nonneg _
  have hs : (∑ k, (jrDensity (U k) - jrDensity (pickCharge d.Q q U k))) = 0 := by
    rw [Finset.sum_sub_distrib,hh,sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hf k)).mp hs i (Finset.mem_univ _)
  by_cases hk : d.Q i ^ 2 = q^2
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp hk
  rw [pickCharge,ite_eq_right hk,(density_zero_iff _).mpr rfl,sub_zero] at hz
  exact (hi ((density_zero_iff _).mp hz)).elim

end SeedCore.V5.ChargeC
