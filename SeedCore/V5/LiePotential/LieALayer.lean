import SeedCore.V5.LiePotential.LieAParity
import SeedCore.V5.LiePotential.LieAFixed
import SeedCore.V5.YangMills.B1RestrictDeparture

/-!
# Jawna warstwa neutralnego dubletu

D ma spin w górę i przeciwny znak własny do P o spinie w dół.
W kierunku 2 wkład kinetyczny i Wilsona dodają się dla r ≥ 0.
Punktowo obie gęstości są sobie równe, a tło oraz E są zerowe.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings}

def modeUp (p : SeedPair) : DiracSpinor := (p,Complex.I • p)

def modeDown (p : SeedPair) : DiracSpinor := (p,(-Complex.I) • p)

theorem modeUp_axial (p : SeedPair) : axial (modeUp p) = modeUp p := by
  simp [modeUp, axial, smul_smul, Complex.I_mul_I]

theorem modeDown_axial (p : SeedPair) : axial (modeDown p) = -modeDown p := by
  simp [modeDown, axial, smul_smul, Complex.I_mul_I]

def layerD (x : Sites n) : DiracSpinor :=
  if x 0 = 0 then if paritySign x = 1 then modeDown pole else modeUp pole else 0

def layerP (x : Sites n) : DiracSpinor :=
  if x 0 = 0 then if paritySign x = 1 then modeUp (0,1) else modeDown (0,1) else 0

def layerState (A : LinkArray n) : State2 n := ((layerD,layerP),A,0)

theorem parity_origin : paritySign (0 : Sites n) = 1 := by simp [paritySign]

theorem layer_density (x : Sites n) : diracDensity (layerD x) = diracDensity (layerP x) := by
  by_cases hx : x 0 = 0
  · by_cases hs : paritySign x = 1 <;>
      norm_num [layerD, layerP, hx, hs, modeDown, modeUp, pole, diracDensity, normSq]
  · simp [layerD, layerP, hx]

theorem layer_start (q : ℝ) : twoSpeciesGauss (n := n) q layerD layerP 0 = 0 := by
  funext x
  simp [twoSpeciesGauss, layer_density, divergence, diff]

theorem layer_nonzero : (layerD (n := n)) ≠ 0 ∧ (layerP (n := n)) ≠ 0 := by
  constructor
  · intro h
    have hh := congrArg (fun p : DiracSpinor => p.1.1) (congrFun h 0)
    simp [layerD, parity_origin, modeDown, pole] at hh
  · intro h
    have hh := congrArg (fun p : DiracSpinor => p.1.2) (congrFun h 0)
    simp [layerP, parity_origin, modeUp] at hh

theorem layer_split (he : ∀ a, Even (n a)) (hm : c.m + 3*c.r = 0) :
    (staggered he hm).Split layerP layerD := by
  intro x
  change staggerMap x (layerP x) = layerP x ∧ staggerMap x (layerD x) = -layerD x
  by_cases hx : x 0 = 0
  · have hs : paritySign x = 1 ∨ paritySign x = -1 := by
      exact sq_eq_one_iff.mp (by rw [sq, parity_square])
    rcases hs with hs | hs <;>
      norm_num [layerP,layerD,hx,hs,stagger_apply,modeDown_axial,modeUp_axial]
  · simp [layerP,layerD,hx]

theorem even_size (he : ∀ a, Even (n a)) (a : Fin 3) : 1 < n a := by
  obtain ⟨k,hk⟩ := he a
  have hn := NeZero.ne (n a)
  omega

theorem layer_values (he : ∀ a, Even (n a)) :
    let x := (0 : Sites n)
    layerD x = modeDown pole ∧ layerP x = modeUp (0,1) ∧
    layerD (after 2 x) = modeUp pole ∧ layerP (after 2 x) = modeDown (0,1) ∧
    layerD (after 0 x) = 0 ∧ layerP (after 0 x) = 0 ∧
    layerD (after 0 (after 2 x)) = 0 ∧ layerP (after 0 (after 2 x)) = 0 ∧
    layerD (after 2 (after 0 x)) = 0 ∧ layerP (after 2 (after 0 x)) = 0 := by
  have h1 : (1 : Fin (n 0)) ≠ 0 := by
    intro h
    have hx := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (even_size he 0), Fin.val_zero] at hx
    exact Nat.one_ne_zero hx
  have hs : paritySign (after 2 (0 : Sites n)) = -1 := by rw [parity_after he, parity_origin]
  have h2 : (after 2 (0 : Sites n)) 0 = 0 := by simp [after]
  have h0 : (after 0 (0 : Sites n)) 0 ≠ 0 := by simp [after,h1]
  have h02 : (after 0 (after 2 (0 : Sites n))) 0 ≠ 0 := by simp [after,h1]
  have h20 : (after 2 (after 0 (0 : Sites n))) 0 ≠ 0 := by simp [after,h1]
  simp [layerD,layerP,parity_origin,hs,h2,h0,h02,h20,show (-1 : ℝ) ≠ 1 by norm_num]

/-- Rotacja rzeczywistego prądu ma współczynnik 4q(1+r). -/
theorem neutral_curl (he : ∀ a, Even (n a)) (r q : ℝ) :
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux (q • twoSpeciesCurrent (n := n) r q 0 layerD layerP) 2 0 0 = 4*q*(1+r) := by
  obtain ⟨hd,hp,hd2,hp2,hd0,hp0,hd02,hp02,hd20,hp20⟩ := layer_values he
  simp only [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,
    Pi.smul_apply, smul_eq_mul, twoSpeciesCurrent, diracWilsonCurrent, diracCurrent,
    wilsonLinkCurrent, chiralLinkCurrent, gridLink_zero,
    hd,hp,hd2,hp2,hd0,hp0,hd02,hp02,hd20,hp20]
  simp [modeUp,modeDown,pole,pauli,linearStep,pairInner]
  ring

end SeedCore.V5.LieA
