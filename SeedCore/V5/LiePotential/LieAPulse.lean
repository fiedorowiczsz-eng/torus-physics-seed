import SeedCore.V5.LiePotential.LieAAcceleration

/-!
# Neutralne wzbudzenie dla każdego rzeczywistego r

Na dwóch sąsiednich węzłach warstwy używamy ortogonalnych spinorów
dwuskładnikowych (1,1) i (1,−1). Znika wkład Wilsona wzdłuż tej
krawędzi, a macierz Pauliego w kierunku 2 zamienia oba spinory.
Drugiemu gatunkowi nadajemy przeciwny znak na nieparzystych węzłach.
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
open SeedCore.V5.B1YM (Couplings)
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {q : ℝ}

def tiltedD (x : Sites n) : DiracSpinor :=
  if x 0 = 0 then if paritySign x = 1 then modeDown (1,1) else modeUp (1,-1) else 0

def tiltedP (x : Sites n) : DiracSpinor :=
  if x 0 = 0 then if paritySign x = 1 then modeUp (1,1) else modeDown (-1,1) else 0

def tiltedState : State2 n := ((tiltedD,tiltedP),0,0)

theorem tilted_split (he : ∀ a, Even (n a)) (hm : c.m + 3*c.r = 0) :
    (staggered he hm).Split tiltedP tiltedD := by
  intro x
  change staggerMap x (tiltedP x) = tiltedP x ∧ staggerMap x (tiltedD x) = -tiltedD x
  by_cases hx : x 0 = 0
  · have hs : paritySign x = 1 ∨ paritySign x = -1 :=
      sq_eq_one_iff.mp (by rw [sq, parity_square])
    rcases hs with hs | hs <;>
      norm_num [tiltedP,tiltedD,hx,hs,stagger_apply,modeDown_axial,modeUp_axial]
  · simp [tiltedP,tiltedD,hx]

theorem tilted_gauss (q : ℝ) : twoSpeciesGauss (n := n) q tiltedD tiltedP 0 = 0 := by
  funext x
  have he : diracDensity (tiltedD x) = diracDensity (tiltedP x) := by
    by_cases hx : x 0 = 0
    · by_cases hs : paritySign x = 1 <;>
        norm_num [tiltedD,tiltedP,hx,hs,modeDown,modeUp,diracDensity,normSq]
    · simp [tiltedD,tiltedP,hx]
  simp [twoSpeciesGauss,he,divergence,diff]

theorem tilted_nonzero : (tiltedD (n := n)) ≠ 0 ∧ (tiltedP (n := n)) ≠ 0 := by
  constructor
  · intro h
    have hh := congrArg (fun p : DiracSpinor => p.1.1) (congrFun h 0)
    simp [tiltedD,parity_origin,modeDown] at hh
  · intro h
    have hh := congrArg (fun p : DiracSpinor => p.1.1) (congrFun h 0)
    simp [tiltedP,parity_origin,modeUp] at hh

theorem tilted_current (he : ∀ a, Even (n a)) (r q : ℝ) :
    diracWilsonCurrent (n := n) r q 0 tiltedD 2 0 = 4 ∧
    diracWilsonCurrent (n := n) r (-q) 0 tiltedP 2 0 = -4 ∧
    flux (q • twoSpeciesCurrent (n := n) r q 0 tiltedD tiltedP) 2 0 0 = 8*q := by
  have h1 : (1 : Fin (n 0)) ≠ 0 := by
    intro h
    have hx := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (even_size he 0), Fin.val_zero] at hx
    exact Nat.one_ne_zero hx
  have hs : paritySign (after 2 (0 : Sites n)) = -1 := by rw [parity_after he,parity_origin]
  have h2 : (after 2 (0 : Sites n)) 0 = 0 := by simp [after]
  have h0 : (after 0 (0 : Sites n)) 0 ≠ 0 := by simp [after,h1]
  have h02 : (after 0 (after 2 (0 : Sites n))) 0 ≠ 0 := by simp [after,h1]
  have h20 : (after 2 (after 0 (0 : Sites n))) 0 ≠ 0 := by simp [after,h1]
  simp only [flux,Pi.smul_apply,smul_eq_mul,twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,
    wilsonLinkCurrent,chiralLinkCurrent,gridLink_zero]
  simp [tiltedD,tiltedP,parity_origin,hs,h2,h0,h02,h20,show (-1 : ℝ) ≠ 1 by norm_num,
    modeUp,modeDown,pauli,linearStep,pairInner]
  ring_nf
  simp

/-- Dwa niezerowe gatunki na pełnej orbicie i ścisłe oszacowanie na
całym przebitym otoczeniu zera. W szczególności qB(t) jest tam dodatnie. -/
theorem neutral_pulse (hu : normSq u = 1) (he : ∀ a, Even (n a))
    (hm : c.m + 3*c.r = 0) (hg : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (hq : q ≠ 0) :
    ∃ z : ℝ → State2 n, ExactPair c u q tiltedState z ∧
      (∀ t, (z t).1.1 ≠ 0 ∧ (z t).1.2 ≠ 0) ∧
      faceSignal z 2 0 0 0 = 0 ∧ HasDerivAt (faceSignal z 2 0 0) 0 0 ∧
      HasDerivAt (deriv (faceSignal z 2 0 0)) (8*q) 0 ∧
      ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ →
        3 * q ^ 2 * t ^ 2 < q * faceSignal z 2 0 0 t ∧
        q * faceSignal z 2 0 0 t < 5 * q ^ 2 * t ^ 2 := by
  obtain ⟨z,hz,_⟩ := (staggered (c := c) he hm).two_species_initial hu hg hv hq tiltedState
    (tilted_split (c := c) he hm) (tilted_gauss q)
  have hc := (tilted_current he c.r q).2.2
  obtain ⟨h₀,h₁,h₂⟩ := hz.acceleration 2 0 0
  rw [hc] at h₂
  obtain ⟨δ,hδ,hr⟩ := hz.quadratic 2 0 0 (abs_pos.mpr hq)
  refine ⟨z,hz,hz.both tilted_nonzero.1 tilted_nonzero.2,h₀,h₁,h₂,δ,hδ,?_⟩
  intro t ht htδ
  have hh := mul_lt_mul_of_pos_left (hr t ht htδ) (abs_pos.mpr hq)
  rw [hc,← abs_mul,← mul_assoc,← abs_mul,← sq,abs_of_nonneg (sq_nonneg q),abs_lt] at hh
  constructor <;> linarith

end SeedCore.V5.LieA
