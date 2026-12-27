import SeedCore.V5.Zeeman.B7WilsonUnit
import SeedCore.V5.Zeeman.B7WilsonSimple

/-!
# B7.2. Dane dla twierdzenia Rellicha w przykładzie prostym

Każda z przesłanek widmowych i różniczkowych ma tu osobny dowód.
Ostatnie twierdzenie nie wymaga wyboru fazy ani normalizacji gałęzi.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

namespace SimpleExample

def family (B : ℝ) : Hilbert box →L[ℂ] Hilbert box :=
  ham 2 1 1 (path background landau B)

def tangent : Hilbert box →L[ℂ] Hilbert box := dHam 1 1 background landau

def initial : Hilbert box := unitVector (mode 1)

theorem family_C1 : ContDiff ℝ 1 family := ham_path_contDiff 2 1 1 _ _

theorem family_symmetric (B : ℝ) : (family B).toLinearMap.IsSymmetric :=
  ham_symmetric _ _ _ _

theorem family_selfAdjoint (B : ℝ) : IsSelfAdjoint (family B) :=
  ham_selfAdjoint _ _ _ _

theorem family_deriv : HasDerivAt family tangent 0 := by
  have h := ham_hasDerivAt 2 1 1 (path_hasDerivAt background landau 0)
  rw [path_zero] at h
  exact h

theorem initial_norm : ‖initial‖ = 1 := unitVector_norm (mode_ne 1)

theorem initial_chiral : Chiral 1 ((toHilbert box).symm initial) :=
  unitVector_chiral (mode_chiral (by norm_num))

theorem initial_eigen : family 0 initial = (4 : ℂ) • initial := by
  rw [family, path_zero, initial]
  have hh := unitVector_eigen at_four
  rw [Complex.ofReal_ofNat] at hh
  exact hh

theorem family_simple :
    Module.finrank ℂ (Module.End.eigenspace (family 0).toLinearMap 4) = 1 := by
  rw [family, path_zero]
  have h := ham_finrank 2 1 1 background 4
  rw [Complex.ofReal_ofNat] at h
  exact h.trans rank_one

theorem initial_slope : inner ℂ initial (tangent initial) = (-1/3 : ℂ) := by
  have hs : (1 : ℝ)^2 = 1 := by norm_num
  rw [initial, tangent, unitVector_dHam_chiral 1 1 background landau hs (mode_chiral hs),
    slope hs]
  norm_num

theorem hilbert_branch_slope {v : ℝ → Hilbert box} {E : ℝ → ℝ}
    (hv : ContinuousAt v 0) (hn : v 0 ≠ 0) (hE : E 0 = 4)
    (he : ∀ᶠ B in 𝓝 (0 : ℝ), family B (v B) = (E B : ℂ) • v B) :
    HasDerivAt E (-1/3) 0 := by
  unfold family at he
  obtain ⟨hc,hn',he'⟩ := hilbert_to_field_branch hv hn he
  exact branch_slope hc hn' hE he'

end SimpleExample

end SeedCore.V5.B7Wilson
