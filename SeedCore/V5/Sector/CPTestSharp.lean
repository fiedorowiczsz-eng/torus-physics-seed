import SeedCore.V5.Sector.CPTestTangent
import SeedCore.V5.Sector.CPTestAlternating
import SeedCore.V5.Sector.CPTestCombined

/-!
# Ostrość założeń na tym samym stanie z półokresem

Dla dwóch warstw z CPTestAlternating samo zachowanie Γ Hᵤ wymusza
m = r = gY = 0. Wystarczą warunki styczności w węźle pustym i zajętym.
Wniosek dotyczy pełnej dynamiki, także poza gałęzią redukcji cap.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1General (motion total regular_cap regular_wilson regular_correction
  rescale correction conjugacy scale_total global_zero)
open SeedCore.V5.B1Bridge (units dilate)
open SeedCore.V5.B1Restrict (wilsonEnergy capEnergy faceSum)
open SeedCore.V5.B1Bridge (axisState axis_physical G G_iff)
open SeedCore.V5.B1Restrict (axisLinks axisSite axis_square ad_axis_back
  gaussLaw densityAligned currentAligned scalarBalanced constantHiggs)
open SeedCore.L5_DiracMaxwellTwoSpecies (State2)
open scoped Fin.CommRing

open SeedCore.L4_DiracWilsonConservation (gridLink_zero)
open Filter hiding join
open scoped Topology

namespace Alternating

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {W : Links n → ℝ} {q : ℝ} {z : ℝ → Data n}

def profile (x : Sites n) : SeedPair := ((data n).1.2 x).1

theorem profile_values (x : Sites n) : profile x = (1,0) ∨ profile x = 0 := by
  simp only [profile,data,bandState,bands]
  split_ifs <;> simp [L]

theorem no_right (x : Sites n) : ((data n).1.2 x).2 = 0 := by
  simp only [data,bandState,bands]
  split_ifs <;> rfl

theorem lap_ne (he : Even (n 0)) (hl : 2 < n 0) (q : ℝ) :
    wilsonLap q 0 profile (after 0 (0 : Sites n)) ≠ 0 := by
  have hp (x : Sites n) (hx : x 0 = 1) : profile x = 0 := by
    rw [profile,(at_one he hl x hx).2]
    rfl
  have hh : profile (0 : Sites n) = (1,0) := by
    rw [profile,(at_zero 0 rfl).2]
    rfl
  let y : Sites n := after 0 0
  have hy : y 0 = 1 := by simp [y,after]
  change wilsonLap q 0 profile y ≠ 0
  rw [wilsonLap,Finset.sum_eq_single (0 : Fin 3)]
  · have hb : before 0 y = 0 := before_after _ _
    rw [hp y hy,hb,hh,gridLink_zero,gridLink_zero]
    rcases profile_values (after 0 y) with h|h <;>
      intro e <;> have hf := congrArg Prod.fst e <;> norm_num [h] at hf
  · intro a _ ha
    have ha' := Ne.symm ha
    rw [hp y hy,hp _ (show after a y 0 = 1 by simp [after,ha',hy]),
      hp _ (show before a y 0 = 1 by simp [before,ha',hy])]
    simp
  · simp

theorem mixing (c : Couplings) (q : ℝ) (x : Sites n) :
    (chiralDW c.m c.r c.gY (-q) 0 (data n).1.2 x).2 =
    ((c.m : ℂ) + (c.gY : ℂ)*Complex.I) • profile x +
      ((c.r / 2 : ℝ) : ℂ) • wilsonLap (-q) 0 profile x := by
  rw [chiralDW_explicit]
  simp [weylKin,covDiff,no_right,Weyl.pauli_zero,profile]
  rfl

/-- Leżący między dwiema obsadzonymi warstwami pusty węzeł testuje r.
W początku kraty pozostaje następnie zespolone równanie m + i gY = 0. -/
theorem necessary (hu : normSq u = 1) (he : Even (n 0)) (hl : 2 < n 0)
    (h : Grade.spinTangent u c (push hu q (data n))) :
    c.m = 0 ∧ c.r = 0 ∧ c.gY = 0 := by
  have hs := ((Grade.tangent_iff hu q _).mp h).2
  change ∀ x, (chiralDW c.m c.r c.gY (-q) 0 (data n).1.2 x).2 = 0 at hs
  have hw := hs (after 0 0)
  have hy : profile (after 0 (0 : Sites n)) = 0 := by
    rw [profile,(at_one he hl _ (by simp [after])).2]
    rfl
  rw [mixing,hy,smul_zero,zero_add] at hw
  have hr : c.r = 0 := by
    simpa using (smul_eq_zero.mp hw).resolve_right (lap_ne he hl (-q))
  have hz := congrArg Prod.fst (hs 0)
  rw [mixing,hr,profile,(at_zero (0 : Sites n) rfl).2] at hz
  simp [L] at hz
  exact ⟨by simpa using congrArg Complex.re hz,hr,by simpa using congrArg Complex.im hz⟩

theorem leaves_grade (hu : normSq u = 1) (he : Even (n 0)) (hl : 2 < n 0)
    (hz : motion c W q (fun t => (z t).val)) (h₀ : z 0 = push hu q (data n))
    (h : ¬(c.m = 0 ∧ c.r = 0 ∧ c.gY = 0)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), Grade.sigma hu (z t) ≠ z t := by
  apply Grade.leaves hu hz
  · rw [h₀,Grade.fixed_push_iff hu]
    exact opposite
  · rw [h₀]
    exact fun ht => h (necessary hu he hl ht)

/-- Półokres i pełny Gauss trwają również poza zakresem Γ Hᵤ. -/
theorem stays_half (hu : normSq u = 1) (he : Even (n 0))
    (hq : q ≠ 0) (hW : C11 W) (hf : FacesOnly W)
    (hz : motion c W q (fun t => (z t).val)) (h₀ : z 0 = push hu q (data n)) :
    (∀ t, shiftH hu (half n 0) (z t) = z t) ∧ ∀ t x, G q (z t).val x = 0 := by
  constructor
  · apply (full_shiftH hq hW hf c hu (half n 0)).fixed hW hq hz
    rw [h₀,push_halfAxis,fixed he]
  · intro t x
    have hg := (SeedCore.V5.B1General.conserved hW hf.gauge hq hz t 0).2.2 x
    rw [h₀] at hg
    exact hg.trans ((push_gauss hu q (data n)).mpr (gauss hu q) x)

theorem grade_iff (hu : normSq u = 1) (he : Even (n 0)) (hl : 2 < n 0)
    (hq : q ≠ 0) (hW : C11 W) (hf : FacesOnly W)
    (hz : motion c W q (fun t => (z t).val)) (h₀ : z 0 = push hu q (data n)) :
    (∀ t, Grade.sigma hu (z t) = z t) ↔ c.m = 0 ∧ c.r = 0 ∧ c.gY = 0 := by
  constructor
  · intro h
    have ht := Grade.tangent_of_fixed hu hz h
    rw [h₀] at ht
    exact necessary hu he hl ht
  · intro h
    apply ((Grade.sigma_iff hu hq hW hf).mpr h).fixed hW hq hz
    rw [h₀,Grade.fixed_push_iff hu]
    exact opposite

end Alternating
end SeedCore.V5.CPTest
