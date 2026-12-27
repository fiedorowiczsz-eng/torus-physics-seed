import SeedCore.V5.Sector.CPTestEmbed
import SeedCore.V5.Sector.CPTestSwap

/-!
# Wymiany z C nie da się przedłużyć do symetrii całego Hamiltonianu

Na rodzinie neutralnych danych spełniających pełny Gauss zmieniamy tylko
jedno łącze. Pochodne energii JR są równe −2q i +2q. Energia bozonowa
jest po obu stronach identyczna dla każdego parametru. Nie ograniczamy
zachowania postulowanej symetrii poza tą rodziną ani energii magnetycznej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation (gridLink_zero)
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

open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict (colourDivergence_axis colour_mixed colourPair
  fullEnergyWith higgsMatter)

namespace NoExtension

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}

def D : DiracField n := fun _ => ((1,0),0)
def P : DiracField n := fun _ => (0,(1,0))
def probe (A : LinkArray n) : State2 n := ((D,P),A,0)

theorem constraint (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    ∀ x, G q (push hu q (probe A)).val x = 0 := by
  apply (push_gauss hu q (probe A)).mpr
  intro x K hK
  simp only [probe,colourDivergence_axis hu,join,colour_mixed hu hK]
  simp [D,P,diracDensity,normSq,diracInner,pairInner,colourPair,divergence,diff]

theorem current (r q : ℝ) :
    twoSpeciesCurrent (n := n) r q 0 D P 2 0 = 2 := by
  norm_num [D,P,twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,chiralLinkCurrent,
    wilsonLinkCurrent,gridLink_zero,pairInner,pauli,linearStep]

def cost (u : SeedPair) (c : Couplings) (q : ℝ) (A : LinkArray n) (p d : DiracField n) :=
  jrEnergy c.m c.r c.gY (embed u q A) (constantHiggs u) (join u p d)

theorem variation (hu : normSq u = 1) (c : Couplings) (q : ℝ) :
    HasDerivAt (fun t => cost (n := n) u c q (bump 0 2 0 t) (C D) (C P) -
      cost (n := n) u c q (bump 0 2 0 t) P D) (4*q) 0 := by
  have hh (p d : DiracField n) := jrEnergy_variation_twoSpecies hu c.m c.r c.gY q
    0 (constantHiggs u) p d 2 0
  refine ((hh (C D) (C P)).sub (hh P D)).congr_deriv ?_
  rw [exchange_current,Pi.neg_apply,Pi.neg_apply,current]
  ring

theorem energy_iff (hu : normSq u = 1) (c : Couplings) (W : Links n → ℝ)
    (q : ℝ) (A : LinkArray n) :
    total c W (push hu q (exchange (probe A))).val = total c W (push hu q (probe A)).val ↔
      cost u c q A (C D) (C P) = cost u c q A P D := by
  simp only [total,SeedCore.V5.B1General.H,fullEnergyWith,higgsMatter,push,axisState,
    exchange,probe,add_right_inj]
  rfl

theorem different (hu : normSq u = 1) (c : Couplings) (W : Links n → ℝ) (hq : q ≠ 0) :
    ∃ t : ℝ, total c W (push hu q (exchange (probe (bump 0 2 0 t)))).val ≠
      total c W (push hu q (probe (bump 0 2 0 t))).val := by
  by_contra! h
  have he : (fun t => cost (n := n) u c q (bump 0 2 0 t) (C D) (C P) -
      cost (n := n) u c q (bump 0 2 0 t) P D) = fun _ => 0 :=
    funext fun t => sub_eq_zero.mpr ((energy_iff hu c W q _).mp (h t))
  have hd := variation (n := n) hu c q
  rw [he] at hd
  exact mul_ne_zero (by norm_num) hq (hd.unique (hasDerivAt_const _ _))

/-- Nawet zgodność operacji jedynie na osiowych danych z G = 0 jest niemożliwa. -/
theorem no_extension (hu : normSq u = 1) (c : Couplings) (W : Links n → ℝ)
    (hq : q ≠ 0) {T : Data n → Data n}
    (ht : ∀ s, (∀ x, G q (push hu q s).val x = 0) → T (push hu q s) = push hu q (exchange s)) :
    ¬Symmetry c W q T := by
  intro hs
  obtain ⟨t,hne⟩ := different hu c W hq
  have he := hs.energy (push hu q (probe (bump (n := n) 0 2 0 t)))
  rw [ht _ (constraint hu q _)] at he
  exact hne he

end NoExtension
end SeedCore.V5.CPTest
