import SeedCore.V5.Sector.CPTestWeyl
import SeedCore.V5.Sector.CPTestBands

/-!
# Półokres z H, przeciwne chiralności i niezerowa rotacja prądu

Dwie naładowane przeciwnie gałęzie zajmują warstwy x₀ = 0 oraz x₀ = n₀/2.
Przy n₀ parzystym większym od 2 ich sąsiednia warstwa x₀ = 1 jest pusta.
Prąd D−P w kierunku 2 wynosi −2 na pierwszej warstwie i 0 na sąsiedniej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing

namespace Alternating

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

def L : DiracSpinor := ((1,0),0)
def R : DiracSpinor := (0,(1,0))
def data (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : State2 n := bandState 0 L R

theorem fixed (he : Even (n 0)) : halfAxis 0 (data n) = data n := bands_fixed 0 he _ _

theorem plane_shift (d : Sites n) (hd : d 0 = 0) : trans d (data n) = data n := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> funext x <;>
    simp [trans,data,bandState,shiftSpin,bands,hd]

theorem opposite : Weyl.Opposite (data n) := by
  constructor <;> funext x <;> simp only [Weyl.left,Weyl.right,data,bandState,bands] <;>
    split_ifs <;> simp [L,R]

theorem gram : diracDensity L = diracDensity R ∧ diracInner L R = 0 := by
  simp [L,R,diracDensity,normSq,diracInner,pairInner]

theorem gauss (hu : normSq u = 1) (q : ℝ) :
    gaussLaw q 0 (embed u q 0) (axisLinks u 0) (constantHiggs u) 0 (Weyl.jr u (data n)).1 :=
  bands_full_gauss hu 0 L R gram.1 gram.2 q 0

theorem at_zero (x : Sites n) (hx : x 0 = 0) :
    (data n).1.1 x = R ∧ (data n).1.2 x = L := by simp [data,bandState,bands,hx]

theorem at_one (he : Even (n 0)) (hl : 2 < n 0) (x : Sites n) (hx : x 0 = 1) :
    (data n).1.1 x = 0 ∧ (data n).1.2 x = 0 := by
  have hv : (1 : Fin (n 0)).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have hn : (1 : Fin (n 0)) ≠ 0 := by
    intro h
    rw [h,Fin.val_zero] at hv
    omega
  have hs : (1 : Fin (n 0)) + half n 0 0 ≠ 0 := by
    intro h
    have hm := (eq_neg_of_add_eq_zero_left (half_properties 0 he).2).symm
    have hh := eq_neg_of_add_eq_zero_left h
    rw [show -(half n 0 0) = half n 0 0 from congrFun hm 0] at hh
    have ht := ((period_two _).mp ⟨half_component_ne 0 he,
      congrFun (half_properties 0 he).2 0⟩).2
    rw [← hh,hv] at ht
    obtain ⟨k,hk⟩ := he
    omega
  simp [data,bandState,bands,hx,hn,hs]

def current (q : ℝ) : LinkArray n :=
  twoSpeciesCurrent 0 q 0 (data n).1.1 (data n).1.2

theorem jet (q : ℝ) : current (n := n) q 2 0 = -2 := by
  have h := at_zero (0 : Sites n) rfl
  have h' := at_zero (after 2 (0 : Sites n)) (by simp [after])
  norm_num [current,twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,chiralLinkCurrent,
    wilsonLinkCurrent,gridLink_zero,h.1,h.2,h'.1,h'.2,L,R,pairInner,pauli,linearStep]

theorem next_empty (he : Even (n 0)) (hl : 2 < n 0) (q : ℝ) :
    current (n := n) q 2 (after 0 0) = 0 := by
  have h := at_one he hl (after 0 (0 : Sites n)) (by simp [after])
  simp [current,twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,chiralLinkCurrent,
    wilsonLinkCurrent,h.1,h.2,pairInner]

theorem across (he : Even (n 0)) (hl : 2 < n 0) (q : ℝ) (x : Sites n) (hx : x 0 = 0) :
    current q 0 x = 0 := by
  have h := at_one he hl (after 0 x) (by simp [after,hx])
  simp [current,twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,chiralLinkCurrent,
    wilsonLinkCurrent,h.1,h.2,Weyl.pauli_zero,pairInner]

theorem curl_current (he : Even (n 0)) (hl : 2 < n 0) (q : ℝ) :
    flux (fun a x => q * current (n := n) q a x) 2 0 0 = -2 * q := by
  rw [flux,jet,across he hl q (after 2 0) (by simp [after]),next_empty he hl,across he hl q 0 rfl]
  ring

variable {q : ℝ} {z : ℝ → State2 n}

theorem flux_near (he : Even (n 0)) (hl : 2 < n 0) (hq : q ≠ 0)
    (hd : TwoFlow 0 0 q z) (h₀ : z 0 = data n) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ flux (z t).2.1 2 0 0 ≠ 0 := by
  let J := fun t a x => q * twoSpeciesCurrent 0 q (z t).2.1 (z t).1.1 (z t).1.2 a x
  have hz : flux (z 0).2.1 = 0 := by
    rw [h₀]
    exact funext fun a => funext fun b => funext (flux_zero a b)
  have hc : flux (J 0) 2 0 0 ≠ 0 := by
    dsimp only [J]
    rw [h₀]
    change flux (fun a x => q * current (n := n) q a x) 2 0 0 ≠ 0
    rw [curl_current he hl]
    exact mul_ne_zero (by norm_num) hq
  exact flux_initial_current (A := fun t => (z t).2.1) (E := fun t => (z t).2.2)
    (J := J) hd.2.2.1 hd.2.2.2 hz hc hε

theorem positive (hd : TwoFlow 0 0 q z) (h₀ : z 0 = data n) (t : ℝ) :
    0 < ∑ x, diracDensity ((z t).1.1 x) ∧ 0 < ∑ x, diracDensity ((z t).1.2 x) := by
  obtain ⟨hp,hm⟩ := twoSpecies_norms_conserved _ _ _ _ _ _ _ hd t 0
  rw [hp,hm,h₀]
  have hr := at_zero (0 : Sites n) rfl
  constructor
  · refine Finset.sum_pos' (fun _ _ => by unfold diracDensity normSq; positivity)
      ⟨0,Finset.mem_univ _,?_⟩
    rw [hr.1]
    norm_num [R,diracDensity,normSq]
  · refine Finset.sum_pos' (fun _ _ => by unfold diracDensity normSq; positivity)
      ⟨0,Finset.mem_univ _,?_⟩
    rw [hr.2]
    norm_num [L,diracDensity,normSq]

/-- Wygodne oszacowanie wyłącznie przez liczbę węzłów.
Na każdej warstwie gęstość dubletu wynosi 2, poza nimi 0. -/
theorem norm_bound (hu : normSq u = 1) :
    jrTotalNorm (Weyl.jr u (data n)) ≤ 2 * Fintype.card (Sites n) := by
  have hh (x : Sites n) : jrDensity ((Weyl.jr u (data n)).1 x) ≤ 2 := by
    simp only [Weyl.jr,data,bandState,join,jrDensity_mix hu,bands]
    split_ifs <;> norm_num [L,R,diracDensity,normSq]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => hh x
  simpa [jrTotalNorm,mul_comm] using hs

theorem sufficient (hu : normSq u = 1)
    (h : 96 * q ^ 2 * Fintype.card (Sites n) < Real.pi ^ 2) :
    capSmall u 0 0 0 q (Weyl.jr u (data n)) := by
  let s := Weyl.jr u (data n)
  have he : emEnergy s.2.1 s.2.2 = 0 := by
    change emEnergy (0 : LinkArray n) 0 = 0
    simp [emEnergy,flux_zero]
  have hn : jrTotalNorm s ≤ 2 * Fintype.card (Sites n) := norm_bound hu
  have hm := (abs_le.mp (jrEnergy_abs_le hu 0 0 0 q s.2.1 s.1)).2
  have hb : energyCeiling u 0 0 0 q s ≤ 12 * Fintype.card (Sites n) := by
    unfold energyCeiling jrCoupledEnergy
    rw [he]
    unfold jrTotalNorm at hn ⊢
    norm_num at hn hm ⊢
    linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2 * (2*q)^2 by positivity)) ?_
  linarith

end Alternating
end SeedCore.V5.CPTest
