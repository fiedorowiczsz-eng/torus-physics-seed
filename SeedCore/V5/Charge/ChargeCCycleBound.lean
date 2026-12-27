import SeedCore.V5.Charge.ChargeCCycle
import SeedCore.V5.Charge.ChargeCCurrentExact

/-!
# Dokładny warunek z prądem na każdym torusie o co najmniej dwóch punktach

Na cyklu długości dwa do ograniczenia liczby smaków wystarczy
sztywność obu czystych sfer. Na większym torusie mamy mocniejszy
wynik o rzeczywistej liniowości na całym włóknie.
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

def pickAxis (b : Bool) (p u : DiracSpinor) : IsoSpinor :=
  if b then ![u,p] else ![p,u]

theorem pick_cancel (b : Bool) {p u v z : DiracSpinor}
    (h₁ : diracDensity p - diracDensity u = 1) (h₂ : diracDensity z - diracDensity v = 1) :
    Cancel (pickAxis b p u) (pickAxis b v z) := by
  cases b <;> simp [Cancel,pickAxis] <;> linarith

theorem pick_number (b : Bool) (p u : DiracSpinor) :
    jrDensity (pickAxis b p u) = diracDensity p + diracDensity u := by
  cases b <;> simp [jrDensity,pickAxis,Fin.sum_univ_two,add_comm]

theorem pick_inner (b : Bool) (p u v z : DiracSpinor) :
    (jrInner (pickAxis b p u) (pickAxis b v z)).re =
      (diracInner p v).re + (diracInner u z).re := by
  cases b <;> simp [jrInner,pickAxis,Fin.sum_univ_two,add_comm]

theorem pick_phase (b : Bool) (q t : ℝ) (p : DiracSpinor) :
    turnDW q t (pickAxis b p 0) = pickAxis b (phase (if b then q else -q) t • p) 0 := by
  cases b <;> simp [pickAxis,turnDW]

variable {ι : Type} [Fintype ι] {d : Model ι} {q : ℝ} {a : Fin 3}
variable {n : Fin 3 → ℕ} [∀ c, NeZero (n c)] {x y : Sites n}
variable {F : SiteEncoding n ι} {Φ : Scalar n}

theorem Observables.sphere (h : Observables d q Φ F) (hq : q ≠ 0)
    (hc : TwoCycle a x y) (b : Bool) :
    SphereTest d.weight (fun p u => F x (pickAxis b p u))
      (fun v z => backImage d q a (F y) (pickAxis b v z)) := by
  constructor
  · intro p u v z hp hv
    simpa only [pick_number] using h.cycle_bound hc (pick_cancel b hp hv)
  · intro p u v z hp hv
    have he := h.cycle_pair hq hc (pick_cancel b hp hv) 0
    have hz (U : Multiplet ι) : turnFamily d.Q 0 U = U := by
      funext i
      rw [turnFamily,(phase_character _).start,one_smul]
    rwa [hz,turnDW_start,pick_inner] at he

theorem CurrentLift.cycle_axis (h : CurrentLift d q Φ F) (hq : q ≠ 0)
    (hc : TwoCycle a x y) (b : Bool) :
    ∃ i j, i ≠ j ∧ d.Q i = (if b then q else -q) ∧ d.Q j = (if b then q else -q) := by
  have hh := h.toObservables.sphere hq hc b
  have hs : (if b then q else -q) ≠ 0 := by cases b <;> simp [hq]
  apply hh.multiplicity hs
  · intro p hp t
    apply hh.phase_eq d.positive hp
    intro v z hv
    have hx : diracDensity p - diracDensity 0 = 1 := by rw [hp,(spin_zero_iff _).mpr rfl,sub_zero]
    have he := h.toObservables.cycle_pair hq hc (pick_cancel b hx hv) t
    rw [pick_phase,pick_inner] at he
    simpa [diracInner,pairInner] using he
  · exact fun p _ => (h.ends_law hc.ne (pickAxis b p 0)).1
  · intro p hp
    rw [(h.ends_law hc.ne (pickAxis b p 0)).2]
    cases b <;> simp [pickAxis,hp,(spin_zero_iff _).mpr rfl]

theorem CurrentLift.all_sizes (h : CurrentLift d q Φ F) (hq : q ≠ 0) (hxy : x ≠ y) :
    (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ i j, i ≠ j ∧ d.Q i = q ∧ d.Q j = q) := by
  by_cases hn : 3 ≤ Fintype.card (Sites n)
  · exact h.multiplicities hq hn
  obtain ⟨_,hc⟩ := short_cycle (lt_of_not_ge hn) hxy
  exact ⟨h.cycle_axis hq hc false,h.cycle_axis hq hc true⟩

theorem CurrentLift.four_required (h : CurrentLift d q Φ F) (hq : q ≠ 0) (hxy : x ≠ y) :
    4 ≤ Fintype.card ι :=
  four_indices (d := d) hq (h.all_sizes hq hxy).1 (h.all_sizes hq hxy).2

theorem current_lift_exact (d : Model ι) (hq : q ≠ 0) (hxy : x ≠ y) (Φ : Scalar n) :
    (∃ F, CurrentLift d q Φ F) ↔
      (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q) := by
  refine ⟨fun ⟨_,h⟩ => h.all_sizes hq hxy,?_⟩
  rintro ⟨⟨i,j,hij,hi,hj⟩,⟨k,l,hkl,hk,hl⟩⟩
  exact ⟨_,copy_current_lift pole_unit hq hij hi hj hkl hk hl Φ⟩

end SeedCore.V5.ChargeC
