import SeedCore.V5.Sector.JetDirac
import Mathlib.Tactic.DeriveFintype
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

/-! The two signs of the electromagnetic phase are included explicitly.
The number of generators is finite even for an arbitrary real charge. -/

variable {n : Fin 3 → ℕ}

inductive Label (n : Fin 3 → ℕ)
  | matter (other : Bool) (x : Sites n) (hand spin im : Bool)
  | maxwell (electric : Bool) (i : Fin 3) (x : Sites n)
  | radius (momentum : Bool) (x : Sites n)
  | phase (other : Bool) (i : Fin 3) (x : Sites n) (im : Bool)
  deriving Fintype

def part : Bool → ℂ → ℝ
  | false => Complex.re
  | true => Complex.im

def select {Y : Type} : Bool → Y × Y → Y
  | false => Prod.fst
  | true => Prod.snd

def phaseSign : Bool → ℝ → ℝ
  | false => id
  | true => Neg.neg

def label (q : ℝ) : Label n → RadialState n → ℝ
  | .matter d x k j u => fun s => part u (select j (select k (select d s.1 x)))
  | .maxwell e i x => fun s => select e s.2.1 i x
  | .radius p x => fun s => select p s.2.2 x
  | .phase d i x u => fun s => part u (gridLink (phaseSign d q) s.2.1.1 i x)

def generated (q : ℝ) : Subalgebra ℝ (RadialState n → ℝ) :=
  Algebra.adjoin ℝ (Set.range (label q))

theorem generated_fg (q : ℝ) : (generated (n := n) q).FG :=
  Subalgebra.fg_def.mpr ⟨_,Set.finite_range (label q),rfl⟩

theorem has_label (q : ℝ) (i : Label n) : Rg (generated q) (label q i) :=
  Algebra.subset_adjoin (Set.mem_range_self i)

theorem has_part {X : Type} {A : Subalgebra ℝ (X → ℝ)} {f : X → ℂ}
    (h : Cg A f) (i : Bool) : Rg A (fun x => part i (f x)) := by
  cases i
  · exact h.1
  · exact h.2

theorem has_spin {X : Type} {A : Subalgebra ℝ (X → ℝ)} {f : X → DiracSpinor}
    (h : Dg A f) (k j u : Bool) :
    Rg A (fun x => part u (select j (select k (f x)))) := by
  cases k <;> cases j
  · exact has_part h.1.1 u
  · exact has_part h.1.2 u
  · exact has_part h.2.1 u
  · exact has_part h.2.2 u

theorem generated_spin (q : ℝ) (d : Bool) (x : Sites n) :
    Dg (generated q) (fun s : RadialState n => select d s.1 x) := by
  have hh (k j : Bool) : Cg (generated q) (fun s : RadialState n =>
      select j (select k (select d s.1 x))) :=
    ⟨has_label q (.matter d x k j false),has_label q (.matter d x k j true)⟩
  exact ⟨⟨hh false false,hh false true⟩,⟨hh true false,hh true true⟩⟩

theorem generated_phase (q : ℝ) (d : Bool) :
    Phases (generated q) (phaseSign d q) (fun s : RadialState n => s.2.1.1) :=
  fun i x => ⟨has_label q (.phase d i x false),has_label q (.phase d i x true)⟩

theorem generated_A (q : ℝ) (i : Fin 3) (x : Sites n) :
    Rg (generated q) (fun s : RadialState n => s.2.1.1 i x) :=
  has_label q (.maxwell false i x)

theorem generated_E (q : ℝ) (i : Fin 3) (x : Sites n) :
    Rg (generated q) (fun s : RadialState n => s.2.1.2 i x) :=
  has_label q (.maxwell true i x)

theorem generated_phi (q : ℝ) (x : Sites n) :
    Rg (generated q) (fun s : RadialState n => s.2.2.1 x) := has_label q (.radius false x)

theorem generated_pi (q : ℝ) (x : Sites n) :
    Rg (generated q) (fun s : RadialState n => s.2.2.2 x) := has_label q (.radius true x)

end SeedCore.V5.Polynomial
