import SeedCore.V5.LiePotential.BchAOrbit

/-!
# Od pojedynczych bijekcji do spójnego działania

Dla każdego układu łączy U wybieramy taki obrót i taką bijekcję
logarytmów, która przenosi włókno U do włókna ustalonego reprezentanta
orbity. Przejście z U do V to złożenie pierwszej bijekcji z odwrotnością
drugiej. Środkowa para skraca się przy składaniu. Dowolny wspólny koszt
zachowywany przez wybrane bijekcje pozostaje zachowany po tej operacji.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace AbstractLift

open ContinuousLift (product globalSet ContainsGlobal)
variable {n : Fin 3 → ℕ} {S : Set (Gauge n)} {g : Gauge n}

variable [∀ i, NeZero (n i)] {q : ℝ} {cost : Potential n → ℝ}

def HasBijections (q : ℝ) (S : Set (Gauge n)) (cost : Potential n → ℝ) : Prop :=
  ∀ g ∈ S, ∃ E : Potential n ≃ Potential n, ∀ A,
    Lifts q g A (E A) ∧ cost (E A) = cost A

def HasAction (q : ℝ) (S : Set (Gauge n)) (cost : Potential n → ℝ) : Prop :=
  ∃ T : Gauge n → Potential n → Potential n,
    (∀ g ∈ S, ∀ A, Lifts q g A (T g A) ∧ cost (T g A) = cost A) ∧
    (∀ A, T (identityGauge n) A = A) ∧
    ∀ g ∈ S, ∀ k ∈ S, ∀ A, T (product g k) A = T g (T k A)

theorem bijections_of_action (hs : SubgroupLaws S) (h : HasAction q S cost) :
    HasBijections q S cost := by
  obtain ⟨T,hl,h₁,hm⟩ := h
  intro g hg
  have he : product g g.dagger = identityGauge n :=
    Subtype.ext (funext fun x => (g.unitary x).2)
  have hlft (A : Potential n) : T g.dagger (T g A) = A := by
    rw [← hm g.dagger (hs.inverse g hg) g hg,ContinuousLift.inverse_product,h₁]
  have hrgt (A : Potential n) : T g (T g.dagger A) = A := by
    rw [← hm g hg g.dagger (hs.inverse g hg),he,h₁]
  exact ⟨⟨T g,T g.dagger,hlft,hrgt⟩,hl g hg⟩

def transport (q : ℝ) (Q : Links n → Potential n ≃ Potential n)
    (g : Gauge n) (A : Potential n) : Potential n :=
  (Q (move g (project q A))).symm (Q (project q A) A)

variable {Q : Links n → Potential n ≃ Potential n} {frame : Links n → Gauge n}

theorem transport_projects (hs : SubgroupLaws S)
    (hn : ∀ U, move (frame U) U = representative hs U)
    (hl : ∀ U A, Lifts q (frame U) A (Q U A))
    (hg : g ∈ S) (A : Potential n) :
    project q (transport q Q g A) = move g (project q A) := by
  have he (U : Links n) (B : Potential n) :
      project q (Q U B) = move (frame U) (project q B) := hl U B
  apply move_injective (frame (move g (project q A)))
  rw [← he,transport,Equiv.apply_symm_apply,he,hn,hn,representative_eq hs hg]

theorem transport_cost (hc : ∀ U A, cost (Q U A) = cost A)
    (q : ℝ) (g : Gauge n) (A : Potential n) : cost (transport q Q g A) = cost A := by
  have he := hc (move g (project q A)) (transport q Q g A)
  rw [transport,Equiv.apply_symm_apply,hc] at he
  exact he.symm

theorem transport_identity (q : ℝ) (Q : Links n → Potential n ≃ Potential n)
    (A : Potential n) : transport q Q (identityGauge n) A = A := by
  rw [transport,move_identity,Equiv.symm_apply_apply]

theorem transport_product (g k : Gauge n) (A : Potential n)
    (hl : project q (transport q Q k A) = move k (project q A)) :
    transport q Q (product g k) A = transport q Q g (transport q Q k A) := by
  change (Q (move (product g k) (project q A))).symm (Q (project q A) A) =
    (Q (move g (project q (transport q Q k A)))).symm
      (Q (project q (transport q Q k A)) (transport q Q k A))
  rw [hl,move_product,transport,Equiv.apply_symm_apply]

theorem action_of_bijections (hs : SubgroupLaws S) (h : HasBijections q S cost) :
    HasAction q S cost := by
  choose k hk hn using representative_mem hs
  choose Q hQ using fun U => h (k U) (hk U)
  have hl (g : Gauge n) (hg : g ∈ S) (A : Potential n) :
      project q (transport q Q g A) = move g (project q A) :=
    transport_projects hs hn (fun U B => (hQ U B).1) hg A
  refine ⟨transport q Q,?_,transport_identity q Q,?_⟩
  · intro g hg A
    exact ⟨hl g hg A,transport_cost (fun U B => (hQ U B).2) q g A⟩
  · intro g _ j hj A
    exact transport_product g j A (hl j hj A)

theorem action_iff_bijections (hs : SubgroupLaws S) (q : ℝ) (cost : Potential n → ℝ) :
    HasAction q S cost ↔ HasBijections q S cost :=
  ⟨bijections_of_action hs,action_of_bijections hs⟩

end AbstractLift

end SeedCore.V5.BchA
