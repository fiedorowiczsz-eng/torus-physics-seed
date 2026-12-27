import SeedCore.V5.LiePotential.BchATransport
import SeedCore.V5.LiePotential.BchAClassification

/-!
# Dokładny zakres działań bez wymogu ciągłości

Pełne prawo grupowe jest możliwe, o ile każdy element dopuszcza
bijekcję o żądanej własności. Na cienkim torusie lokalne znaki
dopuszczają nawet spójne działanie zachowujące energię, kosztem
nieciągłości co najmniej jednego obrotu globalnego.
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

theorem projection_iff (hs : SubgroupLaws S) (q : ℝ) :
    HasAction q S (fun _ => 0) ↔
      ∀ g ∈ S, g ∈ globalSet n ∨ (q ≠ 0 ∧ CentralJumps g) := by
  rw [action_iff_bijections hs]
  constructor
  · intro h g hg
    obtain ⟨E,hE⟩ := h g hg
    by_cases hq : q = 0
    · subst q
      left
      apply ContinuousLift.zero_lift (q := 0)
      have hp : project 0 (E 0) = project 0 0 := by
        funext i x
        rw [project,project,link_neutral,link_neutral]
      exact hp.symm.trans (hE 0).1
    exact Or.inr ⟨hq,injective_requires_central hq g E E.injective (fun A => (hE A).1)⟩
  · intro h g hg
    rcases h g hg with hc | ⟨hq,hc⟩
    · obtain ⟨E,_,hE⟩ := constant_bijection q g hc
      exact ⟨E,fun A => ⟨(hE A).1,rfl⟩⟩
    obtain ⟨E,hE⟩ := (bijection_iff hq g).mpr hc
    exact ⟨E,fun A => ⟨hE A,rfl⟩⟩

theorem magnetic_iff (hs : SubgroupLaws S) (q : ℝ) :
    HasAction q S energy ↔
      ∀ g ∈ S, g ∈ globalSet n ∨ (q ≠ 0 ∧ Thin n ∧ CentralJumps g) := by
  rw [action_iff_bijections hs]
  exact forall_congr' fun g => forall_congr' fun _ =>
    (preserves_bijective_iff q g).trans (preserves_iff q g)

theorem signed_action (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (hq : q ≠ 0) :
    HasAction q {g : Gauge n | CentralJumps g} (fun _ => 0) :=
  (projection_iff (laws_of_contains (ContinuousLift.signed_subgroup n)) q).mpr
    fun _ hg => Or.inr ⟨hq,hg⟩

theorem thin_signed_action (hq : q ≠ 0) (hn : Thin n) :
    HasAction q {g : Gauge n | CentralJumps g} energy :=
  (magnetic_iff (laws_of_contains (ContinuousLift.signed_subgroup n)) q).mpr
    fun _ hg => Or.inr ⟨hq,hn,hg⟩

theorem discontinuous_global (hs : ContainsGlobal S) (hne : S ≠ globalSet n)
    {T : Gauge n → Potential n → Potential n}
    (hl : ∀ g ∈ S, ∀ A, Lifts q g A (T g A))
    (h₁ : ∀ A, T (identityGauge n) A = A)
    (hm : ∀ g ∈ S, ∀ k ∈ S, ∀ A, T (product g k) A = T g (T k A)) :
    ∃ g ∈ globalSet n, ¬ Continuous (T g) := by
  by_contra! h
  exact hne ((ContinuousLift.action_iff q hs).mp ⟨T,hl,h,h₁,hm⟩)

theorem thin_contrast (hq : q ≠ 0) (hn : Thin n) {b : Fin 3} (hb : 1 < n b) :
    HasAction q {g : Gauge n | CentralJumps g} energy ∧
      ¬ ContinuousLift.Accepts q {g : Gauge n | CentralJumps g} :=
  ⟨thin_signed_action hq hn,ContinuousLift.signed_obstruction q hb⟩

end AbstractLift

end SeedCore.V5.BchA
