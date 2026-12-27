import SeedCore.V5.LiePotential.BchAGroup

/-!
# Maksymalność grupy obrotów globalnych

Różnowartościowość wyklucza niecentralne skoki. Po podzieleniu
przez obrót globalny zostają znaki. Ich działanie musi komutować
ze wszystkimi obrotami globalnymi i dlatego zachowywać zero.
To wyklucza także każdy ujemny skok, nawet na cienkim torusie.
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

namespace ContinuousLift

open Displacement (rotate)
variable {n : Fin 3 → ℕ} {q : ℝ}

variable [∀ i, NeZero (n i)] {S : Set (Gauge n)} {T : Gauge n → Potential n → Potential n}

/-- Wystarczają naturalne obroty globalne, bez jakiejkolwiek
ciągłości transformacji nieglobalnych. -/
theorem maximal_natural (hq : q ≠ 0) (hs : ContainsGlobal S)
    (hl : ∀ g ∈ S, ∀ A, Lifts q g A (T g A))
    (hr : ∀ g ∈ globalSet n, T g = rotate g)
    (h₁ : ∀ A, T (identityGauge n) A = A)
    (hm : ∀ g ∈ S, ∀ k ∈ S, ∀ A, T (product g k) A = T g (T k A)) :
    S = globalSet n := by
  refine Set.Subset.antisymm ?_ hs.contains
  intro g hg
  have hi : Function.Injective (T g) := by
    have hv (A : Potential n) : T g.dagger (T g A) = A := by
      rw [← hm g.dagger (hs.inverse g hg) g hg,inverse_product,h₁]
    exact Function.LeftInverse.injective hv
  have hc := injective_requires_central hq g (T g) hi (hl g hg)
  let k := diagonal n (su2_dagger (g.property 0))
  let s := product g k
  have hk : k ∈ globalSet n := fun _ => rfl
  have hsm : s ∈ S := hs.multiply g hg k (hs.contains hk)
  have hz (a : Gauge n) (ha : a ∈ globalSet n) : T a 0 = 0 := by
    rw [hr a ha]
    funext i x
    exact map_zero (adjMap (a.unitary 0))
  have hf (a : Gauge n) (ha : a ∈ globalSet n) : rotate a (T s 0) = T s 0 := by
    have he : product s a = product a s := sign_commutes (relative_sign hc) a
    rw [← hr a ha,← hm a (hs.contains ha) s hsm,← he,hm s hsm a (hs.contains ha),hz a ha]
  have he : T s 0 = 0 := fixed_zero hf
  unfold s at he
  rw [hm g hg k (hs.contains hk),hz k hk] at he
  have h := hl g hg 0
  rw [he] at h
  exact zero_lift h

/-- Podgrupa ma zawierać wszystkie stałe cechowania. Ciągłości
względem potencjałów wymagamy tylko dla tych stałych cechowań. -/
theorem action_iff (q : ℝ) (hs : ContainsGlobal S) :
    Accepts q S ↔ S = globalSet n := by
  constructor
  · rintro ⟨T,hl,hc,h₁,hm⟩
    by_cases hq : q = 0
    · subst q
      refine Set.Subset.antisymm ?_ hs.contains
      intro g hg
      apply zero_lift (q := 0)
      have he := hl g hg 0
      have hp : project 0 (T g 0) = project 0 0 := by
        funext i x
        rw [project,project,link_neutral,link_neutral]
      exact hp.symm.trans he
    exact maximal_natural hq hs hl
      (fun g hg => (lattice hq (hc g hg) (hl g (hs.contains hg))).2) h₁ hm
  · rintro rfl
    exact global_action q n

/-- Skoki centralne to dokładnie lokalne znaki nałożone na jedną ramę. -/
theorem signed_iff (g : Gauge n) :
    CentralJumps g ↔ ∀ x, g.val x = g.val 0 ∨ g.val x = -g.val 0 := by
  refine ⟨Displacement.signs,?_⟩
  intro h i x
  rw [jump]
  rcases h x with hx | hx <;> rcases h (after i x) with hy | hy <;>
    simp [hx,hy,(g.unitary 0).2]

theorem signed_subgroup (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    ContainsGlobal {g : Gauge n | CentralJumps g} := by
  refine ⟨fun g hg => (signed_iff g).mpr (fun x => Or.inl (hg x)),?_,?_⟩
  · intro g hg k hk
    apply (signed_iff _).mpr
    intro x
    change g.val x * k.val x = g.val 0 * k.val 0 ∨
      g.val x * k.val x = -(g.val 0 * k.val 0)
    rcases Displacement.signs hg x with h | h <;> rcases Displacement.signs hk x with r | r <;>
      simp [h,r]
  · intro g hg
    apply (signed_iff _).mpr
    intro x
    change (g.val x)ᴴ = (g.val 0)ᴴ ∨ (g.val x)ᴴ = -(g.val 0)ᴴ
    rcases Displacement.signs hg x with h | h <;> simp [h]

theorem signed_obstruction (q : ℝ) {b : Fin 3} (hb : 1 < n b) :
    ¬ Accepts q {g : Gauge n | CentralJumps g} := by
  intro h
  have he := (action_iff q (signed_subgroup n)).mp h
  let g : Gauge n := wall b minus_one_su2
  have hg : g ∈ {f : Gauge n | CentralJumps f} := by
    apply (signed_iff _).mpr
    intro x
    by_cases hx : x b = 0 <;> simp [g,wall,hx]
  rw [he] at hg
  have hn := hg (after b 0)
  apply one_ne_minus
  simpa [g,wall,coord_ne hb] using hn.symm

end ContinuousLift

end SeedCore.V5.BchA
