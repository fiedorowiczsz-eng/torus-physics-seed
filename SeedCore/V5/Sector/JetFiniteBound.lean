import SeedCore.V5.Sector.JetFinite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Weryfikacja proponowanego rzędu

Wystarczy podać tożsamości dla najwyższego wiersza każdego łańcucha
pochodnych. Pozostałe wiersze przesuwają indeks o jeden. Taki certyfikat
można sprawdzać bez odwołania do noetherowskości.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.JetFinite

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type} [Fintype ι]

/-- Sprawdzalny warunek wystarczający. Dopuszczamy ciągłe współczynniki
zależne od stanu, także spoza algebry generowanej przez obserwable. -/
def ClosesAt (F : X → X) (f : ι → X → ℝ) (N : ℕ) : Prop :=
  (∀ i, ∀ k ≤ N, ContDiff ℝ 1 ((along F)^[k] (f i))) ∧
  ∀ i, ∃ c : ι × Fin (N + 1) → X → ℝ, (∀ q, Continuous (c q)) ∧
    ∀ x, (along F)^[N + 1] (f i) x =
      ∑ q, c q x * ((along F)^[q.2.val] (f q.1)) x

/-- Skończone generowanie ideału daje też certyfikat w pełnym układzie
wierszy. Przy powtórzeniu indeksu składamy jego współczynniki przez dodanie. -/
theorem Differential.exists_closesAt {F : X → X} {A : Subalgebra ℝ (X → ℝ)}
    (hd : Differential F A) [IsNoetherianRing A] {f : ι → X → ℝ} (hf : ∀ i, f i ∈ A) :
    ∃ N, ClosesAt F f N := by
  classical
  obtain ⟨m, p, c, hc, hspan⟩ := hd.finite_jet_span hf
  let N := Finset.univ.sup (fun j => (p j).2)
  have hN (j : Fin m) : (p j).2 ≤ N :=
    Finset.le_sup (f := fun l => (p l).2) (Finset.mem_univ j)
  let r (j : Fin m) : ι × Fin (N + 1) := ((p j).1, ⟨(p j).2, Nat.lt_succ_of_le (hN j)⟩)
  refine ⟨N, fun i k _ => (hd _ (hd.iterate_mem (hf i) k)).1, ?_⟩
  intro i
  refine ⟨fun q x => ∑ j, if q = r j then c (i, N + 1) j x else 0, ?_, ?_⟩
  · intro q
    apply continuous_finsetSum
    intro j _
    by_cases h : q = r j
    · simp only [ite_eq_left h]
      exact (hd _ (hc (i, N + 1) j)).1.continuous
    · simp only [ite_eq_right h]
      exact continuous_const
  · intro x
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Fintype.sum_ite_eq']
    exact hspan (i, N + 1) x

/-- Konkretny test wynikający z certyfikatu, bez założenia o algebrze. -/
theorem ClosesAt.test {F : X → X} {f : ι → X → ℝ} {N : ℕ}
    (h : ClosesAt F f N) {z : ℝ → X} (hz : ∀ t, HasDerivAt z (F (z t)) t) (u : ℝ) :
    (∀ t i, f i (z t) = 0) ↔ ∀ i, ∀ k ≤ N, (along F)^[k] (f i) (z u) = 0 := by
  classical
  constructor
  · intro hzero i k hk
    induction k generalizing u with
    | zero => exact hzero u i
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have hv := hasDerivAt_along (h.1 i k hk') (hz u)
      have he : (fun t => (along F)^[k] (f i) (z t)) = fun _ => 0 :=
        funext fun t => ih (u := t) hk'
      rw [he] at hv
      rw [Function.iterate_succ_apply']
      exact hv.unique (hasDerivAt_const _ _)
  · intro hu
    let g (p : ι × Fin (N + 1)) := (along F)^[p.2.val] (f p.1)
    have rows (p : ι × Fin (N + 1)) :
        ∃ c : ι × Fin (N + 1) → X → ℝ, (∀ q, Continuous (c q)) ∧
          ∀ x, along F (g p) x = ∑ q, c q x * g q x := by
      by_cases hp : p.2.val < N
      · let r : ι × Fin (N + 1) := (p.1, ⟨p.2.val + 1, Nat.succ_lt_succ hp⟩)
        refine ⟨fun q _ => if q = r then 1 else 0, fun _ => continuous_const, ?_⟩
        intro x
        have he : along F (g p) = g r :=
          (Function.iterate_succ_apply' (along F) p.2.val (f p.1)).symm
        rw [he]
        simp [ite_mul]
      · have he : p.2.val = N := by omega
        obtain ⟨c, hc, hrow⟩ := h.2 p.1
        refine ⟨c, hc, ?_⟩
        intro x
        change along F ((along F)^[p.2.val] (f p.1)) x = _
        rw [he, ← Function.iterate_succ_apply' (along F) N (f p.1)]
        exact hrow x
    choose c hc hrows using rows
    have hg (p : ι × Fin (N + 1)) : ContDiff ℝ 1 (g p) :=
      h.1 p.1 p.2.val (Nat.le_of_lt_succ p.2.isLt)
    have hzero := invariant_of_linear hg hc hrows hz (u := u)
      (fun p => hu p.1 p.2.val (Nat.le_of_lt_succ p.2.isLt))
    exact fun t i => hzero t (i, ⟨0, Nat.zero_lt_succ N⟩)

end SeedCore.V5.JetFinite
