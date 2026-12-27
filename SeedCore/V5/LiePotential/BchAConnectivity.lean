import SeedCore.V5.LiePotential.BchACut
import SeedCore.V5.LiePotential.BchAField

/-!
# Kiedy cechowanie na kracie można podnieść w sposób ciągły?

Poniższy warunek dotyczy jednej ustalonej funkcji g. Pozwalamy, aby
wynik na jednym łączu zależał od wszystkich potencjałów na kracie.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]

/-- Krawędzie periodyczne w trzech kierunkach łączą dowolny węzeł z zerem. -/
theorem constant_of_edges {D : Type*} (f : Sites n → D)
    (h : ∀ a x, f x = f (after a x)) (x : Sites n) : f x = f 0 := by
  have he (i : Fin 3) (y : Sites n) : f y = f (Function.update y i 0) := by
    have hu (k : ℕ) (hk : k < n i) :
        f (Function.update y i ⟨k,hk⟩) = f (Function.update y i 0) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k < n i := Nat.lt_of_succ_lt hk
        have hstep : (⟨k+1,hk⟩ : Fin (n i)) = ⟨k,hk'⟩ + 1 := by
          apply Fin.ext
          exact (Fin.val_add_one_of_lt' (i := ⟨k,hk'⟩) hk).symm
        rw [hstep, ← ih hk', h i (Function.update y i ⟨k,hk'⟩)]
        simp only [after, Function.update_self, Function.update_idem]
    simpa using hu (y i).val (y i).isLt
  have hx : Function.update (Function.update (Function.update x 0 0) 1 0) 2 0 = (0 : Sites n) := by
    funext j
    fin_cases j <;> simp
  exact (he 0 x).trans ((he 1 _).trans ((he 2 _).trans (congrArg f hx)))

/-- Wystarczy ciągłość przy ograniczeniu do rodzin stałych na wszystkich
łączach. W szczególności nie ratuje sytuacji zależność od odległych łączy. -/
theorem forced_global (q : ℝ) (g : Gauge n) (F : Potential n → Potential n)
    (hc : Continuous (fun X : Color => F (fun _ _ => X)))
    (hl : ∀ A, Lifts q g A (F A)) : ∀ x, g.val x = g.val 0 := by
  apply constant_of_edges
  intro i x
  apply (endpoint_lift_iff q (g.property x) (g.property (after i x))).mp
  refine ⟨fun X => F (fun _ _ => X) i x,
    (continuous_apply x).comp ((continuous_apply i).comp hc), ?_⟩
  intro X
  exact congrFun (congrFun (hl (fun _ _ => X)) i) x

/-- Równoważność dla całej przestrzeni potencjałów, także przy q=0.
Stałe g dopuszczają ciągłe podniesienie zachowujące energię. -/
theorem continuous_lift_iff (q : ℝ) (g : Gauge n) :
    (∃ F : Potential n → Potential n, Continuous F ∧ ∀ A, Lifts q g A (F A)) ↔
      ∀ x, g.val x = g.val 0 := by
  constructor
  · rintro ⟨F,hF,h⟩
    exact forced_global q g F
      (hF.comp (continuous_pi fun _ => continuous_pi fun _ => continuous_id)) h
  · intro hg
    refine ⟨fun A i x => adjMap (g.unitary 0) (A i x), ?_, ?_⟩
    · exact continuous_pi fun i => continuous_pi fun x =>
        (adjMap (g.unitary 0)).continuous.comp ((continuous_apply x).comp (continuous_apply i))
    · intro A
      funext i x
      change link q (adj (g.unitary 0) (A i x)) =
        g.val x * link q (A i x) * (g.val (after i x))ᴴ
      rw [link_conjugate, hg x, hg (after i x)]

end SeedCore.V5.BchA
