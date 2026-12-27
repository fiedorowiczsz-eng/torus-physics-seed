import SeedCore.V5.Zeeman.B7WilsonFree
import SeedCore.V5.Zeeman.B7WilsonHF

/-!
# B7.2. Zanik dla kierunków poprzecznych przy A = 0

D_a(x) = D_a(x-a) obejmuje potencjały stałe, zwykłe liniowe cechowanie
Landaua i symetryczne na reprezentantach torusa. Wtedy znika całe działanie
pochodnej Wilsona na chiralnym stanie własnym, a nie tylko przekątna.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

open Filter

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def Transverse (D : LinkArray n) : Prop := ∀ a x, D a (before a x) = D a x

theorem transverse_constant (d : Fin 3 → ℝ) :
    Transverse (n := n) (fun a _ => d a) := fun _ _ => rfl

theorem transverse_landau {a b : Fin 3} (hab : a ≠ b) (f : Fin (n b) → ℝ) :
    Transverse (n := n) (fun j x => if j = a then f (x b) else 0) := by
  intro j x
  by_cases h : j = a
  · subst j
    simp only [before, Function.update_of_ne hab.symm]
  · simp only [ite_eq_right h]

theorem Transverse.add {D F : LinkArray n} (hd : Transverse D) (hf : Transverse F) :
    Transverse (D + F) := by
  intro a x
  simp only [Pi.add_apply, hd a x, hf a x]

theorem Transverse.smul {D : LinkArray n} (hd : Transverse D) (t : ℝ) :
    Transverse (t • D) := by
  intro a x
  simp only [Pi.smul_apply, hd a x]

theorem transverse_symmetric {a b : Fin 3} (hab : a ≠ b)
    (f : Fin (n a) → ℝ) (g : Fin (n b) → ℝ) :
    Transverse (n := n) ((-1 / 2 : ℝ) • (fun (j : Fin 3) (x : Sites n) => if j = a then g (x b) else 0) +
      (1 / 2 : ℝ) • (fun (j : Fin 3) (x : Sites n) => if j = b then f (x a) else 0)) :=
  ((transverse_landau (n := n) hab g).smul _).add
    ((transverse_landau (n := n) (Ne.symm hab) f).smul _)

theorem dLap_free_zero (q : ℝ) {D : LinkArray n} (hd : Transverse D)
    {u : WeylField n} (hu : ∀ a x, u (after a x) = u (before a x)) :
    dLap q 0 D u = 0 := by
  funext x
  rw [dLap_explicit]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [hd a x, hu a x, gridLink_zero, gridLink_zero, star_one, sub_self]

theorem free_transverse_wilson {m r q E s : ℝ} {D : LinkArray n} (hd : Transverse D)
    (hs : s ^ 2 = 1) {Ψ : DiracField n} (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ) :
    dWilson r q 0 D Ψ = 0 := by
  have hn := free_chiral_neighbors hs hc he
  have hl := dLap_free_zero q hd (u := left Ψ) (fun a x => congrArg Prod.fst (hn a x))
  have hr := dLap_free_zero q hd (u := right Ψ) (fun a x => congrArg Prod.snd (hn a x))
  funext x
  simp [dWilson, hl, hr]

theorem free_transverse_matrix {m r q E s : ℝ} {D : LinkArray n} (hd : Transverse D)
    (hs : s ^ 2 = 1) {Φ Ψ : DiracField n} (hΦ : Chiral s Φ) (hc : Chiral s Ψ)
    (he : Eigen m r q 0 E Ψ) :
    innerD Φ (dH r q 0 D Ψ) = 0 := by
  rw [dH, free_transverse_wilson hd hs hc he, add_zero, chiral_kinetic_zero q 0 D hs hΦ hc]

theorem free_transverse_hf {m r q t s : ℝ} {A : ℝ → LinkArray n} {D : LinkArray n}
    {Ψ : ℝ → DiracField n} {E : ℝ → ℝ} (hA : HasDerivAt A D t) (h0 : A t = 0)
    (hd : Transverse D) (hΨ : ContinuousAt Ψ t) (hn : Ψ t ≠ 0)
    (he : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B))
    (hs : s ^ 2 = 1) (hc : Chiral s (Ψ t)) : HasDerivAt E 0 t := by
  have h := hellmann_feynman hA hΨ hn he
  have he0 := he.self_of_nhds
  rw [h0] at he0 h
  rwa [free_transverse_matrix hd hs hc hc he0, Complex.zero_re, zero_div] at h

/-- Dla każdego chiralnego wektora własnego w tle zerowym prąd orbitalny
zmienia znak przy przesunięciu wzdłuż własnej osi. -/
theorem free_orbital_anti {m r q E s : ℝ}
    (hs : s ^ 2 = 1) {Ψ : DiracField n} (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ)
    (a : Fin 3) (x : Sites n) : orbital q 0 Ψ a (before a x) = -orbital q 0 Ψ a x := by
  have hn := free_chiral_neighbors hs hc he a x
  have hd (u v : DiracSpinor) : diracInner v u = star (diracInner u v) := by
    rw [diracInner, diracInner, star_add, pairInner_conj, pairInner_conj]
  rw [orbital, orbital, gridLink_zero, gridLink_zero, star_one, one_mul, one_mul, after_before,
    hn, hd (Ψ x) (Ψ (before a x)), Complex.star_def, Complex.conj_im]

/-- Brak dowolności kierunku D w twierdzeniu o zaniku jest istotny.
Przekątna zależy dokładnie od części naprzemiennej D na tych łączach. -/
theorem free_moment_difference {m r q E s : ℝ} (D : LinkArray n)
    (hs : s ^ 2 = 1) {Ψ : DiracField n} (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ) :
    2 * linkSum D (orbital q 0 Ψ) =
      linkSum (fun a x => D a x - D a (before a x)) (orbital q 0 Ψ) := by
  unfold linkSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hshift :
      (∑ x, D a (before a x) * orbital q 0 Ψ a (before a x)) =
        ∑ x, D a x * orbital q 0 Ψ a x :=
    Equiv.sum_comp (translation (n := n) a).symm (fun x => D a x * orbital q 0 Ψ a x)
  simp_rw [free_orbital_anti hs hc he, mul_neg, Finset.sum_neg_distrib] at hshift
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

end SeedCore.V5.B7Wilson
