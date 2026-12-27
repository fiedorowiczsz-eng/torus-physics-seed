import SeedCore.V5.Zeeman.B7WilsonBase

/-!
# B7.2. Pełna pochodna po potencjale

Różniczkujemy równocześnie potencjał i stan. Dla ustalonego stanu
otrzymujemy pochodną w przestrzeni wszystkich pól Diraca. W szczególności
nie zakładamy wzoru dla pochodnej działania operatora.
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

variable {n : Fin 3 → ℕ}

theorem left_hasDerivAt {Ψ : ℝ → DiracField n} {V : DiracField n} {t : ℝ}
    (hΨ : HasDerivAt Ψ V t) :
    HasDerivAt (fun B => left (Ψ B)) (left V) t :=
  hasDerivAt_pi.mpr fun x =>
    (ContinuousLinearMap.fst ℝ SeedPair SeedPair).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp hΨ x)

theorem right_hasDerivAt {Ψ : ℝ → DiracField n} {V : DiracField n} {t : ℝ}
    (hΨ : HasDerivAt Ψ V t) :
    HasDerivAt (fun B => right (Ψ B)) (right V) t :=
  hasDerivAt_pi.mpr fun x =>
    (ContinuousLinearMap.snd ℝ SeedPair SeedPair).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp hΨ x)

theorem pauli_hasDerivAt (a : Fin 3) {v : ℝ → SeedPair} {w : SeedPair} {t : ℝ}
    (hv : HasDerivAt v w t) : HasDerivAt (fun B => pauli a (v B)) (pauli a w) t := by
  let L : SeedPair →ₗ[ℂ] SeedPair :=
    { toFun := pauli a
      map_add' := pauli_add a
      map_smul' := pauli_smul a }
  exact (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hv

variable {A : ℝ → LinkArray n} {D : LinkArray n} {t : ℝ}
  {u : ℝ → WeylField n} {v : WeylField n} {Ψ : ℝ → DiracField n} {V : DiracField n}

theorem dLink_hasDerivAt (q : ℝ) (hA : HasDerivAt A D t) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun B => gridLink q (A B) a x) (dLink q (A t) D a x) t :=
  hasDerivAt_gridLink q a x (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA a) x)

theorem dLink_star (q : ℝ) (A D : LinkArray n) (a : Fin 3) (x : Sites n) :
    star (dLink q A D a x) =
      -(((q * D a x : ℝ) : ℂ) * Complex.I * star (gridLink q A a x)) := by
  simp only [dLink, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

variable [∀ a, NeZero (n a)]

theorem dLap_explicit (q : ℝ) (A D : LinkArray n) (u : WeylField n) (x : Sites n) :
    dLap q A D u x =
      ∑ a : Fin 3,
        ((((q * D a x : ℝ) : ℂ) * Complex.I * star (gridLink q A a x)) • u (after a x) -
          (((q * D a (before a x) : ℝ) : ℂ) * Complex.I * gridLink q A a (before a x)) •
            u (before a x)) := by
  unfold dLap
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dLink_star, neg_smul, neg_neg]
  rfl

theorem wilsonLap_apply_hasDerivAt (q : ℝ) (hA : HasDerivAt A D t)
    (hu : HasDerivAt u v t) :
    HasDerivAt (fun B => wilsonLap q (A B) (u B))
      (wilsonLap q (A t) v + dLap q (A t) D (u t)) t := by
  refine hasDerivAt_pi.mpr fun x => ?_
  simp only [Pi.add_apply, wilsonLap, dLap, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hd := (hasDerivAt_pi.mp hu x).const_smul (2 : ℂ)
  have hf := (dLink_hasDerivAt q hA a x).star.smul (hasDerivAt_pi.mp hu (after a x))
  have hb := (dLink_hasDerivAt q hA a (before a x)).smul (hasDerivAt_pi.mp hu (before a x))
  refine ((hd.sub hf).sub hb).congr_deriv ?_
  abel

theorem covDiff_apply_hasDerivAt (q : ℝ) (hA : HasDerivAt A D t)
    (hu : HasDerivAt u v t) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun B => covDiff q (A B) a (u B) x)
      (covDiff q (A t) a v x + dCov q (A t) D a (u t) x) t := by
  have hf := (dLink_hasDerivAt q hA a x).star.smul (hasDerivAt_pi.mp hu (after a x))
  have hb := (dLink_hasDerivAt q hA a (before a x)).smul (hasDerivAt_pi.mp hu (before a x))
  refine ((hf.sub hb).const_smul (2 : ℂ)⁻¹).congr_deriv ?_
  rw [covDiff, dCov, ← smul_add]
  congr 1
  abel

theorem weylKin_apply_hasDerivAt (s q : ℝ) (hA : HasDerivAt A D t)
    (hu : HasDerivAt u v t) (x : Sites n) :
    HasDerivAt (fun B => weylKin s q (A B) (u B) x)
      (weylKin s q (A t) v x + dWeyl s q (A t) D (u t) x) t := by
  simp only [weylKin, dWeyl, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun a _ => ?_
  rw [← smul_add, ← pauli_add]
  exact (pauli_hasDerivAt a (covDiff_apply_hasDerivAt q hA hu a x)).const_smul
    (-(s : ℂ) * Complex.I)

theorem massWilson_apply_hasDerivAt (m r q : ℝ) (hA : HasDerivAt A D t)
    (hu : HasDerivAt u v t) (x : Sites n) :
    HasDerivAt (fun B => massWilsonOp m r q (A B) (u B) x)
      (massWilsonOp m r q (A t) v x + ((r / 2 : ℝ) : ℂ) • dLap q (A t) D (u t) x) t := by
  have hm := (hasDerivAt_pi.mp hu x).const_smul (m : ℂ)
  have hw := (hasDerivAt_pi.mp (wilsonLap_apply_hasDerivAt q hA hu) x).const_smul
    ((r / 2 : ℝ) : ℂ)
  refine (hm.add hw).congr_deriv ?_
  rw [Pi.add_apply, smul_add, massWilsonOp, add_assoc]

/-- Reguła iloczynu dla całego hamiltonianu, jako równość pól. -/
theorem diracWilsonH_apply_hasDerivAt (m r q : ℝ) (hA : HasDerivAt A D t)
    (hΨ : HasDerivAt Ψ V t) :
    HasDerivAt (fun B => diracWilsonH m r q (A B) (Ψ B))
      (diracWilsonH m r q (A t) V + dH r q (A t) D (Ψ t)) t := by
  refine hasDerivAt_pi.mpr fun x => ?_
  have hl := left_hasDerivAt hΨ
  have hr := right_hasDerivAt hΨ
  have h1 := (weylKin_apply_hasDerivAt 1 q hA hl x).add
    (massWilson_apply_hasDerivAt m r q hA hr x)
  have h2 := (weylKin_apply_hasDerivAt (-1) q hA hr x).add
    (massWilson_apply_hasDerivAt m r q hA hl x)
  refine (h1.prodMk h2).congr_deriv ?_
  apply Prod.ext <;>
    simp only [dH, dKinetic, dWilson, diracWilsonH, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
      unfold left right <;> abel

theorem wilsonLap_hasDerivAt (q : ℝ) (hA : HasDerivAt A D t) (u : WeylField n) :
    HasDerivAt (fun B => wilsonLap q (A B) u) (dLap q (A t) D u) t := by
  refine (wilsonLap_apply_hasDerivAt q hA (hasDerivAt_const t u)).congr_deriv ?_
  have hz : wilsonLap q (A t) 0 = 0 := by
    funext x
    simp [wilsonLap]
  rw [hz, zero_add]

theorem wilsonPart_hasDerivAt (r q : ℝ) (hA : HasDerivAt A D t) (Ψ : DiracField n) :
    HasDerivAt (fun B => wilsonPart r q (A B) Ψ) (dWilson r q (A t) D Ψ) t := by
  refine hasDerivAt_pi.mpr fun x => ?_
  exact ((hasDerivAt_pi.mp (wilsonLap_hasDerivAt q hA (right Ψ)) x).const_smul
    ((r / 2 : ℝ) : ℂ)).prodMk
    ((hasDerivAt_pi.mp (wilsonLap_hasDerivAt q hA (left Ψ)) x).const_smul ((r / 2 : ℝ) : ℂ))

theorem diracWilsonH_zero (m r q : ℝ) (A : LinkArray n) : diracWilsonH m r q A 0 = 0 := by
  have hp (a : Fin 3) : pauli a 0 = 0 := by
    simpa using pauli_smul a 0 0
  funext x
  apply Prod.ext <;> simp [diracWilsonH, weylKin, covDiff, hp, massWilsonOp, wilsonLap]

/-- Pochodna przy ustalonym stanie. -/
theorem diracWilsonH_hasDerivAt (m r q : ℝ) (hA : HasDerivAt A D t) (Ψ : DiracField n) :
    HasDerivAt (fun B => diracWilsonH m r q (A B) Ψ) (dH r q (A t) D Ψ) t := by
  refine (diracWilsonH_apply_hasDerivAt m r q hA (hasDerivAt_const t Ψ)).congr_deriv ?_
  rw [diracWilsonH_zero, zero_add]

theorem diracWilsonH_path_hasDerivAt (m r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    HasDerivAt (fun B => diracWilsonH m r q (path A D B) Ψ) (dH r q A D Ψ) 0 := by
  simpa only [path_zero] using diracWilsonH_hasDerivAt m r q (path_hasDerivAt A D 0) Ψ

end SeedCore.V5.B7Wilson
