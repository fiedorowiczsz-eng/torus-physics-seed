import SeedCore.V5.Zeeman.B7WilsonHF
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# B7.2. Operator zespolony i jego pochodna w normie operatorowej

Liniowość wynika tu z hermitowskości i niezdegenerowania iloczynu skalarnego.
Różniczkowalność na ustalonych wektorach wystarcza w wymiarze skończonym.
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

theorem innerD_ext {U V : DiracField n} (h : ∀ Φ, innerD Φ U = innerD Φ V) : U = V := by
  by_contra hn
  have hh : innerD (U - V) (U - V) = 0 := by
    rw [innerD_sub_left, ← innerD_star (U - V) U, ← innerD_star (U - V) V, h, sub_self]
  rw [innerD_self, Complex.ofReal_eq_zero] at hh
  exact (normD2_pos (sub_ne_zero.mpr hn)).ne' hh

def hermitianCLM (T : DiracField n → DiracField n)
    (h : ∀ Φ Ψ, innerD Φ (T Ψ) = innerD (T Φ) Ψ) :
    DiracField n →L[ℂ] DiracField n :=
  LinearMap.toContinuousLinearMap
    { toFun := T
      map_add' := by
        intro U V
        apply innerD_ext
        intro Φ
        rw [h, innerD_add, innerD_add, h Φ U, h Φ V]
      map_smul' := by
        intro c U
        apply innerD_ext
        intro Φ
        change innerD Φ (T (c • U)) = innerD Φ (c • T U)
        rw [h, innerD_smul, innerD_smul, h Φ U] }

variable [∀ a, NeZero (n a)]

def operator (m r q : ℝ) (A : LinkArray n) : DiracField n →L[ℂ] DiracField n :=
  hermitianCLM (diracWilsonH m r q A) (hermitian m r q A)

def dOperator (r q : ℝ) (A D : LinkArray n) : DiracField n →L[ℂ] DiracField n :=
  hermitianCLM (dH r q A D) (dH_hermitian r q A D)

theorem operator_apply (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    operator m r q A Ψ = diracWilsonH m r q A Ψ := rfl

theorem dOperator_apply (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    dOperator r q A D Ψ = dH r q A D Ψ := rfl

theorem eigen_mem (m r q : ℝ) (A : LinkArray n) (E : ℝ) (Ψ : DiracField n) :
    Ψ ∈ Module.End.eigenspace (operator m r q A).toLinearMap (E : ℂ) ↔
      Eigen m r q A E Ψ :=
  Module.End.mem_eigenspace_iff

theorem Eigen.smul {m r q E : ℝ} {A : LinkArray n} {U : DiracField n}
    (hu : Eigen m r q A E U) (c : ℂ) : Eigen m r q A E (c • U) :=
  (eigen_mem m r q A E _).mp
    (Submodule.smul_mem _ c ((eigen_mem m r q A E _).mpr hu))

theorem Eigen.add {m r q E : ℝ} {A : LinkArray n} {U V : DiracField n}
    (hu : Eigen m r q A E U) (hv : Eigen m r q A E V) :
    Eigen m r q A E (U + V) :=
  (eigen_mem m r q A E _).mp (Submodule.add_mem _ ((eigen_mem m r q A E _).mpr hu)
    ((eigen_mem m r q A E _).mpr hv))

theorem Eigen.sub {m r q E : ℝ} {A : LinkArray n} {U V : DiracField n}
    (hu : Eigen m r q A E U) (hv : Eigen m r q A E V) :
    Eigen m r q A E (U - V) :=
  (eigen_mem m r q A E _).mp (Submodule.sub_mem _ ((eigen_mem m r q A E _).mpr hu)
    ((eigen_mem m r q A E _).mpr hv))

/-- Jednowymiarowość przestrzeni własnej liczymy nad ℂ. -/
theorem simple_of_unique {m r q E : ℝ} {A : LinkArray n} {Ψ : DiracField n}
    (hn : Ψ ≠ 0) (he : Eigen m r q A E Ψ)
    (hu : ∀ Φ, Eigen m r q A E Φ → ∃ c : ℂ, Φ = c • Ψ) :
    Module.finrank ℂ (Module.End.eigenspace (operator m r q A).toLinearMap (E : ℂ)) = 1 := by
  have heq : Module.End.eigenspace (operator m r q A).toLinearMap (E : ℂ) =
      Submodule.span ℂ {Ψ} := by
    ext Φ
    rw [eigen_mem, Submodule.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hu Φ h
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      exact he.smul c
  rw [heq]
  exact finrank_span_singleton hn

omit [∀ a, NeZero (n a)] in
theorem gridLink_contDiff (q : ℝ) {A : ℝ → LinkArray n} (hA : ContDiff ℝ 1 A)
    (a : Fin 3) (x : Sites n) : ContDiff ℝ 1 (fun B => gridLink q (A B) a x) := by
  have ho : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hr : ContDiff ℝ 1 rot := by
    rw [show rot = fun θ : ℝ => (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) from
      funext rot_eq_cos_sin]
    fun_prop
  have he : (fun B => gridLink q (A B) a x) = fun B => rot (q * A B a x) :=
    funext fun _ => fourierPhase_eq _
  rw [he]
  exact hr.comp (contDiff_const.mul (contDiff_pi.mp (contDiff_pi.mp hA a) x))

theorem operator_apply_contDiff (m r q : ℝ) {A : ℝ → LinkArray n} (hA : ContDiff ℝ 1 A)
    (Ψ : DiracField n) : ContDiff ℝ 1 (fun B => diracWilsonH m r q (A B) Ψ) := by
  have hf (a : Fin 3) (x : Sites n) : ContDiff ℝ 1 (fun B => star (gridLink q (A B) a x)) :=
    Complex.conjCLE.contDiff.comp (gridLink_contDiff q hA a x)
  have hc (a : Fin 3) (u : WeylField n) (x : Sites n) :
      ContDiff ℝ 1 (fun B => covDiff q (A B) a u x) := by
    unfold covDiff
    exact ContDiff.const_smul (2 : ℂ)⁻¹ (((hf a x).smul_const (u (after a x))).sub
      ((gridLink_contDiff q hA a (before a x)).smul_const (u (before a x))))
  have hk (s : ℝ) (u : WeylField n) (x : Sites n) :
      ContDiff ℝ 1 (fun B => weylKin s q (A B) u x) := by
    unfold weylKin
    refine ContDiff.sum fun a _ => ?_
    let P : SeedPair →ₗ[ℂ] SeedPair :=
      { toFun := pauli a
        map_add' := pauli_add a
        map_smul' := pauli_smul a }
    exact ContDiff.const_smul (-(s : ℂ) * Complex.I)
      ((P.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp (hc a u x))
  have hw (u : WeylField n) (x : Sites n) :
      ContDiff ℝ 1 (fun B => massWilsonOp m r q (A B) u x) := by
    unfold massWilsonOp wilsonLap
    refine (contDiff_const (c := (m : ℂ) • u x)).add
      (ContDiff.const_smul ((r / 2 : ℝ) : ℂ) (ContDiff.sum fun a _ => ?_))
    exact ((contDiff_const (c := (2 : ℂ) • u x)).sub
      ((hf a x).smul_const (u (after a x)))).sub
      ((gridLink_contDiff q hA a (before a x)).smul_const (u (before a x)))
  exact contDiff_pi.mpr fun x =>
    ((hk 1 (left Ψ) x).add (hw (right Ψ) x)).prodMk
      ((hk (-1) (right Ψ) x).add (hw (left Ψ) x))

section ComplexLinear
open Module Function

omit [∀ a, NeZero (n a)] in
private theorem contDiff_of_apply {F : ℝ → DiracField n →L[ℂ] DiracField n}
    (h : ∀ u, ContDiff ℝ 1 (fun t => F t u)) : ContDiff ℝ 1 F := by
  let d := finrank ℂ (DiracField n)
  have hd : d = finrank ℂ (Fin d → ℂ) := (finrank_fin_fun ℂ).symm
  let e := ContinuousLinearEquiv.ofFinrankEq hd
  let T := (e.arrowCongr (1 : DiracField n ≃L[ℂ] DiracField n)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp F, ← T.symm_comp_self]
  exact (T.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp (contDiff_pi.mpr fun _ => h _)

omit [∀ a, NeZero (n a)] in
private theorem deriv_of_apply {F : ℝ → DiracField n →L[ℂ] DiracField n}
    {G : DiracField n →L[ℂ] DiracField n} {t : ℝ}
    (h : ∀ u, HasDerivAt (fun b => F b u) (G u) t) : HasDerivAt F G t := by
  let d := finrank ℂ (DiracField n)
  have hd : d = finrank ℂ (Fin d → ℂ) := (finrank_fin_fun ℂ).symm
  let e := ContinuousLinearEquiv.ofFinrankEq hd
  let T := (e.arrowCongr (1 : DiracField n ≃L[ℂ] DiracField n)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  have hT : HasDerivAt (fun b => T (F b)) (T G) t :=
    hasDerivAt_pi.mpr fun _ => h _
  have hh := (T.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hT
  change HasDerivAt (fun b => T.symm (T (F b))) (T.symm (T G)) t at hh
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hh
  exact hh

end ComplexLinear

theorem operator_contDiff (m r q : ℝ) {A : ℝ → LinkArray n} (hA : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (fun B => operator m r q (A B)) :=
  contDiff_of_apply (fun Ψ => operator_apply_contDiff m r q hA Ψ)

theorem operator_hasDerivAt (m r q : ℝ) {A : ℝ → LinkArray n} {D : LinkArray n} {t : ℝ}
    (hA : HasDerivAt A D t) :
    HasDerivAt (fun B => operator m r q (A B)) (dOperator r q (A t) D) t :=
  deriv_of_apply fun Ψ => diracWilsonH_hasDerivAt m r q hA Ψ

theorem operator_path_contDiff (m r q : ℝ) (A D : LinkArray n) :
    ContDiff ℝ 1 (fun B => operator m r q (path A D B)) :=
  operator_contDiff m r q (by unfold path; fun_prop)

end SeedCore.V5.B7Wilson
