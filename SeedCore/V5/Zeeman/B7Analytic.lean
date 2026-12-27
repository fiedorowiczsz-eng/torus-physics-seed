import SeedCore.V5.Zeeman.B7Applied
import SeedCore.V5.Rellich.B7RelAction

/-!
Arbitrary regularity order of the Wilson family. In particular use the
analytic implicit-function theorem at a simple eigenvalue for affine
links. The proof on vectors follows the C¹ computation in B7WilsonOperator.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open Filter Topology
open scoped InnerProductSpace ContDiff

namespace SeedCore.V5.B7Applied
open B7Rel B7Wilson
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]


variable {k : ℕ∞ω}

omit [∀ a, NeZero (n a)] in
theorem regular_phase (q : ℝ) {A : ℝ → LinkArray n} (hA : ContDiff ℝ k A)
    (a : Fin 3) (x : Sites n) : ContDiff ℝ k (fun B => gridLink q (A B) a x) := by
  have ho : ContDiff ℝ k ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hr : ContDiff ℝ k rot := by
    rw [show rot = fun θ : ℝ => (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) from
      funext rot_eq_cos_sin]
    fun_prop
  have he : (fun B => gridLink q (A B) a x) = fun B => rot (q * A B a x) :=
    funext fun _ => fourierPhase_eq _
  rw [he]
  exact hr.comp (contDiff_const.mul (contDiff_pi.mp (contDiff_pi.mp hA a) x))

theorem regular_apply (m r q : ℝ) {A : ℝ → LinkArray n} (hA : ContDiff ℝ k A)
    (Ψ : DiracField n) : ContDiff ℝ k (fun B => diracWilsonH m r q (A B) Ψ) := by
  have hf (a : Fin 3) (x : Sites n) : ContDiff ℝ k (fun B => star (gridLink q (A B) a x)) :=
    Complex.conjCLE.contDiff.comp (regular_phase q hA a x)
  have hc (a : Fin 3) (u : WeylField n) (x : Sites n) :
      ContDiff ℝ k (fun B => covDiff q (A B) a u x) := by
    unfold covDiff
    exact ContDiff.const_smul (2 : ℂ)⁻¹ (((hf a x).smul_const (u (after a x))).sub
      ((regular_phase q hA a (before a x)).smul_const (u (before a x))))
  have hk (s : ℝ) (u : WeylField n) (x : Sites n) :
      ContDiff ℝ k (fun B => weylKin s q (A B) u x) := by
    unfold weylKin
    refine ContDiff.sum fun a _ => ?_
    let P : SeedPair →ₗ[ℂ] SeedPair :=
      { toFun := pauli a
        map_add' := pauli_add a
        map_smul' := pauli_smul a }
    exact ContDiff.const_smul (-(s : ℂ) * Complex.I)
      ((P.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp (hc a u x))
  have hw (u : WeylField n) (x : Sites n) :
      ContDiff ℝ k (fun B => massWilsonOp m r q (A B) u x) := by
    unfold massWilsonOp wilsonLap
    refine (contDiff_const (c := (m : ℂ) • u x)).add
      (ContDiff.const_smul ((r / 2 : ℝ) : ℂ) (ContDiff.sum fun a _ => ?_))
    exact ((contDiff_const (c := (2 : ℂ) • u x)).sub
      ((hf a x).smul_const (u (after a x)))).sub
      ((regular_phase q hA a (before a x)).smul_const (u (before a x)))
  exact contDiff_pi.mpr fun x =>
    ((hk 1 (left Ψ) x).add (hw (right Ψ) x)).prodMk
      ((hk (-1) (right Ψ) x).add (hw (left Ψ) x))

theorem hamiltonian (m r q : ℝ) {A : ℝ → LinkArray n} (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (fun B => ham m r q (A B)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  refine contDiffAt_of_actions (H := fun B => (ham m r q (A B)).toLinearMap) ?_
  intro w
  obtain ⟨Ψ,rfl⟩ := (toHilbert n).surjective w
  change ContDiffAt ℝ k (fun B => ham m r q (A B) (toHilbert n Ψ)) t
  simp_rw [ham_apply]
  exact ((toHilbert n).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
    (regular_apply m r q hA Ψ) |>.contDiffAt

theorem analytic_wilson {m r q E s : ℝ} {Ψ : DiracField n} {A : LinkArray n}
    (hn : Ψ ≠ 0) (he : Eigen m r q A E Ψ)
    (hr : Module.finrank ℂ (Module.End.eigenspace (operator m r q A).toLinearMap (E:ℂ)) = 1)
    (hs : s^2 = 1) (hc : Chiral s Ψ) (D : LinkArray n) :
    ∃ e v, WilsonBranch ω m r q (path A D) 0 E Ψ e v ∧
      HasDerivAt e (shift s r q A D Ψ / normD2 Ψ) 0 ∧
      (deriv e 0 = 0 ↔ r = 0 ∨ q = 0 ∨ linkSum D (orbital q A Ψ) = 0) ∧
      |deriv e 0| ≤ 3 * |q| * ‖D‖ * |r| := by
  have hh := hamiltonian m r q (show ContDiff ℝ ω (path A D) by unfold path; fun_prop)
  obtain ⟨e,v,hb⟩ := branch (t := 0) (E := E) hh.contDiffAt hn
    (by rw [path_zero]; exact he) (by rw [path_zero]; exact hr)
  have hh' := slope hb (path_hasDerivAt A D 0) hs hc
  rw [path_zero] at hh'
  exact ⟨e,v,hb,hh'⟩

open B7Wilson.SimpleExample

theorem analytic_simple :
    ∃ e v, IsBranch ω (fun B => (family B).toLinearMap) 0 4 initial initial e v ∧
      HasDerivAt e (-1/3) 0 ∧ deriv e 0 ≠ 0 :=
  nonzero_at_four (hamiltonian 2 1 1
    (show ContDiff ℝ ω (path background landau) by unfold path; fun_prop)).contDiffAt

end SeedCore.V5.B7Applied
