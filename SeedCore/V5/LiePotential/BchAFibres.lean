import SeedCore.V5.LiePotential.BchAAxes
import SeedCore.V5.LiePotential.BchAField
import SeedCore.L5_BargmannPhaseAndBlochFiber
import Mathlib.Analysis.Real.Cardinality

/-!
# Nierówne liczności włókien eksponenty

Logarytmy obrotu z sin(t) ≠ 0 należą do jednego ciągu indeksowanego
liczbami całkowitymi. Nad I istnieje rodzina różnowartościowa indeksowana
liczbami rzeczywistymi. Używamy jej na jednym wybranym łączu.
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

open SeedCore.V5.B1Restrict (axis)
open SeedCore.L5_BargmannPhaseAndBlochFiber (blochHiggs_eq_iff_hopf_phase)
variable {n : Fin 3 → ℕ} {q t : ℝ} {u : SeedPair}

theorem countable_log (hu : normSq u = 1) (hq : q ≠ 0) (ht : Real.sin t ≠ 0) :
    Set.Countable {A : Color | link q A = hopfRot t u} := by
  let L : ℤ → Color := fun k => ((t + 2 * Real.pi * k) / q) • fromSeed u
  apply (Set.countable_range L).mono
  intro A h
  change link q A = hopfRot t u at h
  have ha := logarithm_on_axis hu ht h
  rw [ha, link_axis hu] at h
  obtain ⟨k,hk⟩ := (hopf_eq_iff_mod hu _ _).mp h
  have he : (t + 2 * Real.pi * k) / q = axis u A.val := by
    rw [div_eq_iff hq]
    linarith
  exact ⟨k, by unfold L; rw [he, ← ha]⟩

theorem countable_full_fibre (hu : normSq u = 1) (hq : q ≠ 0) (ht : Real.sin t ≠ 0) :
    Set.Countable {B : Potential n | project q B = fun _ _ => hopfRot t u} := by
  have hs : Set.Countable {f : Sites n → Color | ∀ x, link q (f x) = hopfRot t u} :=
    Set.countable_pi (s := fun _ : Sites n => {A : Color | link q A = hopfRot t u})
      fun _ => countable_log hu hq ht
  apply (Set.countable_pi (s := fun _ : Fin 3 =>
    {f : Sites n → Color | ∀ x, link q (f x) = hopfRot t u}) fun _ => hs).mono
  intro B h i x
  exact congrFun (congrFun h i) x

def scaleRay (r : ℝ) : ℝ := (Real.sqrt (1 + r ^ 2))⁻¹

def ray (r : ℝ) : SeedPair := (scaleRay r, (r : ℂ) * scaleRay r)

theorem ray_unit (r : ℝ) : normSq (ray r) = 1 := by
  have hp : (1 + r ^ 2) ≠ 0 := by positivity
  simp only [normSq, ray, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    scaleRay, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + r ^ 2)]
  rw [← one_add_mul, mul_inv_cancel₀ hp]

theorem ray_injective : Function.Injective (fun r => fromSeed (ray r)) := by
  intro r s h
  have he : blochHiggs (ray r) = blochHiggs (ray s) := congrArg Subtype.val h
  obtain ⟨z,hz⟩ := (blochHiggs_eq_iff_hopf_phase _ _).mp he
  have h1 : (scaleRay s : ℂ) = rot z * scaleRay r := congrArg Prod.fst hz
  have h2 : (s : ℂ) * scaleRay s = rot z * ((r : ℂ) * scaleRay r) := congrArg Prod.snd hz
  have hn : (scaleRay s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold scaleRay; positivity)
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ hn
  rw [h2, h1]
  ring

def roundLog (q r : ℝ) : Color := (2 * Real.pi / q) • fromSeed (ray r)

theorem roundLog_injective (hq : q ≠ 0) : Function.Injective (roundLog q) := by
  intro r s he
  have hn := div_ne_zero (show 2 * Real.pi ≠ 0 by positivity) hq
  exact ray_injective ((smul_right_inj hn).mp he)

theorem roundLog_one (hq : q ≠ 0) (r : ℝ) : link q (roundLog q r) = 1 := by
  rw [roundLog, link_axis (ray_unit r), mul_div_cancel₀ _ hq]
  simp [hopfRot]

theorem continuum_in_fibre (hq : q ≠ 0) {U : Links n}
    (hu : ∀ i x, IsSU2Mat (U i x)) {i : Fin 3} {x : Sites n} (hx : U i x = 1) :
    ∃ F : ℝ → Potential n, Function.Injective F ∧ ∀ r, project q (F r) = U := by
  obtain ⟨A,hA⟩ := project_surjective hq hu
  let F : ℝ → Potential n := fun r j y => if j = i ∧ y = x then roundLog q r else A j y
  refine ⟨F, ?_, ?_⟩
  · intro r s he
    apply roundLog_injective hq
    simpa [F] using congrFun (congrFun he i) x
  · intro r
    funext j y
    by_cases h : j = i ∧ y = x
    · obtain ⟨rfl,rfl⟩ := h
      simp [project, F, roundLog_one hq, hx]
    · simpa only [project, F, ite_eq_right h] using congrFun (congrFun hA j) y

end SeedCore.V5.BchA
