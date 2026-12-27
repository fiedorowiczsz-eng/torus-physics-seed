import SeedCore.V5.Zeeman.B7WilsonOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# B7.2. Interfejs unitarnej przestrzeni skończeniewymiarowej

Wbudowana norma pól funkcyjnych v4 jest normą maksimum. Do teorii
spektralnej przenosimy pole na ℓ² przez jawne rozpisanie czterech
współrzędnych. Ta zmiana modelu zachowuje iloczyn innerD, krotność,
różniczkowalność rodziny i elementy macierzowe pochodnej.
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

abbrev Hilbert (n : Fin 3 → ℕ) := EuclideanSpace ℂ (Sites n × Fin 4)

def coordinates (Ψ : DiracField n) (p : Sites n × Fin 4) : ℂ :=
  ![(Ψ p.1).1.1, (Ψ p.1).1.2, (Ψ p.1).2.1, (Ψ p.1).2.2] p.2

def coordinateEquiv (n : Fin 3 → ℕ) : DiracField n ≃ₗ[ℂ] ((Sites n × Fin 4) → ℂ) where
  toFun := coordinates
  invFun v x := ((v (x,0), v (x,1)), (v (x,2), v (x,3)))
  left_inv _ := rfl
  right_inv := by
    intro v
    funext p
    obtain ⟨x,i⟩ := p
    fin_cases i <;> rfl
  map_add' := by
    intro U V
    funext p
    obtain ⟨x,i⟩ := p
    fin_cases i <;> rfl
  map_smul' := by
    intro c U
    funext p
    obtain ⟨x,i⟩ := p
    fin_cases i <;> rfl

def toHilbert (n : Fin 3 → ℕ) : DiracField n ≃L[ℂ] Hilbert n :=
  (coordinateEquiv n).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Sites n × Fin 4) ℂ).symm

theorem toHilbert_inner (Φ Ψ : DiracField n) :
    inner ℂ (toHilbert n Φ) (toHilbert n Ψ) = innerD Φ Ψ := by
  change (∑ p, coordinates Ψ p * star (coordinates Φ p)) = _
  rw [Fintype.sum_prod_type, innerD]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_four]
  change ((Ψ x).1.1 * star (Φ x).1.1 + (Ψ x).1.2 * star (Φ x).1.2 +
    (Ψ x).2.1 * star (Φ x).2.1 + (Ψ x).2.2 * star (Φ x).2.2) = _
  unfold diracInner pairInner
  ring

theorem toHilbert_norm_sq (Ψ : DiracField n) : ‖toHilbert n Ψ‖ ^ 2 = normD2 Ψ := by
  have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toHilbert n Ψ)
  rw [toHilbert_inner, innerD_self] at hh
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hh.symm

theorem fromHilbert_norm_sq (u : Hilbert n) :
    normD2 ((toHilbert n).symm u) = ‖u‖ ^ 2 := by
  rw [← toHilbert_norm_sq, ContinuousLinearEquiv.apply_symm_apply]

def transport (n : Fin 3 → ℕ) :
    (DiracField n →L[ℂ] DiracField n) ≃L[ℂ] (Hilbert n →L[ℂ] Hilbert n) :=
  (toHilbert n).arrowCongr (toHilbert n)

theorem transport_apply (T : DiracField n →L[ℂ] DiracField n) (Ψ : DiracField n) :
    transport n T (toHilbert n Ψ) = toHilbert n (T Ψ) := by
  rw [transport, ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_apply_apply]

variable [∀ a, NeZero (n a)]

def ham (m r q : ℝ) (A : LinkArray n) : Hilbert n →L[ℂ] Hilbert n :=
  transport n (operator m r q A)

def dHam (r q : ℝ) (A D : LinkArray n) : Hilbert n →L[ℂ] Hilbert n :=
  transport n (dOperator r q A D)

theorem ham_apply (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    ham m r q A (toHilbert n Ψ) = toHilbert n (diracWilsonH m r q A Ψ) :=
  transport_apply _ _

theorem dHam_apply (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    dHam r q A D (toHilbert n Ψ) = toHilbert n (dH r q A D Ψ) :=
  transport_apply _ _

theorem ham_symmetric (m r q : ℝ) (A : LinkArray n) :
    (ham m r q A).toLinearMap.IsSymmetric := by
  intro u v
  obtain ⟨Φ,rfl⟩ := (toHilbert n).surjective u
  obtain ⟨Ψ,rfl⟩ := (toHilbert n).surjective v
  change inner ℂ (ham m r q A (toHilbert n Φ)) (toHilbert n Ψ) =
    inner ℂ (toHilbert n Φ) (ham m r q A (toHilbert n Ψ))
  rw [ham_apply, ham_apply, toHilbert_inner, toHilbert_inner, hermitian]

theorem ham_selfAdjoint (m r q : ℝ) (A : LinkArray n) : IsSelfAdjoint (ham m r q A) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (ham_symmetric m r q A)

theorem ham_contDiff (m r q : ℝ) {A : ℝ → LinkArray n} (hA : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (fun B => ham m r q (A B)) :=
  ((transport n).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp (operator_contDiff m r q hA)

theorem ham_path_contDiff (m r q : ℝ) (A D : LinkArray n) :
    ContDiff ℝ 1 (fun B => ham m r q (path A D B)) :=
  ((transport n).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp (operator_path_contDiff m r q A D)

theorem ham_hasDerivAt (m r q : ℝ) {A : ℝ → LinkArray n} {D : LinkArray n} {t : ℝ}
    (hA : HasDerivAt A D t) :
    HasDerivAt (fun B => ham m r q (A B)) (dHam r q (A t) D) t :=
  ((transport n).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (operator_hasDerivAt m r q hA)

theorem ham_eigen_iff (m r q : ℝ) (A : LinkArray n) (E : ℝ) (Ψ : DiracField n) :
    ham m r q A (toHilbert n Ψ) = (E : ℂ) • toHilbert n Ψ ↔ Eigen m r q A E Ψ := by
  rw [ham_apply, ← map_smul, (toHilbert n).injective.eq_iff]
  rfl

theorem ham_finrank (m r q : ℝ) (A : LinkArray n) (E : ℝ) :
    Module.finrank ℂ (Module.End.eigenspace (ham m r q A).toLinearMap (E : ℂ)) =
      Module.finrank ℂ (Module.End.eigenspace (operator m r q A).toLinearMap (E : ℂ)) := by
  let S := Module.End.eigenspace (operator m r q A).toLinearMap (E : ℂ)
  have heq : Module.End.eigenspace (ham m r q A).toLinearMap (E : ℂ) =
      S.map (toHilbert n).toLinearEquiv.toLinearMap := by
    ext v
    obtain ⟨Ψ,rfl⟩ := (toHilbert n).surjective v
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_map]
    change ham m r q A (toHilbert n Ψ) = (E : ℂ) • toHilbert n Ψ ↔
      ∃ Φ, Φ ∈ S ∧ toHilbert n Φ = toHilbert n Ψ
    rw [ham_eigen_iff, ← eigen_mem]
    constructor
    · exact fun h => ⟨Ψ, h, rfl⟩
    · rintro ⟨Φ, hΦ, h⟩
      exact (toHilbert n).injective h ▸ hΦ
  rw [heq]
  exact ((toHilbert n).toLinearEquiv.submoduleMap S).finrank_eq.symm

theorem dHam_chiral (r q : ℝ) (A D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    {Ψ : DiracField n} (hc : Chiral s Ψ) :
    inner ℂ (toHilbert n Ψ) (dHam r q A D (toHilbert n Ψ)) =
      (shift s r q A D Ψ : ℂ) := by
  rw [dHam_apply, toHilbert_inner, chiral_dH r q A D hs hc]

theorem hf_hilbert {m r q t : ℝ} {A : ℝ → LinkArray n} {D : LinkArray n}
    {v : ℝ → Hilbert n} {E : ℝ → ℝ} (hA : HasDerivAt A D t) (hv : ContinuousAt v t)
    (hn : ‖v t‖ = 1)
    (he : ∀ᶠ B in 𝓝 t, ham m r q (A B) (v B) = (E B : ℂ) • v B)
    {s : ℝ} (hs : s ^ 2 = 1) (hc : Chiral s ((toHilbert n).symm (v t))) :
    HasDerivAt E (shift s r q (A t) D ((toHilbert n).symm (v t))) t := by
  let Ψ := fun B => (toHilbert n).symm (v B)
  have hΨ : ContinuousAt Ψ t := (toHilbert n).symm.continuous.continuousAt.comp hv
  have hn' : normD2 (Ψ t) = 1 := by
    unfold Ψ
    rw [fromHilbert_norm_sq, hn, one_pow]
  have he' : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B) := by
    filter_upwards [he] with B hb
    rw [← ham_eigen_iff]
    simpa only [Ψ, ContinuousLinearEquiv.apply_symm_apply] using hb
  exact hf_chiral_normalized hA hΨ hn' he' hs hc

end SeedCore.V5.B7Wilson
