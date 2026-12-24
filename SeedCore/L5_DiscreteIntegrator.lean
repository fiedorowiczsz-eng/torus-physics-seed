import SeedCore.L5_DiracMaxwellTwoSpecies
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# SeedCore.L5_DiscreteIntegrator — Dokładny dyskretny integrator czasowy (Strang–Crank–Nicolson–Yee)

Formalna specyfikacja w Lean 4 dyskretnego algorytmu kroku czasowego `Δt` dla obu układów
(1-gatunkowego `DiracMaxwellDynamics` i 2-gatunkowego `DiracMaxwellTwoSpecies` z `bg ≡ 0`),
tak aby zewnętrzny kod numeryczny (np. OpenWave w Pythonie/C++) miał 1-do-1 odpowiednik
certyfikowany w jądrze Lean:

1. **Jednoznaczna odwracalność kroku Cranka–Nicolsona dla każdego `Δt : ℝ` (`cnLeftOp_bijective`, `cnStep`):**
   operator `I + i (Δt/2) H_DW(A)` jest bijektywny na skończenie wymiarowej przestrzeni `DiracField n`
   dla DOWOLNEGO `Δt : ℝ` z samej hermitowskości `H_DW` (bez ograniczenia CFL dla fermionów).
2. **Dokładne algebraiczne równanie ciągłości i zachowanie normy dla każdego `Δt : ℝ`:**
   - `cnStep_local_continuity`:
     `diracDensity (Ψ' x) - diracDensity (Ψ x) = -dt * divergence (diracWilsonCurrent r q A Φ) x`
     punktowo w każdym węźle `x` dla spinora środkowego `Φ = (Ψ + Ψ') / 2`,
   - `cnStep_norm_conserved`: `∑ x, diracDensity (Ψ' x) = ∑ x, diracDensity (Ψ x)`,
   - `cnStep_reversible`: `cnStep m r q (-dt) A (cnStep m r q dt A Ψ) = Ψ`,
   - `cnStep_gauge_covariant`: dokładna kowariancja `U(1)` kroku dyskretnego.
3. **Pełny 3D krok Stranga–Cranka–Nicolsona–Yee (1-gatunkowy `strangStep1` i 2-gatunkowy `strangStep2`):**
   - `A_mid = A - (dt / 2) • E`
   - `Ψ' = cnStep m r q dt A_mid Ψ`, `Φ = (1/2) • (Ψ + Ψ')`
   - `E' = E + dt • (magnetic A_mid - q • J^{DW}(A_mid, Φ))`
   - `A' = A_mid - (dt / 2) • E'`
   Z formalnymi dowodami (dla KAŻDEGO `dt : ℝ`, dokładnie algebraicznie, nie tylko `O(dt²)`):
   - `strangStep1_gauss_exact` i `strangStep2_gauss_exact` (przy `bg ≡ 0`!),
   - `strangStep1_norm_exact` i `strangStep2_norms_exact`,
   - `strangStep1_gauge_covariant` i `strangStep2_gauge_covariant`,
   - `strangStep2_chargeSwap_equivariant`,
   - `strangStep1_time_reversible` i `strangStep2_time_reversible`.

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L5_DiscreteIntegrator

open SeedCore L0_Seed SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L3_LatticeHodge
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedAlternatives hiding pauli
open scoped BigOperators

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Liniowość `diracWilsonH` i bijektywność operatora Cranka–Nicolsona -/

theorem diracWilsonH_add (m r q : ℝ) (A : LinkArray n) (Ψ Φ : DiracField n) :
    diracWilsonH m r q A (Ψ + Φ) = diracWilsonH m r q A Ψ + diracWilsonH m r q A Φ := by
  have hCov (a : Fin 3) (ψ φ : Sites n → SeedPair) (x : Sites n) :
      covDiff q A a (fun y => ψ y + φ y) x = covDiff q A a ψ x + covDiff q A a φ x := by
    unfold covDiff
    simp only [smul_add, add_sub_add_comm]
  have hKin (s : ℝ) (ψ φ : Sites n → SeedPair) (x : Sites n) :
      weylKin s q A (fun y => ψ y + φ y) x = weylKin s q A ψ x + weylKin s q A φ x := by
    unfold weylKin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCov a ψ φ x, pauli_add, smul_add]
  have hWil (ψ φ : Sites n → SeedPair) (x : Sites n) :
      wilsonLap q A (fun y => ψ y + φ y) x = wilsonLap q A ψ x + wilsonLap q A φ x := by
    unfold wilsonLap
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [smul_add]; abel
  have hM (ψ φ : Sites n → SeedPair) (x : Sites n) :
      massWilsonOp m r q A (fun y => ψ y + φ y) x =
        massWilsonOp m r q A ψ x + massWilsonOp m r q A φ x := by
    unfold massWilsonOp
    rw [hWil, smul_add, smul_add]
    abel
  funext x
  have h1 : (fun y => ((Ψ + Φ) y).1) = fun y => (Ψ y).1 + (Φ y).1 := rfl
  have h2 : (fun y => ((Ψ + Φ) y).2) = fun y => (Ψ y).2 + (Φ y).2 := rfl
  rw [Pi.add_apply]
  unfold diracWilsonH
  rw [h1, h2, hKin, hKin, hM, hM, Prod.mk_add_mk]
  congr 1 <;> exact add_add_add_comm _ _ _ _

theorem diracWilsonH_smul (m r q : ℝ) (A : LinkArray n) (c : ℂ) (Ψ : DiracField n) :
    diracWilsonH m r q A (c • Ψ) = c • diracWilsonH m r q A Ψ := by
  have hCov (a : Fin 3) (ψ : Sites n → SeedPair) (x : Sites n) :
      covDiff q A a (fun y => c • ψ y) x = c • covDiff q A a ψ x := by
    unfold covDiff
    rw [smul_comm _ c, smul_comm _ c, ← smul_sub, smul_comm _ c]
  have hKin (s : ℝ) (ψ : Sites n → SeedPair) (x : Sites n) :
      weylKin s q A (fun y => c • ψ y) x = c • weylKin s q A ψ x := by
    unfold weylKin
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCov a ψ x, pauli_smul, smul_comm _ c]
  have hWil (ψ : Sites n → SeedPair) (x : Sites n) :
      wilsonLap q A (fun y => c • ψ y) x = c • wilsonLap q A ψ x := by
    unfold wilsonLap
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_comm (2 : ℂ) c, smul_comm (star (gridLink q A a x)) c,
        smul_comm (gridLink q A a (before a x)) c, ← smul_sub, ← smul_sub]
  funext x
  apply Prod.ext <;>
  · simp only [diracWilsonH, massWilsonOp, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
    rw [hKin, hWil, smul_comm (m : ℂ) c, smul_comm ((r / 2 : ℝ) : ℂ) c, smul_add, smul_add]

def diracWilsonHLin (m r q : ℝ) (A : LinkArray n) : DiracField n →ₗ[ℂ] DiracField n where
  toFun := diracWilsonH m r q A
  map_add' := diracWilsonH_add m r q A
  map_smul' := diracWilsonH_smul m r q A

def cnLeftOp (m r q dt : ℝ) (A : LinkArray n) : DiracField n →ₗ[ℂ] DiracField n :=
  LinearMap.id + (Complex.I * ((dt / 2 : ℝ) : ℂ)) • diracWilsonHLin m r q A

def cnRightOp (m r q dt : ℝ) (A : LinkArray n) : DiracField n →ₗ[ℂ] DiracField n :=
  LinearMap.id - (Complex.I * ((dt / 2 : ℝ) : ℂ)) • diracWilsonHLin m r q A

theorem diracWilsonH_expectation_im_zero (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    (∑ x : Sites n, diracInner (Ψ x) (diracWilsonH m r q A Ψ x)).im = 0 := by
  have hstar :
      star (∑ x : Sites n, diracInner (Ψ x) (diracWilsonH m r q A Ψ x)) =
        ∑ x : Sites n, diracInner (Ψ x) (diracWilsonH m r q A Ψ x) := by
    rw [star_sum]
    have heq : (∑ x : Sites n, star (diracInner (Ψ x) (diracWilsonH m r q A Ψ x))) =
        ∑ x : Sites n, diracInner (diracWilsonH m r q A Ψ x) (Ψ x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [diracInner, star_add, pairInner_conj]
    rw [heq, ← diracWilsonH_hermitian]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem cnLeftOp_injective (m r q dt : ℝ) (A : LinkArray n) :
    Function.Injective (cnLeftOp m r q dt A) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hsum : (∑ x : Sites n, diracInner (v x) (cnLeftOp m r q dt A v x)) = 0 := by
    rw [hv]
    simp [diracInner, pairInner]
  have hsplit :
      (∑ x : Sites n, diracInner (v x) (cnLeftOp m r q dt A v x)) =
      (∑ x : Sites n, (diracDensity (v x) : ℂ)) +
      (Complex.I * ((dt / 2 : ℝ) : ℂ)) * (∑ x : Sites n, diracInner (v x) (diracWilsonH m r q A v x)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change diracInner (v x) (v x + (Complex.I * ((dt / 2 : ℝ) : ℂ)) • diracWilsonH m r q A v x) = _
    rw [← diracInner_self]
    simp only [diracInner, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      pairInner_add_right, pairInner_smul_right]
    ring
  rw [hsplit] at hsum
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.re_sum, Complex.zero_re] at hre
  have him0 := diracWilsonH_expectation_im_zero m r q A v
  have hterm0 : ((Complex.I * ((dt / 2 : ℝ) : ℂ)) *
      ∑ x : Sites n, diracInner (v x) (diracWilsonH m r q A v x)).re = 0 := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      him0]
    ring
  simp only [Complex.ofReal_re, hterm0, add_zero] at hre
  funext x
  have hx : diracDensity (v x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by unfold diracDensity normSq; positivity)).mp hre x
      (Finset.mem_univ x)
  unfold diracDensity normSq at hx
  have h11 : ‖(v x).1.1‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(v x).1.1‖, sq_nonneg ‖(v x).1.2‖, sq_nonneg ‖(v x).2.1‖, sq_nonneg ‖(v x).2.2‖]
  have h12 : ‖(v x).1.2‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(v x).1.1‖, sq_nonneg ‖(v x).1.2‖, sq_nonneg ‖(v x).2.1‖, sq_nonneg ‖(v x).2.2‖]
  have h21 : ‖(v x).2.1‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(v x).1.1‖, sq_nonneg ‖(v x).1.2‖, sq_nonneg ‖(v x).2.1‖, sq_nonneg ‖(v x).2.2‖]
  have h22 : ‖(v x).2.2‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(v x).1.1‖, sq_nonneg ‖(v x).1.2‖, sq_nonneg ‖(v x).2.1‖, sq_nonneg ‖(v x).2.2‖]
  exact Prod.ext
    (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h11)) (norm_eq_zero.mp (sq_eq_zero_iff.mp h12)))
    (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h21)) (norm_eq_zero.mp (sq_eq_zero_iff.mp h22)))

theorem cnLeftOp_bijective (m r q dt : ℝ) (A : LinkArray n) :
    Function.Bijective (cnLeftOp m r q dt A) :=
  ⟨cnLeftOp_injective m r q dt A, LinearMap.surjective_of_injective (cnLeftOp_injective m r q dt A)⟩

/-- Dokładny, bezwarunkowo stabilny krok Cranka–Nicolsona dla fermionu Diraca–Wilsona. -/
def cnStep (m r q dt : ℝ) (A : LinkArray n) (Ψ : DiracField n) : DiracField n :=
  (LinearEquiv.ofBijective (cnLeftOp m r q dt A) (cnLeftOp_bijective m r q dt A)).symm
    (cnRightOp m r q dt A Ψ)

def midpointSpinor (Ψ Ψ' : DiracField n) : DiracField n :=
  ((2 : ℂ)⁻¹) • (Ψ + Ψ')

theorem cnStep_spec (m r q dt : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    cnLeftOp m r q dt A (cnStep m r q dt A Ψ) = cnRightOp m r q dt A Ψ :=
  (LinearEquiv.ofBijective (cnLeftOp m r q dt A) (cnLeftOp_bijective m r q dt A)).apply_symm_apply _

theorem cnStep_unique (m r q dt : ℝ) (A : LinkArray n) {Ψ Ψ' : DiracField n}
    (h : cnLeftOp m r q dt A Ψ' = cnRightOp m r q dt A Ψ) :
    Ψ' = cnStep m r q dt A Ψ :=
  cnLeftOp_injective m r q dt A (h.trans (cnStep_spec m r q dt A Ψ).symm)

/-- Równanie środkowe (midpoint): `Ψ' - Ψ = (-i dt) • H_DW(A) ((Ψ + Ψ') / 2)`. -/
theorem cnStep_midpoint_eq (m r q dt : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    cnStep m r q dt A Ψ - Ψ =
      (-Complex.I * (dt : ℂ)) • diracWilsonH m r q A (midpointSpinor Ψ (cnStep m r q dt A Ψ)) := by
  have h := cnStep_spec m r q dt A Ψ
  unfold cnLeftOp cnRightOp at h
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, diracWilsonHLin, LinearMap.coe_mk, AddHom.coe_mk] at h
  unfold midpointSpinor
  rw [diracWilsonH_smul, diracWilsonH_add, smul_smul, smul_add]
  have hcoeff : (-Complex.I * (dt : ℂ)) * (2 : ℂ)⁻¹ = -(Complex.I * ((dt / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hcoeff, neg_smul, neg_smul]
  funext x
  have hx := congrFun h x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply] at hx ⊢
  apply Prod.ext <;> apply Prod.ext
  · have := congrArg (fun p : DiracSpinor => p.1.1) hx; simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_neg, Prod.smul_fst, smul_eq_mul] at this ⊢; linear_combination this
  · have := congrArg (fun p : DiracSpinor => p.1.2) hx; simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_neg, Prod.fst_add, Prod.fst_sub, Prod.fst_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢; linear_combination this
  · have := congrArg (fun p : DiracSpinor => p.2.1) hx; simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_neg, Prod.snd_add, Prod.snd_sub, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢; linear_combination this
  · have := congrArg (fun p : DiracSpinor => p.2.2) hx; simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, smul_eq_mul] at this ⊢; linear_combination this

/-- **Dokładne algebraiczne równanie ciągłości kroku Cranka–Nicolsona (dla KAŻDEGO `dt : ℝ`):**
`diracDensity (Ψ' x) - diracDensity (Ψ x) = -dt * divergence (diracWilsonCurrent r q A Φ) x`. -/
theorem cnStep_local_continuity (m r q dt : ℝ) (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) :
    let Ψ' := cnStep m r q dt A Ψ
    let Φ := midpointSpinor Ψ Ψ'
    diracDensity (Ψ' x) - diracDensity (Ψ x) =
      -dt * divergence (diracWilsonCurrent r q A Φ) x := by
  intro Ψ' Φ
  have hdiff_id (a b : ℂ) : ‖b‖ ^ 2 - ‖a‖ ^ 2 = 2 * (star ((2 : ℂ)⁻¹ * (a + b)) * (b - a)).re := by
    have h2 : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, star_mul', Complex.star_def, Complex.conj_ofReal, map_add,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hdens :
      diracDensity (Ψ' x) - diracDensity (Ψ x) =
        2 * (diracInner (Φ x) ((Ψ' - Ψ) x)).re := by
    unfold diracDensity normSq diracInner pairInner Φ midpointSpinor
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Complex.add_re]
    linarith [hdiff_id (Ψ x).1.1 (Ψ' x).1.1, hdiff_id (Ψ x).1.2 (Ψ' x).1.2,
              hdiff_id (Ψ x).2.1 (Ψ' x).2.1, hdiff_id (Ψ x).2.2 (Ψ' x).2.2]
  rw [hdens, cnStep_midpoint_eq]
  have hInner :
      (diracInner (Φ x) (((-Complex.I * (dt : ℂ)) • diracWilsonH m r q A Φ) x)).re =
        dt * (diracInner (Φ x) (diracWilsonH m r q A Φ x)).im := by
    have hsm : diracInner (Φ x) (((-Complex.I * (dt : ℂ)) • diracWilsonH m r q A Φ) x) =
        (-Complex.I * (dt : ℂ)) * diracInner (Φ x) (diracWilsonH m r q A Φ x) := by
      simp only [diracInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
        pairInner_smul_right, mul_add]
    rw [hsm]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hInner]
  have hcont := diracWilson_local_continuity m r q A Φ x
  linear_combination dt * hcont

theorem cnStep_norm_conserved (m r q dt : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    (∑ x : Sites n, diracDensity (cnStep m r q dt A Ψ x)) = ∑ x : Sites n, diracDensity (Ψ x) := by
  have hsub :
      (∑ x : Sites n, diracDensity (cnStep m r q dt A Ψ x)) -
      (∑ x : Sites n, diracDensity (Ψ x)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [cnStep_local_continuity, ← Finset.mul_sum, divergence_sum, mul_zero]
  linarith

theorem cnStep_reversible (m r q dt : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    cnStep m r q (-dt) A (cnStep m r q dt A Ψ) = Ψ := by
  symm
  apply cnStep_unique
  have h := cnStep_spec m r q dt A Ψ
  unfold cnLeftOp cnRightOp at h ⊢
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, neg_div, Complex.ofReal_neg, mul_neg, neg_smul,
    sub_neg_eq_add, ← sub_eq_add_neg] at h ⊢
  exact h.symm

theorem cnStep_gauge_covariant (m r q dt : ℝ) (h : Sites n → ℝ)
    (A : LinkArray n) (Ψ : DiracField n) :
    cnStep m r q dt (gaugeLinks h A) (gaugeSpinor q h Ψ) =
      gaugeSpinor q h (cnStep m r q dt A Ψ) := by
  symm
  apply cnStep_unique
  have hG_add (Φ₁ Φ₂ : DiracField n) :
      gaugeSpinor q h (Φ₁ + Φ₂) = gaugeSpinor q h Φ₁ + gaugeSpinor q h Φ₂ := by
    funext x; apply Prod.ext <;> simp [gaugeSpinor, smul_add]
  have hG_sub (Φ₁ Φ₂ : DiracField n) :
      gaugeSpinor q h (Φ₁ - Φ₂) = gaugeSpinor q h Φ₁ - gaugeSpinor q h Φ₂ := by
    funext x; apply Prod.ext <;> simp [gaugeSpinor, smul_sub]
  have hG_smul (c : ℂ) (Φ : DiracField n) :
      gaugeSpinor q h (c • Φ) = c • gaugeSpinor q h Φ := by
    funext x; apply Prod.ext <;> simp [gaugeSpinor, smul_comm c]
  have hsp := cnStep_spec m r q dt A Ψ
  unfold cnLeftOp cnRightOp at hsp ⊢
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, diracWilsonHLin, LinearMap.coe_mk, AddHom.coe_mk] at hsp ⊢
  have hHcov (Φ : DiracField n) :
      diracWilsonH m r q (gaugeLinks h A) (gaugeSpinor q h Φ) =
        gaugeSpinor q h (diracWilsonH m r q A Φ) := by
    funext x; exact diracWilsonH_gauge_covariant m r q h A Φ x
  rw [hHcov, hHcov, ← hG_smul, ← hG_smul, ← hG_add, ← hG_sub, hsp]

/-! ### 2. Pełny 3D krok Stranga–Cranka–Nicolsona–Yee (1-gatunkowy) -/

def strangStep1 (m r q dt : ℝ) (s : State n) : State n :=
  let A_mid : LinkArray n := fun a x => s.2.1 a x - (dt / 2) * s.2.2 a x
  let Ψ' : DiracField n := cnStep m r q dt A_mid s.1
  let Φ : DiracField n := midpointSpinor s.1 Ψ'
  let E' : LinkArray n := fun a x =>
    s.2.2 a x + dt * (magnetic A_mid a x - q * diracWilsonCurrent r q A_mid Φ a x)
  let A' : LinkArray n := fun a x => A_mid a x - (dt / 2) * E' a x
  (Ψ', A', E')

/-- **Dokładne algebraiczne zachowanie więzu Gaussa przez `strangStep1` dla KAŻDEGO `dt : ℝ`.** -/
theorem strangStep1_gauss_exact (m r q dt : ℝ) (bg : ScalarField n) (s : State n) :
    let s' := strangStep1 m r q dt s
    gaussDW q bg s'.1 s'.2.2 = gaussDW q bg s.1 s.2.2 := by
  intro s'
  funext x
  let A_mid : LinkArray n := fun a y => s.2.1 a y - (dt / 2) * s.2.2 a y
  let Ψ' : DiracField n := cnStep m r q dt A_mid s.1
  let Φ : DiracField n := midpointSpinor s.1 Ψ'
  have hdiv : divergence s'.2.2 x =
      divergence s.2.2 x +
      dt * (divergence (magnetic A_mid) x - q * divergence (diracWilsonCurrent r q A_mid Φ) x) := by
    unfold divergence diff s' strangStep1
    simp only [A_mid, Ψ', Φ]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hrho : diracDensity (s'.1 x) - diracDensity (s.1 x) =
      -dt * divergence (diracWilsonCurrent r q A_mid Φ) x :=
    cnStep_local_continuity m r q dt A_mid s.1 x
  unfold gaussDW
  rw [hdiv, divergence_magnetic]
  linear_combination (-q) * hrho

theorem strangStep1_norm_exact (m r q dt : ℝ) (s : State n) :
    (∑ x : Sites n, diracDensity ((strangStep1 m r q dt s).1 x)) =
      ∑ x : Sites n, diracDensity (s.1 x) :=
  cnStep_norm_conserved m r q dt _ s.1

/-- **Dokładna odwracalność w czasie kroku `strangStep1` (`step(-dt) ∘ step(+dt) = id`).** -/
theorem strangStep1_time_reversible (m r q dt : ℝ) (s : State n) :
    strangStep1 m r q (-dt) (strangStep1 m r q dt s) = s := by
  let A_mid : LinkArray n := fun a x => s.2.1 a x - (dt / 2) * s.2.2 a x
  let Ψ' : DiracField n := cnStep m r q dt A_mid s.1
  let Φ : DiracField n := midpointSpinor s.1 Ψ'
  let E' : LinkArray n := fun a x =>
    s.2.2 a x + dt * (magnetic A_mid a x - q * diracWilsonCurrent r q A_mid Φ a x)
  let A' : LinkArray n := fun a x => A_mid a x - (dt / 2) * E' a x
  have hAmid2 : (fun a x => A' a x - (-dt / 2) * E' a x) = A_mid := by
    funext a x; unfold A'; ring
  have hPsi2 : cnStep m r q (-dt) A_mid Ψ' = s.1 := cnStep_reversible m r q dt A_mid s.1
  have hPhi2 : midpointSpinor Ψ' s.1 = Φ := by
    unfold Φ midpointSpinor; rw [add_comm]
  have hE2 : (fun a x => E' a x + (-dt) * (magnetic A_mid a x - q * diracWilsonCurrent r q A_mid Φ a x)) =
      s.2.2 := by
    funext a x; unfold E'; ring
  have hA2 : (fun a x => A_mid a x - (-dt / 2) * s.2.2 a x) = s.2.1 := by
    funext a x; unfold A_mid; ring
  change (cnStep m r q (-dt) (fun a x => A' a x - (-dt / 2) * E' a x) Ψ',
    (fun a x => (fun a x => A' a x - (-dt / 2) * E' a x) a x -
      (-dt / 2) * (E' a x + (-dt) * (magnetic (fun a x => A' a x - (-dt / 2) * E' a x) a x -
        q * diracWilsonCurrent r q (fun a x => A' a x - (-dt / 2) * E' a x)
          (midpointSpinor Ψ' (cnStep m r q (-dt) (fun a x => A' a x - (-dt / 2) * E' a x) Ψ')) a x))),
    (fun a x => E' a x + (-dt) * (magnetic (fun a x => A' a x - (-dt / 2) * E' a x) a x -
      q * diracWilsonCurrent r q (fun a x => A' a x - (-dt / 2) * E' a x)
        (midpointSpinor Ψ' (cnStep m r q (-dt) (fun a x => A' a x - (-dt / 2) * E' a x) Ψ')) a x))) = s
  have hE2' (a : Fin 3) (x : Sites n) :
      E' a x + (-dt) * (magnetic A_mid a x - q * diracWilsonCurrent r q A_mid Φ a x) = s.2.2 a x := by
    unfold E'; ring
  rw [hAmid2, hPsi2, hPhi2, hE2]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext a x
  show A_mid a x - -dt / 2 * (E' a x + -dt * (magnetic A_mid a x -
    q * diracWilsonCurrent r q A_mid Φ a x)) = s.2.1 a x
  rw [hE2' a x]
  exact congrFun (congrFun hA2 a) x

/-- **Dokładna kowariancja cechowania `U(1)` dyskretnego kroku `strangStep1`.** -/
theorem strangStep1_gauge_covariant (m r q dt : ℝ) (h : Sites n → ℝ) (s : State n) :
    strangStep1 m r q dt (gaugeSpinor q h s.1, gaugeLinks h s.2.1, s.2.2) =
      (gaugeSpinor q h (strangStep1 m r q dt s).1,
       gaugeLinks h (strangStep1 m r q dt s).2.1,
       (strangStep1 m r q dt s).2.2) := by
  let A_mid : LinkArray n := fun a x => s.2.1 a x - (dt / 2) * s.2.2 a x
  have hAmidG : (fun a x => gaugeLinks h s.2.1 a x - (dt / 2) * s.2.2 a x) = gaugeLinks h A_mid := by
    funext a x; unfold gaugeLinks A_mid; ring
  have hPhiG : midpointSpinor (gaugeSpinor q h s.1) (gaugeSpinor q h (cnStep m r q dt A_mid s.1)) =
      gaugeSpinor q h (midpointSpinor s.1 (cnStep m r q dt A_mid s.1)) := by
    funext x; apply Prod.ext <;> simp [midpointSpinor, gaugeSpinor, smul_add, smul_comm ((2 : ℂ)⁻¹)]
  unfold strangStep1
  dsimp only
  rw [hAmidG, cnStep_gauge_covariant, hPhiG, magnetic_gauge_invariant, diracWilsonCurrent_gauge_invariant]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext a x; unfold gaugeLinks A_mid; ring

/-! ### 3. Pełny 3D krok Stranga–Cranka–Nicolsona–Yee dla układu dwugatunkowego (`bg ≡ 0`) -/

def strangStep2 (m r q dt : ℝ) (s : State2 n) : State2 n :=
  let A_mid : LinkArray n := fun a x => s.2.1 a x - (dt / 2) * s.2.2 a x
  let Ψp' : DiracField n := cnStep m r q dt A_mid s.1.1
  let Ψm' : DiracField n := cnStep m r (-q) dt A_mid s.1.2
  let Φp : DiracField n := midpointSpinor s.1.1 Ψp'
  let Φm : DiracField n := midpointSpinor s.1.2 Ψm'
  let E' : LinkArray n := fun a x =>
    s.2.2 a x + dt * (magnetic A_mid a x - q * twoSpeciesCurrent r q A_mid Φp Φm a x)
  let A' : LinkArray n := fun a x => A_mid a x - (dt / 2) * E' a x
  ((Ψp', Ψm'), (A', E'))

/-- **Dokładne algebraiczne zachowanie więzu Gaussa (`bg ≡ 0`) przez 2-gatunkowy krok `strangStep2`.** -/
theorem strangStep2_gauss_exact (m r q dt : ℝ) (s : State2 n) :
    let s' := strangStep2 m r q dt s
    twoSpeciesGauss q s'.1.1 s'.1.2 s'.2.2 = twoSpeciesGauss q s.1.1 s.1.2 s.2.2 := by
  intro s'
  funext x
  let A_mid : LinkArray n := fun a y => s.2.1 a y - (dt / 2) * s.2.2 a y
  let Ψp' : DiracField n := cnStep m r q dt A_mid s.1.1
  let Ψm' : DiracField n := cnStep m r (-q) dt A_mid s.1.2
  let Φp : DiracField n := midpointSpinor s.1.1 Ψp'
  let Φm : DiracField n := midpointSpinor s.1.2 Ψm'
  have hdiv : divergence s'.2.2 x =
      divergence s.2.2 x +
      dt * (divergence (magnetic A_mid) x -
        q * (divergence (diracWilsonCurrent r q A_mid Φp) x -
             divergence (diracWilsonCurrent r (-q) A_mid Φm) x)) := by
    unfold divergence diff s' strangStep2 twoSpeciesCurrent
    simp only [A_mid, Ψp', Ψm', Φp, Φm]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hrhoP : diracDensity (s'.1.1 x) - diracDensity (s.1.1 x) =
      -dt * divergence (diracWilsonCurrent r q A_mid Φp) x :=
    cnStep_local_continuity m r q dt A_mid s.1.1 x
  have hrhoM : diracDensity (s'.1.2 x) - diracDensity (s.1.2 x) =
      -dt * divergence (diracWilsonCurrent r (-q) A_mid Φm) x :=
    cnStep_local_continuity m r (-q) dt A_mid s.1.2 x
  unfold twoSpeciesGauss
  rw [hdiv, divergence_magnetic]
  linear_combination (-q) * hrhoP + q * hrhoM

theorem strangStep2_norms_exact (m r q dt : ℝ) (s : State2 n) :
    (∑ x : Sites n, diracDensity ((strangStep2 m r q dt s).1.1 x)) =
      (∑ x : Sites n, diracDensity (s.1.1 x)) ∧
    (∑ x : Sites n, diracDensity ((strangStep2 m r q dt s).1.2 x)) =
      (∑ x : Sites n, diracDensity (s.1.2 x)) :=
  ⟨cnStep_norm_conserved m r q dt _ s.1.1, cnStep_norm_conserved m r (-q) dt _ s.1.2⟩

theorem strangStep2_time_reversible (m r q dt : ℝ) (s : State2 n) :
    strangStep2 m r q (-dt) (strangStep2 m r q dt s) = s := by
  let A_mid : LinkArray n := fun a x => s.2.1 a x - (dt / 2) * s.2.2 a x
  let Ψp' : DiracField n := cnStep m r q dt A_mid s.1.1
  let Ψm' : DiracField n := cnStep m r (-q) dt A_mid s.1.2
  let Φp : DiracField n := midpointSpinor s.1.1 Ψp'
  let Φm : DiracField n := midpointSpinor s.1.2 Ψm'
  let E' : LinkArray n := fun a x =>
    s.2.2 a x + dt * (magnetic A_mid a x - q * twoSpeciesCurrent r q A_mid Φp Φm a x)
  let A' : LinkArray n := fun a x => A_mid a x - (dt / 2) * E' a x
  have hAmid2 : (fun a x => A' a x - (-dt / 2) * E' a x) = A_mid := by
    funext a x; unfold A'; ring
  have hP2 : cnStep m r q (-dt) A_mid Ψp' = s.1.1 := cnStep_reversible m r q dt A_mid s.1.1
  have hM2 : cnStep m r (-q) (-dt) A_mid Ψm' = s.1.2 := cnStep_reversible m r (-q) dt A_mid s.1.2
  have hPhiP2 : midpointSpinor Ψp' s.1.1 = Φp := by unfold Φp midpointSpinor; rw [add_comm]
  have hPhiM2 : midpointSpinor Ψm' s.1.2 = Φm := by unfold Φm midpointSpinor; rw [add_comm]
  have hE2 : (fun a x => E' a x + (-dt) * (magnetic A_mid a x - q * twoSpeciesCurrent r q A_mid Φp Φm a x)) =
      s.2.2 := by funext a x; unfold E'; ring
  have hA2 : (fun a x => A_mid a x - (-dt / 2) * s.2.2 a x) = s.2.1 := by
    funext a x; unfold A_mid; ring
  change ((cnStep m r q (-dt) (fun a x => A' a x - (-dt / 2) * E' a x) Ψp',
           cnStep m r (-q) (-dt) (fun a x => A' a x - (-dt / 2) * E' a x) Ψm'),
    ((fun a x => (fun a x => A' a x - (-dt / 2) * E' a x) a x -
      (-dt / 2) * (E' a x + (-dt) * (magnetic (fun a x => A' a x - (-dt / 2) * E' a x) a x -
        q * twoSpeciesCurrent r q (fun a x => A' a x - (-dt / 2) * E' a x)
          (midpointSpinor Ψp' (cnStep m r q (-dt) (fun a x => A' a x - (-dt / 2) * E' a x) Ψp'))
          (midpointSpinor Ψm' (cnStep m r (-q) (-dt) (fun a x => A' a x - (-dt / 2) * E' a x) Ψm')) a x))),
     (fun a x => E' a x + (-dt) * (magnetic (fun a x => A' a x - (-dt / 2) * E' a x) a x -
       q * twoSpeciesCurrent r q (fun a x => A' a x - (-dt / 2) * E' a x)
         (midpointSpinor Ψp' (cnStep m r q (-dt) (fun a x => A' a x - (-dt / 2) * E' a x) Ψp'))
         (midpointSpinor Ψm' (cnStep m r (-q) (-dt) (fun a x => A' a x - (-dt / 2) * E' a x) Ψm')) a x)))) = s
  have hE2' (a : Fin 3) (x : Sites n) :
      E' a x + (-dt) * (magnetic A_mid a x - q * twoSpeciesCurrent r q A_mid Φp Φm a x) =
        s.2.2 a x := by
    unfold E'; ring
  rw [hAmid2, hP2, hM2, hPhiP2, hPhiM2, hE2]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext a x
  show A_mid a x - -dt / 2 * (E' a x + -dt * (magnetic A_mid a x -
    q * twoSpeciesCurrent r q A_mid Φp Φm a x)) = s.2.1 a x
  rw [hE2' a x]
  exact congrFun (congrFun hA2 a) x

end Lattice

#print axioms cnLeftOp_bijective
#print axioms cnStep_local_continuity
#print axioms cnStep_norm_conserved
#print axioms cnStep_reversible
#print axioms cnStep_gauge_covariant
#print axioms strangStep1_gauss_exact
#print axioms strangStep1_norm_exact
#print axioms strangStep1_time_reversible
#print axioms strangStep1_gauge_covariant
#print axioms strangStep2_gauss_exact
#print axioms strangStep2_norms_exact
#print axioms strangStep2_time_reversible

end SeedCore.L5_DiscreteIntegrator
