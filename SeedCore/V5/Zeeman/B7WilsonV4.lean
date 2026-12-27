import SeedCore.V5.Zeeman.B7WilsonDeriv
import SeedCore.V5.Zeeman.B7WilsonMatrix
import SeedCore.L5_SpinorLLLAndChiralHF

/-!
# B7.2. Bezpośrednie połączenie z twierdzeniami v4 na dubletach

Akcja na dublecie jest sumą prostą dwóch identycznych operatorów v4.
Używamy jej do przeniesienia tożsamości, a nie do wnioskowania o krotności
wartości własnych. Lokalna gałąź wystarcza dzięki przedłużeniu stanem zerowym.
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

open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_LandauAbsAndHellmannFeynman
open SeedCore.L5_SpinorLLLAndChiralHF
open Filter

variable {n : Fin 3 → ℕ}

def duplicate (Ψ : DiracField n) : DoubletField n := fun x _ => Ψ x

def onDoublet (T : DiracField n → DiracField n) (Ω : DoubletField n) : DoubletField n :=
  fun x i => T (fun y => Ω y i) x

theorem duplicate_beta (Ψ : DiracField n) (x : Sites n) :
    betaAct (duplicate Ψ x) = duplicate (betaD Ψ) x := rfl

theorem duplicate_chiral_iff (s : ℝ) (Ψ : DiracField n) :
    (∀ x i, betaAct (duplicate Ψ x) i = (s : ℂ) • duplicate Ψ x i) ↔ Chiral s Ψ :=
  ⟨fun h => funext fun x => h x 0, fun h x _ => congrFun h x⟩

theorem duplicate_inner (Φ Ψ : DiracField n) :
    (∑ x, jrInner (duplicate Φ x) (duplicate Ψ x)) = innerD Φ Ψ + innerD Φ Ψ := by
  simp only [jrInner, Fin.sum_univ_two, duplicate, innerD, Finset.sum_add_distrib]

theorem duplicate_density (Ψ : DiracField n) :
    (∑ x, jrDensity (duplicate Ψ x)) = normD2 Ψ + normD2 Ψ := by
  simp only [jrDensity, Fin.sum_univ_two, duplicate, normD2, Finset.sum_add_distrib]

theorem duplicate_deriv {Ψ : ℝ → DiracField n} {V : DiracField n} {t : ℝ}
    (hΨ : HasDerivAt Ψ V t) :
    HasDoubletDerivAt (fun B => duplicate (Ψ B)) (duplicate V) t := by
  intro x _
  have hl := hasDerivAt_pi.mp (left_hasDerivAt hΨ) x
  have hr := hasDerivAt_pi.mp (right_hasDerivAt hΨ) x
  exact ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hl,
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hl,
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hr,
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hr⟩

variable [∀ a, NeZero (n a)]

theorem kinetic_no_go_v4 (q : ℝ) (A D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    {Φ Ψ : DiracField n} (hΦ : Chiral s Φ) (hΨ : Chiral s Ψ) :
    innerD Φ (dKinetic q A D Ψ) = 0 := by
  have h := chiral_zeeman_no_go (onDoublet (dKinetic q A D))
    (fun c Ω x i => congrFun (dKinetic_smul q A D c (fun y => Ω y i)) x)
    (fun Ω x i => congrFun (dKinetic_anticomm q A D (fun y => Ω y i)) x)
    hs (duplicate Φ) (duplicate Ψ)
    ((duplicate_chiral_iff s Φ).mpr hΦ) ((duplicate_chiral_iff s Ψ).mpr hΨ)
  change (∑ x, jrInner (duplicate Φ x) (duplicate (dKinetic q A D Ψ) x)) = 0 at h
  rw [duplicate_inner] at h
  linear_combination h / 2

theorem hermitian_doublet (m r q : ℝ) (A : LinkArray n) (Φ Ψ : DoubletField n) :
    (∑ x, jrInner (Φ x) (onDoublet (diracWilsonH m r q A) Ψ x)) =
      ∑ x, jrInner (onDoublet (diracWilsonH m r q A) Φ x) (Ψ x) := by
  unfold jrInner onDoublet
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Sites n))]
  exact Finset.sum_congr rfl fun i _ =>
    diracWilsonH_hermitian m r q A (fun y => Φ y i) (fun y => Ψ y i)

variable {m r q t : ℝ} {A : ℝ → LinkArray n} {D : LinkArray n}
  {Ψ : ℝ → DiracField n} {V : DiracField n} {E : ℝ → ℝ} {e : ℝ}

/-- Bezpośrednie zastosowanie hellmann_feynman_doublet. Wszystkie cztery
pochodne działania hamiltonianu pochodzą z reguły iloczynu. -/
theorem hf_v4_global (hA : HasDerivAt A D t) (hΨ : HasDerivAt Ψ V t)
    (hE : HasDerivAt E e t) (he : ∀ B, Eigen m r q (A B) (E B) (Ψ B)) :
    e * normD2 (Ψ t) = (innerD (Ψ t) (dH r q (A t) D (Ψ t))).re := by
  have hH := duplicate_deriv (diracWilsonH_apply_hasDerivAt m r q hA hΨ)
  have hh := hellmann_feynman_doublet
    (fun B => onDoublet (diracWilsonH m r q (A B))) t (hermitian_doublet m r q (A t))
    (fun B => duplicate (Ψ B)) (duplicate V) (duplicate_deriv hΨ) E e hE
    (fun B x _ => congrFun (he B) x) (duplicate (dH r q (A t) D (Ψ t))) hH
  rw [duplicate_density, duplicate_inner, Complex.add_re] at hh
  linarith

theorem hf_v4_local (hA : HasDerivAt A D t) (hΨ : HasDerivAt Ψ V t)
    (hE : HasDerivAt E e t) (he : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B)) :
    e * normD2 (Ψ t) = (innerD (Ψ t) (dH r q (A t) D (Ψ t))).re := by
  classical
  let W : ℝ → DiracField n :=
    fun B => if Eigen m r q (A B) (E B) (Ψ B) then Ψ B else 0
  have hw : W =ᶠ[𝓝 t] Ψ := he.mono fun B h => ite_eq_left h
  have hew (B : ℝ) : Eigen m r q (A B) (E B) (W B) := by
    by_cases h : Eigen m r q (A B) (E B) (Ψ B)
    · simpa only [W, ite_eq_left h] using h
    · simp only [W, ite_eq_right h]
      unfold Eigen
      rw [diracWilsonH_zero, smul_zero]
  have hh := hf_v4_global hA (hΨ.congr_of_eventuallyEq hw) hE hew
  rwa [hw.self_of_nhds] at hh

theorem hf_v4_chiral (hA : HasDerivAt A D t) (hΨ : HasDerivAt Ψ V t)
    (hE : HasDerivAt E e t) (he : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B))
    {s : ℝ} (hs : s ^ 2 = 1) (hc : Chiral s (Ψ t)) :
    e * normD2 (Ψ t) = -(s * r * q) * linkSum D (orbital q (A t) (Ψ t)) := by
  rw [hf_v4_local hA hΨ hE he, dH, innerD_add, kinetic_no_go_v4 q (A t) D hs hc hc, zero_add,
    chiral_dWilson r q (A t) D hc, Complex.ofReal_re, shift]

end SeedCore.V5.B7Wilson
