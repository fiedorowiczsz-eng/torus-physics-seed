import SeedCore.Spine
import SeedCore.Bridges.TDM240_CoexistingSites_Discharge
import SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge — Trójosiowe sprzężenie TDM-240 `(X, Y, Z)` + Cechowanie `U(1)`

Realizuje kierunek **P6 (`DIR_6_COUPLED_3AXIS_ECHO_AND_GAUGE_INVARIANCE`)**:
1. Rozszerza jednosiowy sprzęgacz `TDM240_CoupledEcho_VacuumBridge` (`partnerX`) o osie
   `Y` (`flipEvenPair4 : Fin 4 → Fin 4`, przesunięcie zegarowe `+15 mod 60`) oraz
   `Z` (`flipEvenPair10 : Fin 10 → Fin 10`, przesunięcie zegarowe `+12 mod 60`).
2. Wprowadza dynamiczny łącznik cechowania `L0_Seed.rot θ` bezpośrednio wewnątrz mieszacza par
   (`gaugePairMix κ θ u v`) i dowodzi lokalnej kowariantności `U(1)` oraz jednostkowego echa.
3. Składa pełny krok 3+1D `tdm3AxisGaugeEchoStep` (osie `X → Y → Z` + lokalny obrót `L0_Seed.Q ω`),
   dowodząc dokładnego zachowania normy ramki `Fin 240` oraz bezpośredniego transportu narożnika
   `(1, 1, 1) → (0, 0, 0)` w pojedynczym takcie na jednym Ziarnie.
-/

set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section

namespace SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge

open SeedCore
open SeedCore.Bridges.TDM240_CoexistingSites_Discharge
open SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge

/-- Inwolucyjne parowanie sąsiednich szczelin wzdłuż osi `Y` (`Fin 4`: `0↔1, 2↔3`). -/
def flipEvenPair4 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨_ + 4, h⟩ => False.elim (by omega)

theorem flipEvenPair4_involutive : Function.Involutive flipEvenPair4
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨_ + 4, h⟩ => False.elim (by omega)

/-- Inwolucyjne parowanie sąsiednich szczelin wzdłuż osi `Z` (`Fin 10`: `0↔1..8↔9`). -/
def flipEvenPair10 : Fin 10 → Fin 10
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨6, by decide⟩
  | ⟨8, _⟩ => ⟨9, by decide⟩
  | ⟨9, _⟩ => ⟨8, by decide⟩
  | ⟨_ + 10, h⟩ => False.elim (by omega)

theorem flipEvenPair10_involutive : Function.Involutive flipEvenPair10
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨_ + 10, h⟩ => False.elim (by omega)

def partnerY (x : L2_Memory240.Box240) : L2_Memory240.Box240 :=
  (x.1, flipEvenPair4 x.2.1, x.2.2)

def partnerZ (x : L2_Memory240.Box240) : L2_Memory240.Box240 :=
  (x.1, x.2.1, flipEvenPair10 x.2.2)

theorem partnerY_involutive : Function.Involutive partnerY := by
  intro ⟨a, b, c⟩
  simp [partnerY, flipEvenPair4_involutive b]

theorem partnerZ_involutive : Function.Involutive partnerZ := by
  intro ⟨a, b, c⟩
  simp [partnerZ, flipEvenPair10_involutive c]

def partnerYEquiv : L2_Memory240.Box240 ≃ L2_Memory240.Box240 where
  toFun := partnerY
  invFun := partnerY
  left_inv := partnerY_involutive
  right_inv := partnerY_involutive

def partnerZEquiv : L2_Memory240.Box240 ≃ L2_Memory240.Box240 where
  toFun := partnerZ
  invFun := partnerZ
  left_inv := partnerZ_involutive
  right_inv := partnerZ_involutive

/-- Sprzęgacz dwuszczelinowy TDM z dynamicznym transportem fazowym `U = L0_Seed.rot θ`. -/
def gaugePairMix (κ θ : ℝ) (u v : L0_Seed.SeedPair) : L0_Seed.SeedPair :=
  ((Real.cos κ : ℂ) * u.1 + Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot θ * v.1),
   (Real.cos κ : ℂ) * u.2 + Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot θ * v.2))

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma rot_mul_rot (α β : ℝ) : L0_Seed.rot α * L0_Seed.rot β = L0_Seed.rot (α + β) := by
  unfold L0_Seed.rot
  apply Complex.ext
  · simp [Real.cos_add, Real.sin_add]
  · simp [Real.cos_add, Real.sin_add]; ring

private lemma rot_sub_add (θ α β : ℝ) :
    L0_Seed.rot (θ + α - β) * L0_Seed.rot β = L0_Seed.rot α * L0_Seed.rot θ := by
  rw [rot_mul_rot, rot_mul_rot, show θ + α - β + β = α + θ by ring]

def scalePairRot (α : ℝ) (u : L0_Seed.SeedPair) : L0_Seed.SeedPair :=
  (L0_Seed.rot α * u.1, L0_Seed.rot α * u.2)

private lemma scalePairRot_normSq (α : ℝ) (u : L0_Seed.SeedPair) :
    L0_Seed.normSq (scalePairRot α u) = L0_Seed.normSq u := by
  rcases u with ⟨⟨ux, uy⟩, ⟨vx, vy⟩⟩
  unfold L0_Seed.normSq scalePairRot L0_Seed.rot
  rw [complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have ht := Real.cos_sq_add_sin_sq α
  linear_combination (ux ^ 2 + uy ^ 2 + vx ^ 2 + vy ^ 2) * ht

/-- **Lokalna kowariantność `U(1)` sprzęgacza par:** obrót `u` o `α` i `v` o `β` przy
kompensacji kąta ogniwa `θ ↦ θ + α - β` obraca wynik o `L0_Seed.rot α`. -/
theorem gaugePairMix_local_u1_covariant (κ θ α β : ℝ) (u v : L0_Seed.SeedPair) :
    gaugePairMix κ (θ + α - β) (L0_Seed.rot α * u.1, L0_Seed.rot α * u.2)
      (L0_Seed.rot β * v.1, L0_Seed.rot β * v.2) =
    (L0_Seed.rot α * (gaugePairMix κ θ u v).1, L0_Seed.rot α * (gaugePairMix κ θ u v).2) := by
  unfold gaugePairMix
  refine Prod.ext ?_ ?_
  · calc
      (Real.cos κ : ℂ) * (L0_Seed.rot α * u.1) +
        Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot (θ + α - β) * (L0_Seed.rot β * v.1))
        = L0_Seed.rot α * ((Real.cos κ : ℂ) * u.1) +
          Complex.I * (Real.sin κ : ℂ) * ((L0_Seed.rot (θ + α - β) * L0_Seed.rot β) * v.1) := by ring
      _ = L0_Seed.rot α * ((Real.cos κ : ℂ) * u.1) +
          Complex.I * (Real.sin κ : ℂ) * ((L0_Seed.rot α * L0_Seed.rot θ) * v.1) := by rw [rot_sub_add]
      _ = L0_Seed.rot α * ((Real.cos κ : ℂ) * u.1 + Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot θ * v.1)) := by ring
  · calc
      (Real.cos κ : ℂ) * (L0_Seed.rot α * u.2) +
        Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot (θ + α - β) * (L0_Seed.rot β * v.2))
        = L0_Seed.rot α * ((Real.cos κ : ℂ) * u.2) +
          Complex.I * (Real.sin κ : ℂ) * ((L0_Seed.rot (θ + α - β) * L0_Seed.rot β) * v.2) := by ring
      _ = L0_Seed.rot α * ((Real.cos κ : ℂ) * u.2) +
          Complex.I * (Real.sin κ : ℂ) * ((L0_Seed.rot α * L0_Seed.rot θ) * v.2) := by rw [rot_sub_add]
      _ = L0_Seed.rot α * ((Real.cos κ : ℂ) * u.2 + Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot θ * v.2)) := by ring

/-- **Dokładne zachowanie sumy norm pary pod sprzęgaczem cechowania `U(1)`:**
antysymetryczne połączenie `(θ, -θ)` na przeciwnych kierunkach ogniwa jest ściśle unitarne. -/
theorem gaugePairMix_sum_normSq (κ θ : ℝ) (u v : L0_Seed.SeedPair) :
    L0_Seed.normSq (gaugePairMix κ θ u v) + L0_Seed.normSq (gaugePairMix κ (-θ) v u) =
      L0_Seed.normSq u + L0_Seed.normSq v := by
  have h1 : gaugePairMix κ θ u v =
      pairBeamMix κ u (scalePairRot θ v) := by
    rfl
  have h2 : gaugePairMix κ (-θ) v u =
      scalePairRot (-θ) (pairBeamMix κ (scalePairRot θ v) u) := by
    unfold gaugePairMix pairBeamMix scalePairRot
    have hmul : L0_Seed.rot (-θ) * L0_Seed.rot θ = 1 := by
      rw [rot_mul_rot, neg_add_cancel]
      unfold L0_Seed.rot
      simp
    refine Prod.ext ?_ ?_
    · calc
        (Real.cos κ : ℂ) * v.1 + Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot (-θ) * u.1)
          = (Real.cos κ : ℂ) * (1 * v.1) + Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot (-θ) * u.1) := by ring
        _ = (Real.cos κ : ℂ) * ((L0_Seed.rot (-θ) * L0_Seed.rot θ) * v.1) +
            Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot (-θ) * u.1) := by rw [hmul]
        _ = L0_Seed.rot (-θ) * ((Real.cos κ : ℂ) * (L0_Seed.rot θ * v.1) +
            Complex.I * (Real.sin κ : ℂ) * u.1) := by ring
    · calc
        (Real.cos κ : ℂ) * v.2 + Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot (-θ) * u.2)
          = (Real.cos κ : ℂ) * (1 * v.2) + Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot (-θ) * u.2) := by ring
        _ = (Real.cos κ : ℂ) * ((L0_Seed.rot (-θ) * L0_Seed.rot θ) * v.2) +
            Complex.I * (Real.sin κ : ℂ) * (L0_Seed.rot (-θ) * u.2) := by rw [hmul]
        _ = L0_Seed.rot (-θ) * ((Real.cos κ : ℂ) * (L0_Seed.rot θ * v.2) +
            Complex.I * (Real.sin κ : ℂ) * u.2) := by ring
  rw [h1, h2, scalePairRot_normSq, pairBeamMix_sum_normSq, scalePairRot_normSq]

private lemma sum_equiv_pair_invariant {α : Type} [Fintype α]
    (e : α ≃ α) (he : ∀ x, e (e x) = x)
    (g : α → α → ℝ) (w : α → ℝ)
    (hpair : ∀ x, g x (e x) + g (e x) x = w x + w (e x)) :
    (∑ x : α, g x (e x)) = ∑ x : α, w x := by
  have h1 : (∑ x : α, g (e x) x) = ∑ x : α, g x (e x) := by
    rw [← e.sum_comp (fun y => g y (e y))]
    exact Finset.sum_congr rfl fun x _ => by rw [he x]
  have h2 : (∑ x : α, w (e x)) = ∑ x : α, w x := e.sum_comp w
  have h3 : (∑ x : α, (g x (e x) + g (e x) x)) = ∑ x : α, (w x + w (e x)) :=
    Finset.sum_congr rfl fun x _ => hpair x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2] at h3
  linarith

def tdmAxisStep (partner : L2_Memory240.Box240 → L2_Memory240.Box240)
    (κ : ℝ) (θ : L2_Memory240.Box240 → ℝ) (frame : Fin 240 → L0_Seed.SeedPair) :
    Fin 240 → L0_Seed.SeedPair :=
  fun s =>
    let x := slot240Equiv.symm s
    gaugePairMix κ (θ x) (frame (slot240Equiv x)) (frame (slot240Equiv (partner x)))

theorem tdmAxisStep_conserves_norm
    (partnerEquiv : L2_Memory240.Box240 ≃ L2_Memory240.Box240)
    (hinv : ∀ x, partnerEquiv (partnerEquiv x) = x)
    (κ : ℝ) (θ : L2_Memory240.Box240 → ℝ)
    (hanti : ∀ x, θ (partnerEquiv x) = -θ x)
    (frame : Fin 240 → L0_Seed.SeedPair) :
    (∑ x : L2_Memory240.Box240,
      L0_Seed.normSq (tdmAxisStep partnerEquiv κ θ frame (slot240Equiv x))) =
    ∑ x : L2_Memory240.Box240, L0_Seed.normSq (frame (slot240Equiv x)) := by
  have heq :
      (∑ x : L2_Memory240.Box240,
        L0_Seed.normSq (tdmAxisStep partnerEquiv κ θ frame (slot240Equiv x))) =
      ∑ x : L2_Memory240.Box240,
        L0_Seed.normSq (gaugePairMix κ (θ x) (frame (slot240Equiv x)) (frame (slot240Equiv (partnerEquiv x)))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [tdmAxisStep]
    rw [slot240Equiv.symm_apply_apply]
  rw [heq]
  exact sum_equiv_pair_invariant partnerEquiv hinv
    (fun x y => L0_Seed.normSq (gaugePairMix κ (θ x) (frame (slot240Equiv x)) (frame (slot240Equiv y))))
    (fun x => L0_Seed.normSq (frame (slot240Equiv x)))
    (fun x => by
      rw [hanti x]
      exact gaugePairMix_sum_normSq κ (θ x) (frame (slot240Equiv x)) (frame (slot240Equiv (partnerEquiv x))))

/-- **Pełny trójosiowy krok 3+1D z dynamicznym łącznikiem `U(1)`:**
składa kolejno sprzężenia wzdłuż `X (+20)`, `Y (+15)`, `Z (+12)` oraz lokalny obrót Ziarna `L0_Seed.Q ω`. -/
def tdm3AxisGaugeEchoStep (ω κ : ℝ) (θX θY θZ : L2_Memory240.Box240 → ℝ)
    (frame : Fin 240 → L0_Seed.SeedPair) : Fin 240 → L0_Seed.SeedPair :=
  let fX := tdmAxisStep partnerX κ θX frame
  let fY := tdmAxisStep partnerY κ θY fX
  let fZ := tdmAxisStep partnerZ κ θZ fY
  fun s => L0_Seed.Q ω (fZ s)

/-- **Ścisłe zachowanie normy ramki TDM-240 w trójosiowym kroku cechowania 3+1D.** -/
theorem tdm3AxisGaugeEchoStep_conserves_total_norm (ω κ : ℝ)
    (θX θY θZ : L2_Memory240.Box240 → ℝ)
    (hX : ∀ x, θX (partnerX x) = -θX x)
    (hY : ∀ x, θY (partnerY x) = -θY x)
    (hZ : ∀ x, θZ (partnerZ x) = -θZ x)
    (frame : Fin 240 → L0_Seed.SeedPair) :
    (∑ x : L2_Memory240.Box240,
      L0_Seed.normSq (tdm3AxisGaugeEchoStep ω κ θX θY θZ frame (slot240Equiv x))) =
    ∑ x : L2_Memory240.Box240, L0_Seed.normSq (frame (slot240Equiv x)) := by
  have hQ :
      (∑ x : L2_Memory240.Box240,
        L0_Seed.normSq (tdm3AxisGaugeEchoStep ω κ θX θY θZ frame (slot240Equiv x))) =
      ∑ x : L2_Memory240.Box240,
        L0_Seed.normSq
          (tdmAxisStep ⇑partnerZEquiv κ θZ
            (tdmAxisStep ⇑partnerYEquiv κ θY
              (tdmAxisStep ⇑partnerXEquiv κ θX frame)) (slot240Equiv x)) := by
    refine Finset.sum_congr rfl fun x _ => L0_Seed.Q_preserves_normSq ω _
  rw [hQ]
  rw [tdmAxisStep_conserves_norm partnerZEquiv partnerZ_involutive κ θZ hZ]
  rw [tdmAxisStep_conserves_norm partnerYEquiv partnerY_involutive κ θY hY]
  rw [tdmAxisStep_conserves_norm partnerXEquiv partnerX_involutive κ θX hX]

/-- **Bezpośredni transport 3D po przekątnej `(1,1,1) → (0,0,0)` w jednym kroku `tdm3AxisGaugeEchoStep`.** -/
theorem tdmAxisStep_eval (partner : L2_Memory240.Box240 → L2_Memory240.Box240)
    (κ : ℝ) (θ : L2_Memory240.Box240 → ℝ) (frame : Fin 240 → L0_Seed.SeedPair)
    (x : L2_Memory240.Box240) :
    tdmAxisStep partner κ θ frame (slot240Equiv x) =
      gaugePairMix κ (θ x) (frame (slot240Equiv x)) (frame (slot240Equiv (partner x))) := by
  dsimp only [tdmAxisStep]
  rw [slot240Equiv.symm_apply_apply]

private lemma mix_pi_div_two_zero (u v : L0_Seed.SeedPair) :
    gaugePairMix (Real.pi / 2) 0 u v = (Complex.I * v.1, Complex.I * v.2) := by
  unfold gaugePairMix L0_Seed.rot
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem tdm3Axis_diagonal_corner_transport :
    ∃ (frame : Fin 240 → L0_Seed.SeedPair),
      L0_Seed.normSq (frame (slot240Equiv (0, 0, 0))) = 0 ∧
      L0_Seed.normSq (frame (slot240Equiv (1, 1, 1))) = 1 ∧
      0 < L0_Seed.normSq (tdm3AxisGaugeEchoStep 0 (Real.pi / 2)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) frame (slot240Equiv (0, 0, 0))) := by
  classical
  let x111 : L2_Memory240.Box240 := (1, 1, 1)
  let x000 : L2_Memory240.Box240 := (0, 0, 0)
  let frame : Fin 240 → L0_Seed.SeedPair := fun s => if s = slot240Equiv x111 then (1, 0) else (0, 0)
  have h0_ne : x000 ≠ x111 := by decide
  have hslot_ne : slot240Equiv x000 ≠ slot240Equiv x111 := slot240Equiv.injective.ne h0_ne
  refine ⟨frame, by simp [frame, x000, hslot_ne, L0_Seed.normSq], by simp [frame, x111, L0_Seed.normSq], ?_⟩
  let fX := tdmAxisStep partnerX (Real.pi / 2) (fun _ => 0) frame
  let fY := tdmAxisStep partnerY (Real.pi / 2) (fun _ => 0) fX
  let fZ := tdmAxisStep partnerZ (Real.pi / 2) (fun _ => 0) fY
  have hx011 : fX (slot240Equiv (0, 1, 1)) = (Complex.I, 0) := by
    have hp : partnerX (0, 1, 1) = (1, 1, 1) := rfl
    change tdmAxisStep partnerX (Real.pi / 2) (fun _ => 0) frame (slot240Equiv (0, 1, 1)) = _
    rw [tdmAxisStep_eval, mix_pi_div_two_zero, hp]
    simp [frame, x111]
  have hy001 : fY (slot240Equiv (0, 0, 1)) = (Complex.I * Complex.I, 0) := by
    have hp : partnerY (0, 0, 1) = (0, 1, 1) := rfl
    change tdmAxisStep partnerY (Real.pi / 2) (fun _ => 0) fX (slot240Equiv (0, 0, 1)) = _
    rw [tdmAxisStep_eval, mix_pi_div_two_zero, hp, hx011]
    simp
  have h00 : tdm3AxisGaugeEchoStep 0 (Real.pi / 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      frame (slot240Equiv (0, 0, 0)) = (Complex.I * (Complex.I * Complex.I), 0) := by
    have hp : partnerZ (0, 0, 0) = (0, 0, 1) := rfl
    change L0_Seed.Q 0 (fZ (slot240Equiv (0, 0, 0))) = _
    rw [L0_Seed.Q_zero]
    change tdmAxisStep partnerZ (Real.pi / 2) (fun _ => 0) fY (slot240Equiv (0, 0, 0)) = _
    rw [tdmAxisStep_eval, mix_pi_div_two_zero, hp, hy001]
    simp
  rw [h00, L0_Seed.normSq]
  norm_num

/-! ## Część D (Uzupełnienie v2.2): Przesunięte parowanie nieparzyste (`Even + Odd` Brickwall Walk)
Rozwiązuje ograniczenie pojedynczego parowania do klatek `2×2×2`, umożliwiając transport na cały torus `Box240`. -/

/-- Przesunięte inwolucyjne parowanie nieparzyste na osi `X` (`Fin 6`: `0↔5, 1↔2, 3↔4`). -/
def flipOddPair6 : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨5, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨0, by decide⟩
  | ⟨_ + 6, h⟩ => False.elim (by omega)

theorem flipOddPair6_involutive : Function.Involutive flipOddPair6
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨_ + 6, h⟩ => False.elim (by omega)

/-- Przesunięte inwolucyjne parowanie nieparzyste na osi `Y` (`Fin 4`: `0↔3, 1↔2`). -/
def flipOddPair4 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨_ + 4, h⟩ => False.elim (by omega)

theorem flipOddPair4_involutive : Function.Involutive flipOddPair4
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨_ + 4, h⟩ => False.elim (by omega)

/-- Przesunięte inwolucyjne parowanie nieparzyste na osi `Z` (`Fin 10`: `0↔9, 1↔2, 3↔4, 5↔6, 7↔8`). -/
def flipOddPair10 : Fin 10 → Fin 10
  | ⟨0, _⟩ => ⟨9, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨5, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩
  | ⟨8, _⟩ => ⟨7, by decide⟩
  | ⟨9, _⟩ => ⟨0, by decide⟩
  | ⟨_ + 10, h⟩ => False.elim (by omega)

theorem flipOddPair10_involutive : Function.Involutive flipOddPair10
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨_ + 10, h⟩ => False.elim (by omega)

def partnerOddX (x : L2_Memory240.Box240) : L2_Memory240.Box240 :=
  (flipOddPair6 x.1, x.2.1, x.2.2)

def partnerOddY (x : L2_Memory240.Box240) : L2_Memory240.Box240 :=
  (x.1, flipOddPair4 x.2.1, x.2.2)

def partnerOddZ (x : L2_Memory240.Box240) : L2_Memory240.Box240 :=
  (x.1, x.2.1, flipOddPair10 x.2.2)

theorem partnerOddX_involutive : Function.Involutive partnerOddX := by
  intro ⟨a, b, c⟩
  simp [partnerOddX, flipOddPair6_involutive a]

theorem partnerOddY_involutive : Function.Involutive partnerOddY := by
  intro ⟨a, b, c⟩
  simp [partnerOddY, flipOddPair4_involutive b]

theorem partnerOddZ_involutive : Function.Involutive partnerOddZ := by
  intro ⟨a, b, c⟩
  simp [partnerOddZ, flipOddPair10_involutive c]

def partnerOddXEquiv : L2_Memory240.Box240 ≃ L2_Memory240.Box240 where
  toFun := partnerOddX
  invFun := partnerOddX
  left_inv := partnerOddX_involutive
  right_inv := partnerOddX_involutive

def partnerOddYEquiv : L2_Memory240.Box240 ≃ L2_Memory240.Box240 where
  toFun := partnerOddY
  invFun := partnerOddY
  left_inv := partnerOddY_involutive
  right_inv := partnerOddY_involutive

def partnerOddZEquiv : L2_Memory240.Box240 ≃ L2_Memory240.Box240 where
  toFun := partnerOddZ
  invFun := partnerOddZ
  left_inv := partnerOddZ_involutive
  right_inv := partnerOddZ_involutive

/-- **Pełny cegiełkowy cykl chodu kwantowego 3+1D (`Even(X,Y,Z)` → `Odd(X,Y,Z)` → `L0_Seed.Q ω`):**
przełamuje uwięzienie dimerowe `{0,1}³` i pozwala na propagację zależną od kąta sprzężenia. -/
def tdmFullBrickwall3DCycle (ω κ : ℝ)
    (θX θY θZ θOddX θOddY θOddZ : L2_Memory240.Box240 → ℝ)
    (frame : Fin 240 → L0_Seed.SeedPair) : Fin 240 → L0_Seed.SeedPair :=
  let fEven := tdm3AxisGaugeEchoStep 0 κ θX θY θZ frame
  let fOX := tdmAxisStep partnerOddX κ θOddX fEven
  let fOY := tdmAxisStep partnerOddY κ θOddY fOX
  let fOZ := tdmAxisStep partnerOddZ κ θOddZ fOY
  fun s => L0_Seed.Q ω (fOZ s)

/-- **Ścisłe zachowanie normy 240 taktów dla pełnego cyklu `Even + Odd` Brickwall 3+1D.** -/
theorem tdmFullBrickwall3DCycle_conserves_total_norm (ω κ : ℝ)
    (θX θY θZ θOddX θOddY θOddZ : L2_Memory240.Box240 → ℝ)
    (hX : ∀ x, θX (partnerX x) = -θX x)
    (hY : ∀ x, θY (partnerY x) = -θY x)
    (hZ : ∀ x, θZ (partnerZ x) = -θZ x)
    (hoX : ∀ x, θOddX (partnerOddX x) = -θOddX x)
    (hoY : ∀ x, θOddY (partnerOddY x) = -θOddY x)
    (hoZ : ∀ x, θOddZ (partnerOddZ x) = -θOddZ x)
    (frame : Fin 240 → L0_Seed.SeedPair) :
    (∑ x : L2_Memory240.Box240,
      L0_Seed.normSq (tdmFullBrickwall3DCycle ω κ θX θY θZ θOddX θOddY θOddZ frame (slot240Equiv x))) =
    ∑ x : L2_Memory240.Box240, L0_Seed.normSq (frame (slot240Equiv x)) := by
  have hQ :
      (∑ x : L2_Memory240.Box240,
        L0_Seed.normSq (tdmFullBrickwall3DCycle ω κ θX θY θZ θOddX θOddY θOddZ frame (slot240Equiv x))) =
      ∑ x : L2_Memory240.Box240,
        L0_Seed.normSq
          (tdmAxisStep ⇑partnerOddZEquiv κ θOddZ
            (tdmAxisStep ⇑partnerOddYEquiv κ θOddY
              (tdmAxisStep ⇑partnerOddXEquiv κ θOddX
                (tdm3AxisGaugeEchoStep 0 κ θX θY θZ frame))) (slot240Equiv x)) := by
    refine Finset.sum_congr rfl fun x _ => L0_Seed.Q_preserves_normSq ω _
  rw [hQ]
  rw [tdmAxisStep_conserves_norm partnerOddZEquiv partnerOddZ_involutive κ θOddZ hoZ]
  rw [tdmAxisStep_conserves_norm partnerOddYEquiv partnerOddY_involutive κ θOddY hoY]
  rw [tdmAxisStep_conserves_norm partnerOddXEquiv partnerOddX_involutive κ θOddX hoX]
  exact tdm3AxisGaugeEchoStep_conserves_total_norm 0 κ θX θY θZ hX hY hZ frame

/-- **Wyjście poza klatkę dimerową `{0,1}³`:** wzbudzenie z `(0,0,0)` w jednym pełnym cyklu
`tdmFullBrickwall3DCycle` dociera bezpośrednio do punktu `(2,2,2)` poza kostką `{0,1}³`. -/
theorem tdmFullBrickwall_escapes_2x2x2_dimer_trap :
    ∃ (frame : Fin 240 → L0_Seed.SeedPair),
      L0_Seed.normSq (frame (slot240Equiv (0, 0, 0))) = 1 ∧
      L0_Seed.normSq (frame (slot240Equiv (2, 2, 2))) = 0 ∧
      L0_Seed.normSq (tdmFullBrickwall3DCycle 0 (Real.pi / 2)
        (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0)
        frame (slot240Equiv (2, 2, 2))) = 1 := by
  classical
  let x000 : L2_Memory240.Box240 := (0, 0, 0)
  let x222 : L2_Memory240.Box240 := (2, 2, 2)
  let frame : Fin 240 → L0_Seed.SeedPair := fun s => if s = slot240Equiv x000 then (1, 0) else (0, 0)
  have hslot_ne : slot240Equiv x222 ≠ slot240Equiv x000 := slot240Equiv.injective.ne (by decide)
  refine ⟨frame, by simp [frame, x000, L0_Seed.normSq], by simp [frame, x222, hslot_ne, L0_Seed.normSq], ?_⟩
  let fX := tdmAxisStep partnerX (Real.pi / 2) (fun _ => 0) frame
  let fY := tdmAxisStep partnerY (Real.pi / 2) (fun _ => 0) fX
  let fZ := tdmAxisStep partnerZ (Real.pi / 2) (fun _ => 0) fY
  let fEven := tdm3AxisGaugeEchoStep 0 (Real.pi / 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) frame
  let fOX := tdmAxisStep partnerOddX (Real.pi / 2) (fun _ => 0) fEven
  let fOY := tdmAxisStep partnerOddY (Real.pi / 2) (fun _ => 0) fOX
  let fOZ := tdmAxisStep partnerOddZ (Real.pi / 2) (fun _ => 0) fOY
  have hx100 : fX (slot240Equiv (1, 0, 0)) = (Complex.I, 0) := by
    change tdmAxisStep partnerX (Real.pi / 2) (fun _ => 0) frame (slot240Equiv (1, 0, 0)) = _
    rw [tdmAxisStep_eval, mix_pi_div_two_zero]
    have hp : partnerX (1, 0, 0) = (0, 0, 0) := rfl
    rw [hp]
    simp [frame, x000]
  have hy110 : fY (slot240Equiv (1, 1, 0)) = (Complex.I * Complex.I, 0) := by
    change tdmAxisStep partnerY (Real.pi / 2) (fun _ => 0) fX (slot240Equiv (1, 1, 0)) = _
    rw [tdmAxisStep_eval, mix_pi_div_two_zero]
    have hp : partnerY (1, 1, 0) = (1, 0, 0) := rfl
    rw [hp, hx100]
    simp
  have hz111 : fEven (slot240Equiv (1, 1, 1)) = (Complex.I * (Complex.I * Complex.I), 0) := by
    change L0_Seed.Q 0 (fZ (slot240Equiv (1, 1, 1))) = _
    rw [L0_Seed.Q_zero]
    change tdmAxisStep partnerZ (Real.pi / 2) (fun _ => 0) fY (slot240Equiv (1, 1, 1)) = _
    rw [tdmAxisStep_eval, mix_pi_div_two_zero]
    have hp : partnerZ (1, 1, 1) = (1, 1, 0) := rfl
    rw [hp, hy110]
    simp
  have hox211 : fOX (slot240Equiv (2, 1, 1)) = (Complex.I * (Complex.I * (Complex.I * Complex.I)), 0) := by
    change tdmAxisStep partnerOddX (Real.pi / 2) (fun _ => 0) fEven (slot240Equiv (2, 1, 1)) = _
    rw [tdmAxisStep_eval, mix_pi_div_two_zero]
    have hp : partnerOddX (2, 1, 1) = (1, 1, 1) := rfl
    rw [hp, hz111]
    simp
  have hoy221 : fOY (slot240Equiv (2, 2, 1)) =
      (Complex.I * (Complex.I * (Complex.I * (Complex.I * Complex.I))), 0) := by
    change tdmAxisStep partnerOddY (Real.pi / 2) (fun _ => 0) fOX (slot240Equiv (2, 2, 1)) = _
    rw [tdmAxisStep_eval, mix_pi_div_two_zero]
    have hp : partnerOddY (2, 2, 1) = (2, 1, 1) := rfl
    rw [hp, hox211]
    simp
  have hoz222 : fOZ (slot240Equiv (2, 2, 2)) =
      (Complex.I * (Complex.I * (Complex.I * (Complex.I * (Complex.I * Complex.I)))), 0) := by
    change tdmAxisStep partnerOddZ (Real.pi / 2) (fun _ => 0) fOY (slot240Equiv (2, 2, 2)) = _
    rw [tdmAxisStep_eval, mix_pi_div_two_zero]
    have hp : partnerOddZ (2, 2, 2) = (2, 2, 1) := rfl
    rw [hp, hoy221]
    simp
  have hfin : tdmFullBrickwall3DCycle 0 (Real.pi / 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) frame (slot240Equiv (2, 2, 2)) =
      (Complex.I * (Complex.I * (Complex.I * (Complex.I * (Complex.I * Complex.I)))), 0) := by
    change L0_Seed.Q 0 (fOZ (slot240Equiv (2, 2, 2))) = _
    rw [L0_Seed.Q_zero, hoz222]
  rw [hfin, L0_Seed.normSq]
  have hi6 : Complex.I * (Complex.I * (Complex.I * (Complex.I * (Complex.I * Complex.I)))) = (-1 : ℂ) := by
    calc
      Complex.I * (Complex.I * (Complex.I * (Complex.I * (Complex.I * Complex.I))))
        = (Complex.I * Complex.I) * (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
      _ = (-1) * (-1) * (-1) := by rw [Complex.I_mul_I]
      _ = -1 := by norm_num
  rw [hi6]
  simp

end SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
