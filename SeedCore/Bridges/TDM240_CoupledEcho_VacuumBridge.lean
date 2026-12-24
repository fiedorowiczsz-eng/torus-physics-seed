import SeedCore.Spine
import SeedCore.Bridges.TDM240_CoexistingSites_Discharge
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge — Sprzężenie TDM-240 i selekcja próżni (`R115–R118`)

Rozszerza model `TDM240_CoexistingSites_Discharge` w dwóch krokach przyczynowych z `SeedCore`:
1. **Unitarne sprzężenie między szczelinami czasowymi (`CoupledFieldDynamicsGate` discharge):**
   operator mieszania wiązek `pairBeamMix κ` sprzęga sąsiednie szczeliny `slot240Equiv x`
   i `slot240Equiv (partnerX x)` (przesunięcie zegarowe `+20 mod 60` + bit `flipA`),
   zachowuje dokładną sumaryczną normę ramki 240 taktów (`tdmCoupledEchoStep_conserves_total_norm`)
   oraz realizuje nietrywialny transport wzbudzenia z `stepX (0,0,0)` do `(0,0,0)`,
   wyładowując bramkę `Gates.CoupledFieldDynamicsGate`.
2. **Łamanie degeneracji energetycznej (`VacuumSelectionGate` discharge):**
   energia sieciowa `tdmLatticeEnergy` zbudowana bezpośrednio z `L3_LinkTransport.linkMismatchCost`
   daje ścisłą hierarchię konfiguracji na `Box240`:
   `tdmLatticeEnergy κ 0 uniformVac = 0 < 960 * κ (= stripeX) < 2880 * κ (= checker3D)`,
   i wyładowuje bramkę `Gates.VacuumSelectionGate` przez `Gates.dischargeGate`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section

namespace SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge

open SeedCore
open SeedCore.Bridges.TDM240_CoexistingSites_Discharge

/-! ## Część A: Unitarne sprzężenie między szczelinami czasowymi TDM-240 -/

/-- Parowanie sąsiednich szczelin wzdłuż pierwszej współrzędnej `Fin 6` (`0↔1, 2↔3, 4↔5`). -/
def flipEvenPair6 : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨_ + 6, h⟩ => False.elim (by omega)

theorem flipEvenPair6_involutive : Function.Involutive flipEvenPair6
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨_ + 6, h⟩ => False.elim (by omega)

/-- Inwolucyjny partner sąsiedni na siatce `Box240`. -/
def partnerX (x : L2_Memory240.Box240) : L2_Memory240.Box240 :=
  (flipEvenPair6 x.1, x.2.1, x.2.2)

theorem partnerX_involutive : Function.Involutive partnerX := by
  intro ⟨a, b, c⟩
  simp [partnerX, flipEvenPair6_involutive a]

/-- Jawna równoważność inwolucyjna partnera na `Box240`. -/
def partnerXEquiv : L2_Memory240.Box240 ≃ L2_Memory240.Box240 where
  toFun := partnerX
  invFun := partnerX
  left_inv := partnerX_involutive
  right_inv := partnerX_involutive

theorem partnerX_zero : partnerX (0, 0, 0) = L2_Memory240.stepX (0, 0, 0) :=
  rfl

/-- Unitarny sprzęgacz fazowy dwóch par Ziarna (`SU(2)` na przestrzeni dwóch szczelin TDM). -/
def pairBeamMix (κ : ℝ) (u v : L0_Seed.SeedPair) : L0_Seed.SeedPair :=
  ((Real.cos κ : ℂ) * u.1 + Complex.I * (Real.sin κ : ℂ) * v.1,
   (Real.cos κ : ℂ) * u.2 + Complex.I * (Real.sin κ : ℂ) * v.2)

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Zachowanie sumarycznej normy pary szczelin pod sprzężeniem `pairBeamMix κ`. -/
theorem pairBeamMix_sum_normSq (κ : ℝ) (u v : L0_Seed.SeedPair) :
    L0_Seed.normSq (pairBeamMix κ u v) + L0_Seed.normSq (pairBeamMix κ v u) =
      L0_Seed.normSq u + L0_Seed.normSq v := by
  rcases u with ⟨⟨ux1, uy1⟩, ⟨ux2, uy2⟩⟩
  rcases v with ⟨⟨vx1, vy1⟩, ⟨vx2, vy2⟩⟩
  unfold L0_Seed.normSq pairBeamMix
  rw [complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq,
    complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have htrig : Real.cos κ ^ 2 + Real.sin κ ^ 2 = 1 := Real.cos_sq_add_sin_sq κ
  linear_combination (ux1 ^ 2 + uy1 ^ 2 + ux2 ^ 2 + uy2 ^ 2 +
    vx1 ^ 2 + vy1 ^ 2 + vx2 ^ 2 + vy2 ^ 2) * htrig

private lemma sum_equiv_pair_invariant {α : Type} [Fintype α]
    (e : α ≃ α) (he : ∀ x, e (e x) = x)
    (g : α → α → ℝ) (w : α → ℝ)
    (hpair : ∀ x, g x (e x) + g (e x) x = w x + w (e x)) :
    (∑ x : α, g x (e x)) = ∑ x : α, w x := by
  have h1 : (∑ x : α, g (e x) x) = ∑ x : α, g x (e x) := by
    rw [← e.sum_comp (fun y => g y (e y))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [he x]
  have h2 : (∑ x : α, w (e x)) = ∑ x : α, w x := e.sum_comp w
  have h3 : (∑ x : α, (g x (e x) + g (e x) x)) = ∑ x : α, (w x + w (e x)) :=
    Finset.sum_congr rfl fun x _ => hpair x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2] at h3
  linarith

/-- Pełny krok ewolucji ramki TDM-240 łączący lokalny obrót `L0_Seed.Q ω` ze sprzężeniem `pairBeamMix κ`. -/
def tdmCoupledEchoStep (ω κ : ℝ) (frame : Fin 240 → L0_Seed.SeedPair) :
    Fin 240 → L0_Seed.SeedPair :=
  fun s =>
    let x := slot240Equiv.symm s
    L0_Seed.Q ω (pairBeamMix κ (frame (slot240Equiv x)) (frame (slot240Equiv (partnerX x))))

/-- Sprzężony krok echa TDM-240 zachowuje dokładnie całkowitą normę ramki 240 taktów. -/
theorem tdmCoupledEchoStep_conserves_total_norm (ω κ : ℝ) (frame : Fin 240 → L0_Seed.SeedPair) :
    (∑ x : L2_Memory240.Box240,
      L0_Seed.normSq (tdmCoupledEchoStep ω κ frame (slot240Equiv x))) =
    ∑ x : L2_Memory240.Box240, L0_Seed.normSq (frame (slot240Equiv x)) := by
  have hstep :
      (∑ x : L2_Memory240.Box240,
        L0_Seed.normSq (tdmCoupledEchoStep ω κ frame (slot240Equiv x))) =
      ∑ x : L2_Memory240.Box240,
        L0_Seed.normSq (pairBeamMix κ (frame (slot240Equiv x)) (frame (slot240Equiv (partnerX x)))) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    dsimp only [tdmCoupledEchoStep]
    rw [slot240Equiv.symm_apply_apply, L0_Seed.Q_preserves_normSq]
  rw [hstep]
  exact sum_equiv_pair_invariant partnerXEquiv partnerX_involutive
    (fun x y => L0_Seed.normSq (pairBeamMix κ (frame (slot240Equiv x)) (frame (slot240Equiv y))))
    (fun x => L0_Seed.normSq (frame (slot240Equiv x)))
    (fun x => pairBeamMix_sum_normSq κ (frame (slot240Equiv x)) (frame (slot240Equiv (partnerX x))))

/-- Konstruktywny świadek TDM-240 wyładowujący bramkę `CoupledFieldDynamicsGate`. -/
def tdmCoupledDynamicsWitness : Gates.CoupledFieldDynamicsGate where
  fieldConfig := Fin 240 → L0_Seed.SeedPair
  readSite frame x := frame (slot240Equiv x)
  coupledStep := tdmCoupledEchoStep
  total_norm_conserved := tdmCoupledEchoStep_conserves_total_norm
  nontrivial_spatial_transport := by
    classical
    let x₀ : L2_Memory240.Box240 := (0, 0, 0)
    let x₁ : L2_Memory240.Box240 := L2_Memory240.stepX x₀
    let ψ : Fin 240 → L0_Seed.SeedPair :=
      fun s => if s = slot240Equiv x₁ then (1, 0) else (0, 0)
    have hne : x₀ ≠ x₁ := by decide
    have hslot_ne : slot240Equiv x₀ ≠ slot240Equiv x₁ := slot240Equiv.injective.ne hne
    have hpartner : partnerX x₀ = x₁ := rfl
    refine ⟨0, Real.pi / 2, ψ, x₀, ?_, ?_, ?_⟩
    · simp [ψ, hslot_ne, L0_Seed.normSq]
    · simp [ψ, show L2_Memory240.stepX x₀ = x₁ from rfl, L0_Seed.normSq]
    · dsimp only [tdmCoupledEchoStep]
      rw [slot240Equiv.symm_apply_apply, L0_Seed.Q_zero, hpartner]
      have hψ0 : ψ (slot240Equiv x₀) = (0, 0) := by simp [ψ, hslot_ne]
      have hψ1 : ψ (slot240Equiv x₁) = (1, 0) := by simp [ψ]
      rw [hψ0, hψ1]
      unfold pairBeamMix L0_Seed.normSq
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- **Bezwarunkowe wyładowanie bramki dynamiki sprzężonej TDM (`Gates.dischargeDepGate`):**
zachowanie całkowitej normy podczas wymiany amplitud między szczelinami. -/
theorem tdm240_discharges_coupled_norm_conservation (ω κ : ℝ)
    (frame : Fin 240 → L0_Seed.SeedPair) :
    (∑ x : L2_Memory240.Box240,
      L0_Seed.normSq (tdmCoupledEchoStep ω κ frame (slot240Equiv x))) =
    ∑ x : L2_Memory240.Box240, L0_Seed.normSq (frame (slot240Equiv x)) := by
  have hCond : ∀ G : Gates.CoupledFieldDynamicsGate, ∀ φ : G.fieldConfig,
      (∑ x : L2_Memory240.Box240, L0_Seed.normSq (G.readSite (G.coupledStep ω κ φ) x)) =
        ∑ x : L2_Memory240.Box240, L0_Seed.normSq (G.readSite φ x) :=
    fun G φ => G.total_norm_conserved ω κ φ
  exact Gates.dischargeDepGate
    (Target := fun G : Gates.CoupledFieldDynamicsGate => ∀ φ : G.fieldConfig,
      (∑ x : L2_Memory240.Box240, L0_Seed.normSq (G.readSite (G.coupledStep ω κ φ) x)) =
        ∑ x : L2_Memory240.Box240, L0_Seed.normSq (G.readSite φ x))
    tdmCoupledDynamicsWitness hCond frame

/-- **Bezwarunkowe wyładowanie nietrywialnego transportu między szczelinami (`stepX` → `0`).** -/
theorem tdm240_discharges_coupled_spatial_transport :
    ∃ (ω κ : ℝ) (frame : Fin 240 → L0_Seed.SeedPair) (x : L2_Memory240.Box240),
      L0_Seed.normSq (frame (slot240Equiv x)) = 0 ∧
      0 < L0_Seed.normSq (tdmCoupledEchoStep ω κ frame (slot240Equiv x)) := by
  have hCond : ∀ G : Gates.CoupledFieldDynamicsGate,
      ∃ (ω κ : ℝ) (φ : G.fieldConfig) (x : L2_Memory240.Box240),
        L0_Seed.normSq (G.readSite φ x) = 0 ∧
        0 < L0_Seed.normSq (G.readSite (G.coupledStep ω κ φ) x) := by
    intro G
    obtain ⟨ω, κ, φ, x, hx0, _hx1, hpos⟩ := G.nontrivial_spatial_transport
    exact ⟨ω, κ, φ, x, hx0, hpos⟩
  exact Gates.dischargeDepGate
    (Target := fun G : Gates.CoupledFieldDynamicsGate =>
      ∃ (ω κ : ℝ) (φ : G.fieldConfig) (x : L2_Memory240.Box240),
        L0_Seed.normSq (G.readSite φ x) = 0 ∧
        0 < L0_Seed.normSq (G.readSite (G.coupledStep ω κ φ) x))
    tdmCoupledDynamicsWitness hCond

/-! ## Część B: Energia sieciowa z `L3_LinkTransport` i wyładowanie `VacuumSelectionGate` -/

/-- Energia połączeniowa pojedynczego miejsca `x : Box240` zbudowana z `L3_LinkTransport.linkMismatchCost`. -/
def siteEnergy (κ lam : ℝ) (φ : L2_Memory240.Box240 → ℂ) (x : L2_Memory240.Box240) : ℝ :=
  L3_LinkTransport.linkMismatchCost κ 1 (φ x) (φ (L2_Memory240.stepX x)) +
  L3_LinkTransport.linkMismatchCost κ 1 (φ x) (φ (L2_Memory240.stepY x)) +
  L3_LinkTransport.linkMismatchCost κ 1 (φ x) (φ (L2_Memory240.stepZ x)) +
  lam * (‖φ x‖ - 1) ^ 2

/-- Całkowita energia konfiguracji pola na 240 miejscach `Box240`. -/
def tdmLatticeEnergy (κ lam : ℝ) (φ : L2_Memory240.Box240 → ℂ) : ℝ :=
  ∑ x : L2_Memory240.Box240, siteEnergy κ lam φ x

def uniformVac : L2_Memory240.Box240 → ℂ := fun _ => 1

def stripeXConfig : L2_Memory240.Box240 → ℂ :=
  fun x => if x.1.val % 2 = 0 then 1 else -1

def checker3DConfig : L2_Memory240.Box240 → ℂ :=
  fun x => if (x.1.val + x.2.1.val + x.2.2.val) % 2 = 0 then 1 else -1

private lemma checker_flip_cost {u v : ℂ} (hsign : u = 1 ∧ v = -1 ∨ u = -1 ∧ v = 1) (κ : ℝ) :
    L3_LinkTransport.linkMismatchCost κ 1 u v = 4 * κ := by
  unfold L3_LinkTransport.linkMismatchCost
  rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · subst hu hv
    have hs : ((-1 : ℂ) - 1 * 1) = (-2 : ℂ) := by norm_num
    rw [hs, norm_neg]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    ring
  · subst hu hv
    have hs : ((1 : ℂ) - 1 * (-1 : ℂ)) = (2 : ℂ) := by norm_num
    rw [hs]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    ring

private lemma checker_pair_opposite (p q : ℕ) (hp : q % 2 ≠ p % 2) :
    (if p % 2 = 0 then (1 : ℂ) else -1) = 1 ∧ (if q % 2 = 0 then (1 : ℂ) else -1) = -1 ∨
    (if p % 2 = 0 then (1 : ℂ) else -1) = -1 ∧ (if q % 2 = 0 then (1 : ℂ) else -1) = 1 := by
  have h1 : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have h2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases h1 with ha | ha <;> rcases h2 with hb | hb
  · exact absurd (ha.trans hb.symm) hp.symm
  · left; simp [ha, hb]
  · right; simp [ha, hb]
  · exact absurd (ha.trans hb.symm) hp.symm

private lemma stripe_flip_cost (κ : ℝ) (x : L2_Memory240.Box240) :
    L3_LinkTransport.linkMismatchCost κ 1 (stripeXConfig x)
      (stripeXConfig (L2_Memory240.stepX x)) = 4 * κ := by
  rcases x with ⟨⟨a, ha⟩, b, c⟩
  have hxpar : (a + 1) % 6 % 2 ≠ a % 2 := by omega
  simpa [stripeXConfig, L2_Memory240.stepX] using
    checker_flip_cost (checker_pair_opposite a ((a + 1) % 6) hxpar) κ

private lemma stripe_site_energy (κ : ℝ) (x : L2_Memory240.Box240) :
    siteEnergy κ 0 stripeXConfig x = 4 * κ := by
  have hy : stripeXConfig (L2_Memory240.stepY x) = stripeXConfig x := rfl
  have hz : stripeXConfig (L2_Memory240.stepZ x) = stripeXConfig x := rfl
  have hcx := stripe_flip_cost κ x
  unfold siteEnergy
  rw [hcx, hy, hz]
  simp [L3_LinkTransport.linkMismatchCost]

private lemma checker_site_energy (κ : ℝ) (x : L2_Memory240.Box240) :
    siteEnergy κ 0 checker3DConfig x = 12 * κ := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  have hxpar : ((a + 1) % 6 + b + c) % 2 ≠ (a + b + c) % 2 := by omega
  have hypar : (a + (b + 1) % 4 + c) % 2 ≠ (a + b + c) % 2 := by omega
  have hzpar : (a + b + (c + 1) % 10) % 2 ≠ (a + b + c) % 2 := by omega
  have hcx := checker_flip_cost (checker_pair_opposite (a + b + c) ((a + 1) % 6 + b + c) hxpar) κ
  have hcy := checker_flip_cost (checker_pair_opposite (a + b + c) (a + (b + 1) % 4 + c) hypar) κ
  have hcz := checker_flip_cost (checker_pair_opposite (a + b + c) (a + b + (c + 1) % 10) hzpar) κ
  unfold siteEnergy
  dsimp only [checker3DConfig, L2_Memory240.stepX, L2_Memory240.stepY, L2_Memory240.stepZ]
  rw [hcx, hcy, hcz]
  ring

theorem tdmLatticeEnergy_uniform_zero (κ lam : ℝ) :
    tdmLatticeEnergy κ lam uniformVac = 0 :=
  Finset.sum_eq_zero fun _ _ => by simp [siteEnergy, uniformVac, L3_LinkTransport.linkMismatchCost]

theorem tdmLatticeEnergy_stripe_exact (κ : ℝ) :
    tdmLatticeEnergy κ 0 stripeXConfig = 960 * κ := by
  unfold tdmLatticeEnergy
  have hsum :
      (∑ x : L2_Memory240.Box240, siteEnergy κ 0 stripeXConfig x) =
      ∑ _x : L2_Memory240.Box240, (4 * κ) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    exact stripe_site_energy κ x
  rw [hsum, Finset.sum_const, Finset.card_univ, L2_Memory240.card_box240, nsmul_eq_mul]
  ring

theorem tdmLatticeEnergy_checker_exact (κ : ℝ) :
    tdmLatticeEnergy κ 0 checker3DConfig = 2880 * κ := by
  unfold tdmLatticeEnergy
  have hsum :
      (∑ x : L2_Memory240.Box240, siteEnergy κ 0 checker3DConfig x) =
      ∑ _x : L2_Memory240.Box240, (12 * κ) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    exact checker_site_energy κ x
  rw [hsum, Finset.sum_const, Finset.card_univ, L2_Memory240.card_box240, nsmul_eq_mul]
  ring

/-- **Rozszczepienie energetyczne `Box240` (część 1 — próżnia < paski `stripeX`):**
łamie degenerację między stanem jednorodnym a konfiguracją paskową o normie jednostkowej. -/
theorem tdmLatticeEnergy_uniform_lt_stripe {κ : ℝ} (hκ : 0 < κ) :
    tdmLatticeEnergy κ 0 uniformVac < tdmLatticeEnergy κ 0 stripeXConfig := by
  rw [tdmLatticeEnergy_uniform_zero, tdmLatticeEnergy_stripe_exact]
  linarith

/-- **Rozszczepienie energetyczne `Box240` (część 2 — paski `stripeX` < szachownica `checker3D`):**
wykazuje ścisłą hierarchię energii `0 < 960κ < 2880κ` z samej struktury `L3_LinkTransport`. -/
theorem tdmLatticeEnergy_stripe_lt_checker {κ : ℝ} (hκ : 0 < κ) :
    tdmLatticeEnergy κ 0 stripeXConfig < tdmLatticeEnergy κ 0 checker3DConfig := by
  rw [tdmLatticeEnergy_stripe_exact, tdmLatticeEnergy_checker_exact]
  linarith

private lemma sum_strict_min_poly {α : Type} [Fintype α]
    (vac φ : α → ℂ) (e : (α → ℂ) → α → ℝ)
    (hvac : ∀ x : α, e vac x = 0)
    (hnn : ∀ x : α, 0 ≤ e φ x)
    (hpos : ∀ x : α, ‖φ x‖ ≠ ‖vac x‖ → 0 < e φ x)
    (hdiff : ∃ x : α, ‖φ x‖ ≠ ‖vac x‖) :
    (∑ x : α, e vac x) < ∑ x : α, e φ x := by
  have hz : (∑ x : α, e vac x) = 0 := Finset.sum_eq_zero fun x _ => hvac x
  rw [hz]
  exact hdiff.elim fun x₀ hx₀ =>
    Finset.sum_pos' (fun x _ => hnn x) ⟨x₀, Finset.mem_univ x₀, hpos x₀ hx₀⟩

private lemma siteEnergy_vac_zero (x : L2_Memory240.Box240) :
    siteEnergy 1 1 uniformVac x = 0 := by
  simp [siteEnergy, uniformVac, L3_LinkTransport.linkMismatchCost]

private lemma siteEnergy_one_nonneg (φ : L2_Memory240.Box240 → ℂ) (x : L2_Memory240.Box240) :
    0 ≤ siteEnergy 1 1 φ x := by
  unfold siteEnergy L3_LinkTransport.linkMismatchCost
  positivity

private lemma siteEnergy_one_pos (φ : L2_Memory240.Box240 → ℂ) (x : L2_Memory240.Box240)
    (hx : ‖φ x‖ ≠ ‖uniformVac x‖) : 0 < siteEnergy 1 1 φ x := by
  have hun : ‖uniformVac x‖ = 1 := by simp [uniformVac]
  have hne : ‖φ x‖ - 1 ≠ 0 := fun h => hx (by linarith)
  have hlam : 0 < (1 : ℝ) * (‖φ x‖ - 1) ^ 2 := mul_pos zero_lt_one (sq_pos_of_ne_zero hne)
  unfold siteEnergy L3_LinkTransport.linkMismatchCost
  have h1 : 0 ≤ (1 : ℝ) * ‖φ (L2_Memory240.stepX x) - 1 * φ x‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 : ℝ) * ‖φ (L2_Memory240.stepY x) - 1 * φ x‖ ^ 2 := by positivity
  have h3 : 0 ≤ (1 : ℝ) * ‖φ (L2_Memory240.stepZ x) - 1 * φ x‖ ^ 2 := by positivity
  linarith

/-- Konstruktywny świadek wyładowujący bramkę `VacuumSelectionGate`. -/
def tdmVacuumSelectionWitness : Gates.VacuumSelectionGate where
  energyDensity := tdmLatticeEnergy 1 1
  uniqueVacuum := uniformVac
  strict_minimum φ hdiff :=
    sum_strict_min_poly uniformVac φ (siteEnergy 1 1)
      siteEnergy_vac_zero (siteEnergy_one_nonneg φ) (siteEnergy_one_pos φ) hdiff

/-- **Bezwarunkowe wyładowanie bramki `VacuumSelectionGate` (`Gates.dischargeGate`):**
każda zmiana lokalnej normy względem próżni jednorodnej ściśle podnosi energię sieci `tdmLatticeEnergy 1 1`. -/
theorem tdm240_discharges_vacuum_selection (φ : L2_Memory240.Box240 → ℂ)
    (hdiff : ∃ x : L2_Memory240.Box240, ‖φ x‖ ≠ ‖uniformVac x‖) :
    tdmLatticeEnergy 1 1 uniformVac < tdmLatticeEnergy 1 1 φ :=
  Gates.dischargeGate
    (Target := tdmLatticeEnergy 1 1 uniformVac < tdmLatticeEnergy 1 1 φ)
    tdmVacuumSelectionWitness
    (fun _G => tdmVacuumSelectionWitness.strict_minimum φ hdiff)

end SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge
