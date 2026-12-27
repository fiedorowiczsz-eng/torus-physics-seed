import SeedCore.V5.LiePotential.BchANeutral
import SeedCore.V5.LiePotential.BchAUniform
import SeedCore.V5.LiePotential.BchAWalls

/-!
# Przeszkoda na neutralnej parze z niezerowym prądem

Porównujemy dane przed i po zmianie ram. Więz Gaussa w NeutralCurrent
to standardowy więz dla projekcji do zmiennych 36A. Nie nakładamy go
jako dodatkowego postulatu na potencjały. Nowy pęd zero wystarcza do
uzyskania więzu po obu stronach. Nawet przy dowolnym innym nowym pędzie
nie można uniknąć wzrostu energii.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b c : Fin 3} {g : Gauge n}

/-- Ten sam wyjściowy dublet i te same dwie konfiguracje zwarte dla
wszystkich ładunków. Obie składowe dubletu mają ściśle dodatnią gęstość. -/
theorem uniform_neutral_gap (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hn : ¬ ∀ x, g.val x = g.val 0) :
    ∃ (f : Sites n → Color) (k m : Gauge n) (Ψ : DoubletField n) (d : ℝ), 0 < d ∧
      ∀ q : ℝ, q ≠ 0 → let A := gradient (q⁻¹ • f)
        energy A = 0 ∧ Lifts q k 0 A ∧ NeutralCurrent q A Ψ ∧ (∃ B, Lifts q g A B) ∧
        ∀ B, Lifts q g A B → Lifts q m 0 B ∧ NeutralCurrent q B (moveSpin g Ψ) ∧
          d ≤ q^2 * energy B ∧ ∀ (c : Couplings) (Φ : Scalar n) (r : Mom n),
            d ≤ q^2 * (total q c B (moveHiggs g Φ) (moveSpin g Ψ) r - total q c A Φ Ψ 0) := by
  obtain ⟨f,k,m,d,hd,hm,hf⟩ := uniform_full_flat hab ha hb hn
  refine ⟨f,k,m,population k,d,hd,?_⟩
  intro q hq A
  obtain ⟨he,hk,hex,hgap⟩ := hf q hq
  refine ⟨he,hk,neutral_on_pure hk,hex,?_⟩
  intro B hB
  obtain ⟨hm',hb',ht⟩ := hgap B hB
  refine ⟨hm',?_,hb',fun c Φ r => ht c Φ (population k) r⟩
  rw [population_move hm]
  exact neutral_on_pure hm'

/-- Już próba zerowymi pędami i neutralnymi danymi z prądem,
dla jednych ustalonych sprzężeń i jednego Higgsa, rozstrzyga całość. -/
theorem constrained_iff (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (g : Gauge n) (c : Couplings) (Φ : Scalar n) :
    (∀ A Ψ, energy A = 0 → NeutralCurrent q A Ψ → ∃ B r, Lifts q g A B ∧
      total q c B (moveHiggs g Φ) (moveSpin g Ψ) r ≤ total q c A Φ Ψ 0) ↔
      ∀ x, g.val x = g.val 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨f,k,he,hk,_,hf⟩ := strict_full_flat hq hab ha hb hn
    obtain ⟨B,r,hB,hr⟩ := h (gradient f) (population k) he (neutral_on_pure hk)
    exact ((hf B hB).2.2 c Φ (population k) r).not_ge hr
  · intro hg A Ψ _ _
    exact (total_nonincrease_iff q g c Φ Ψ).mpr (global_lift _ _ hg) A

/-- Jawne oszacowanie na konfiguracji z czterema narożnikami i neutralną
materią. Przed zmianą ram wszystkie łącza są jednostkowe. -/
theorem neutral_layered (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : 1 < n a)
    (hb : 1 < n b) {t : ℝ} (hp : 0 < t) (ht : t < Real.pi/2)
    {B : Potential n} (hB : Lifts q (plateGauge a b t) 0 B) :
    let Ψ := population (identityGauge n)
    let G := plateGauge (n := n) a b t
    NeutralCurrent q 0 Ψ ∧ NeutralCurrent q B (moveSpin G Ψ) ∧
      ∀ (c₀ : Couplings) (Φ : Scalar n) (r : Mom n),
      2 * n c * (24/25 * t * Real.sin (2*t))^2 ≤
        q^2 * (total q c₀ B (moveHiggs G Φ) (moveSpin G Ψ) r - total q c₀ 0 Φ Ψ 0) := by
  intro Ψ G
  have h0 : Lifts q (identityGauge n) 0 0 := by
    funext i x
    simp [identityGauge,nonAbelianGaugeTransform,project]
  have hm (x : Sites n) : G.val x = G.val x * (identityGauge n).val x := by
    simp [identityGauge]
  refine ⟨neutral_on_pure h0,?_,?_⟩
  · unfold Ψ
    rw [population_move hm]
    exact neutral_on_pure hB
  intro c₀ Φ r
  rw [total_change hB,energy_zero,sub_zero,kinetic,kinetic,map_zero,zero_div,sub_zero]
  exact (layered_gap hab hac hbc ha hb hp ht hB).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (div_nonneg (metric_nonneg r) (by norm_num))) (sq_nonneg q))

end SeedCore.V5.BchA
