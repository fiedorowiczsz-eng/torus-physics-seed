import SeedCore.V5.Sector.AxisFVacuum

/-!
# Kiedy Higgs może pozostać stały

Dla danych w Fix badamy prędkość pędu w jednej chwili, bez założenia,
że symetria jest zachowana przez dane sprzężenia. Podajemy także
dokładne kryterium trwałej stałości w modelu chiralnym bez Yukawy.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

open Filter Topology
variable {u : SeedPair} {hu : normSq u = 1} {c : Couplings} {q t₀ : ℝ} {W : Links n → ℝ}
variable {z : ℝ → Phase n}

/-- Zerowanie wszystkich składowych pochodnej pędu w jednej chwili. -/
def Resting (z : ℝ → Phase n) (t : ℝ) : Prop :=
  ∀ D, AlgSites D → HasDerivAt (fun s => sitePair D (asMatrices (z s).2.2)) 0 t

variable [∀ a, NeZero (n a)]

theorem momentum_rate (h : motion c W q z) (h₀ : Fix hu (z t₀))
    (hf : (z t₀).1.2.1 = fun _ => fromSeed u) {D : Sites n → Mat2} (hD : AlgSites D) :
    HasDerivAt (fun s => sitePair D (asMatrices (z s).2.2))
      (-(∑ x, scalarResidual u c.lam c.v c.gY (z t₀).1.2.2 x (D x))) t₀ := by
  obtain ⟨A, hA⟩ := h₀.embed (h.group t₀) (q := 1) one_ne_zero
  obtain ⟨d, hd, he⟩ := h.source t₀ D hD
  have hh : asMatrices (z t₀).1.2.1 = constantHiggs u := by rw [hf]; rfl
  rw [← hA, hh] at hd
  rw [hd.unique (full_higgs_rate W hu c.lam c.v c.m c.r c.gY 1 A
    (unpack (z t₀).2.1) (asMatrices (z t₀).2.2) (z t₀).1.2.2 D)] at he
  exact he

theorem resting_iff (h : motion c W q z) (h₀ : Fix hu (z t₀))
    (hf : (z t₀).1.2.1 = fun _ => fromSeed u) :
    Resting z t₀ ↔ scalarBalanced u c.lam c.v c.gY (z t₀).1.2.2 := by
  constructor
  · intro hrest
    apply (frozen_higgs_iff hu c.lam c.v c.m c.r c.gY 1 0 (z t₀).1.2.2).mp
    intro D hD
    have hh := neg_eq_zero.mp ((momentum_rate h h₀ hf hD).unique (hrest D hD))
    exact (higgsMatter_rate hu c.lam c.v c.m c.r c.gY 1 0 (z t₀).1.2.2 D).congr_deriv hh
  · intro hs D hD
    exact (momentum_rate h h₀ hf hD).congr_deriv
      (by rw [Finset.sum_eq_zero (fun x _ => hs x _ (hD x)), neg_zero])

/-- Test przy dowolnych m,r,gY. Część poprzeczna źródła chiralnego
jest kontrolowana przez iloczyn dwóch pozostałych spinorów Weyla. -/
theorem resting_pair_iff (h : motion c W q z) (h₀ : Fix hu (z t₀))
    (hf : (z t₀).1.2.1 = fun _ => fromSeed u) {P D : DiracField n}
    (hy : (z t₀).1.2.2 = join u P D) :
    Resting z t₀ ↔ (c.lam = 0 ∨ c.v ^ 2 = 1) ∧
      (c.gY = 0 ∨ ∀ x, pairInner (P x).1 (D x).2 = 0) := by
  have hsep : Separated P D := by
    apply (reflectSpin_join_iff hu _ _).mp
    rw [← hy]
    exact h₀.data.spin
  rw [resting_iff h h₀ hf, hy, hsep.scalar_iff hu]
  constructor
  · intro ht
    have hv := (ht 0).1
    have hrad : c.lam = 0 ∨ c.v ^ 2 = 1 := by
      rcases mul_eq_zero.mp hv with h₁ | h₂
      · exact Or.inl ((mul_eq_zero.mp h₁).resolve_left (by norm_num))
      · exact Or.inr (sub_eq_zero.mp h₂).symm
    exact ⟨hrad, or_iff_not_imp_left.mpr fun hg x => (ht x).2.resolve_left hg⟩
  · rintro ⟨hv, hg⟩ x
    refine ⟨?_, hg.imp_right fun h' => h' x⟩
    rcases hv with hl | hv
    · simp [hl]
    · simp [hv]

theorem constant_forces_momentum (h : motion c W q z)
    (hf : ∀ t, (z t).1.2.1 = fun _ => fromSeed u) (t : ℝ) : (z t).2.2 = 0 := by
  funext x
  apply Subtype.ext
  have hd := h.higgsVelocity t x
  simp only [hf] at hd
  exact hd.unique (MRate.const _ t)

theorem frozen_iff (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : Chiral c) (h : motion c W q z) (h₀ : Fix hu (z t₀))
    (hf : (z t₀).1.2.1 = fun _ => fromSeed u) :
    (∀ t, (z t).1.2.1 = fun _ => fromSeed u) ↔
      (z t₀).2.2 = 0 ∧ (c.lam = 0 ∨ c.v ^ 2 = 1) := by
  constructor
  · intro hcst
    have hp := constant_forces_momentum h hcst
    have hr : Resting z t₀ := by
      intro D _
      simp only [hp]
      exact hasDerivAt_const _ _
    have hb := (resting_iff h h₀ hf).mp hr
    rw [hc.yukawa] at hb
    exact ⟨hp t₀, (scalarBalanced_zero hu _ _ _).mp hb⟩
  · rintro ⟨hp, hv⟩ t
    exact (h₀.frozen hW hg hq hc hv h hf hp t).1

theorem momentum_departure (h : motion c W q z) (h₀ : Fix hu (z t₀))
    (hf : (z t₀).1.2.1 = fun _ => fromSeed u) (hp : (z t₀).2.2 = 0)
    (hn : ¬Resting z t₀) : ∀ᶠ t in 𝓝[≠] t₀, (z t).2.2 ≠ 0 := by
  unfold Resting at hn
  push Not at hn
  obtain ⟨D, hD, hn⟩ := hn
  have hd := momentum_rate h h₀ hf hD
  have hne : -(∑ x, scalarResidual u c.lam c.v c.gY (z t₀).1.2.2 x (D x)) ≠ 0 :=
    fun he => hn (hd.congr_deriv he)
  filter_upwards [hd.tendsto_slope.eventually_ne hne] with t ht he
  apply ht
  simp [slope, he, hp]

end SeedCore.V5.AxisF
