import SeedCore.V5.EYMH.B4EYBridge
import SeedCore.V5.EYMH.B4EYCompact
import SeedCore.V5.EYMH.B4EYSolved

/-! # Wersja klasyczna oraz konsekwencje równań z v4 -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord SeedCore.L5_UnifiedEYMHPlebanski

variable {a b αG lam : ℝ} {f : Fields}

theorem stationary_iff_bfm_closed (hα : αG ≠ 0) (lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : ClassicalData a b f) :
    Stationary αG lam a b f ↔ ∀ r ∈ Icc a b, BFMAt αG lam f r := by
  rw [stationary_iff_euler_closed αG lam ha hab hf]
  exact forall_congr' fun r => forall_congr' fun hr =>
    euler_iff_bfm hα lam f (radial_ne ha hr) ((hf.reg mass).diff r hr) ((hf.reg logA).diff r hr)

theorem compact_iff_bfm_closed (hα : αG ≠ 0) (lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : ClassicalData a b f) :
    CompactStationary αG lam a b f ↔ ∀ r ∈ Icc a b, BFMAt αG lam f r :=
  (stationary_iff_compact αG lam ha hab hf).symm.trans (stationary_iff_bfm_closed hα lam ha hab hf)

/-- Wersja normalna, z wyznaczonymi drugimi pochodnymi pól materii. -/
theorem stationary_iff_normal (hα : αG ≠ 0) (lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Regular a b f) (hn : ∀ r ∈ Ioo a b, radialN f r ≠ 0) :
    Stationary αG lam a b f ↔ ∀ r ∈ Ioo a b, NormalAt αG lam f r := by
  rw [stationary_iff_bfm hα lam ha hab hf]
  exact forall_congr' fun r => forall_congr' fun hr =>
    bfm_iff_normal αG lam f (radial_ne ha (mem_Icc_of_Ioo hr)) (hn r hr)

/-- Dla pól C¹ równania metryki zachodzą także na końcach, gdyż
oba pędy geometryczne są klasy C¹. -/
theorem Stationary.gravity_closed (hs : Stationary αG lam a b f)
    (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    ∀ r ∈ Icc a b, GravityAt αG lam f r := by
  have he := (stationary_iff_euler αG lam ha hab hf).mp hs
  have extend : ∀ i, C1 a b (radialMomentum αG f i) →
      ∀ r ∈ Icc a b, EulerComponent αG lam f r i := by
    intro i hp
    have ht : EqOn (deriv (radialMomentum αG f i)) (radialForce αG lam f i) (Ioo a b) := by
      intro r hr
      exact ((euler_component_iff αG lam f (radial_ne ha (mem_Icc_of_Ioo hr)) i).mp
        (he r hr i)).deriv
    have hc : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
    have hall := ht.of_subset_closure hp.contDeriv (hf.cont_force ha αG lam i)
      Ioo_subset_Icc_self hc
    intro r hr
    exact (euler_component_iff αG lam f (radial_ne ha hr) i).mpr
      ((hp.diff r hr).hasDerivAt.congr_deriv (hall hr))
  intro r hr
  exact (gravity_iff_v4 αG lam f (radial_ne ha hr) ((hf mass).diff r hr)
    ((hf logA).diff r hr)).mp ⟨extend mass hf.lapse_c1 r hr, extend logA (C1.const a b 0) r hr⟩

/-- Monotoniczność masy teraz ze stacjonarności samej całki. -/
theorem Stationary.mass_monotone (hs : Stationary αG lam a b f)
    (ha : 0 < a) (hab : a < b) (hf : Regular a b f)
    (hα : 0 ≤ αG) (hl : 0 ≤ lam) (hn : ∀ r ∈ Icc a b, 0 ≤ radialN f r) :
    f mass a ≤ f mass b :=
  bfmMass_monotone hα hl hab.le (μ := f mass) (w := f yangMills) (wp := deriv (f yangMills))
    (h := f higgs) (hp := deriv (f higgs)) hn
    (fun r hr => (hs.gravity_closed ha hab hf r hr).1)

/-- Przesunięcie ku czerwieni dla normalizacji A(b) = 1. -/
theorem Stationary.redshift (hs : Stationary αG lam a b f)
    (ha : 0 < a) (hab : a < b) (hf : Regular a b f)
    (hα : 0 ≤ αG) (hOuter : f logA b = 0) (hm : 0 ≤ f mass a) :
    radialA f a ≤ 1 ∧ radialA f a * Real.sqrt (radialN f a) ≤ 1 :=
  bfm_core_redshift hα ha hab.le (logA := f logA) (wp := deriv (f yangMills))
    (hp := deriv (f higgs)) (fun r hr => (hs.gravity_closed ha hab hf r hr).2) hOuter hm

end SeedCore.V5.B4EY
