import SeedCore.V5.Sector.JetFinite
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Compactness.Compact

/-!
# Zera wspólne w czasie

Punkt skupienia wspólnych zer wymusza zanik każdej pochodnej w tej chwili.
W algebrze noetherowskiej daje to zanik na całej trajektorii. W przeciwnym
razie wspólne zera są izolowane i jest ich skończenie wiele w każdym
zwartym przedziale czasu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.JetFinite

open Set Filter
open scoped Topology

theorem zero_at_accPt {g : ℝ → ℝ} (hg : Continuous g) {u : ℝ}
    (ha : AccPt u (𝓟 {t | g t = 0})) : g u = 0 :=
  (clusterPt_principal_iff_frequently.mp ha.clusterPt).mem_of_closed
    (isClosed_eq hg continuous_const)

/-- Pomiędzy każdym zerem różnym od u a punktem skupienia u leży zero
pochodnej. Wniosek nie wymaga analityczności. -/
theorem derivative_accPt {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) {u : ℝ}
    (ha : AccPt u (𝓟 {t | g t = 0})) : AccPt u (𝓟 {t | g' t = 0}) := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hu := zero_at_accPt hc ha
  apply accPt_iff_nhds.mpr
  intro U hU
  obtain ⟨a, b, ⟨hau, hub⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨t, ⟨⟨hat, htb⟩, ht⟩, hne⟩ := accPt_iff_nhds.mp ha _ (Ioo_mem_nhds hau hub)
  change g t = 0 at ht
  rcases hne.lt_or_gt with htu | hut
  · obtain ⟨s, ⟨hts, hsu⟩, hs⟩ := exists_hasDerivAt_eq_zero htu hc.continuousOn
      (ht.trans hu.symm) (fun s _ => hg s)
    exact ⟨s, ⟨hsub ⟨hat.trans hts, hsu.trans hub⟩, hs⟩, hsu.ne⟩
  · obtain ⟨s, ⟨hus, hst⟩, hs⟩ := exists_hasDerivAt_eq_zero hut hc.continuousOn
      (hu.trans ht.symm) (fun s _ => hg s)
    exact ⟨s, ⟨hsub ⟨hau.trans hus, hst.trans htb⟩, hs⟩, hus.ne'⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {F : X → X} {A : Subalgebra ℝ (X → ℝ)} {z : ℝ → X}

/-- Część czysto różniczkowa działa bez założenia o skończonym generowaniu. -/
theorem Differential.iterate_zero_of_accPt (hd : Differential F A) {g : X → ℝ}
    (hg : g ∈ A) (hz : ∀ t, HasDerivAt z (F (z t)) t) {u : ℝ}
    (ha : AccPt u (𝓟 {t | g (z t) = 0})) (k : ℕ) :
    (along F)^[k] g (z u) = 0 := by
  have hall : AccPt u (𝓟 {t | (along F)^[k] g (z t) = 0}) := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact derivative_accPt
        (fun t => hasDerivAt_along (hd _ (hd.iterate_mem hg k)).1 (hz t)) ih
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  exact zero_at_accPt ((hd _ (hd.iterate_mem hg k)).1.continuous.comp hzc) hall

variable {ι : Type} {f : ι → X → ℝ} [IsNoetherianRing A]

/-- Wspólne zera z punktem skupienia wystarczają do niezmienniczości. -/
theorem Differential.zero_of_accPt (hd : Differential F A) (hf : ∀ i, f i ∈ A)
    (hz : ∀ t, HasDerivAt z (F (z t)) t) {u : ℝ}
    (ha : AccPt u (𝓟 {t | ∀ i, f i (z t) = 0})) : ∀ t i, f i (z t) = 0 := by
  obtain ⟨m, p, hp⟩ := finite_subtest F A hd f hf
  refine (hp z hz u).mpr fun j => hd.iterate_zero_of_accPt (hf (p j).1) hz ?_ (p j).2
  exact ha.mono (principal_mono.mpr fun _ ht => ht (p j).1)

/-- Jeśli rodzina nie znika identycznie, w pewnym nakłutym otoczeniu
każdej chwili przynajmniej jedna z obserwabli jest niezerowa. -/
theorem Differential.isolated_zeros (hd : Differential F A) (hf : ∀ i, f i ∈ A)
    (hz : ∀ t, HasDerivAt z (F (z t)) t) (hne : ¬∀ t i, f i (z t) = 0) (u : ℝ) :
    ∀ᶠ t in 𝓝[≠] u, ¬∀ i, f i (z t) = 0 := by
  by_contra h
  exact hne (hd.zero_of_accPt hf hz (u := u) (accPt_iff_frequently_nhdsNE.mpr h))

/-- Na każdym zwartym zbiorze czasów jest wówczas tylko skończenie wiele
wspólnych zer. Bez ograniczenia czasu może ich być nieskończenie wiele. -/
theorem Differential.finite_zero_times (hd : Differential F A) (hf : ∀ i, f i ∈ A)
    (hz : ∀ t, HasDerivAt z (F (z t)) t) (hne : ¬∀ t i, f i (z t) = 0)
    {K : Set ℝ} (hK : IsCompact K) : {t ∈ K | ∀ i, f i (z t) = 0}.Finite := by
  by_contra hinf
  obtain ⟨u, _, hu⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (sep_subset _ _)
  exact hne (hd.zero_of_accPt hf hz (u := u) (hu.mono (principal_mono.mpr fun _ ht => ht.2)))

end SeedCore.V5.JetFinite
