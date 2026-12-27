import SeedCore.V5.Witness.PairNChirality
import SeedCore.V5.Witness.PairNLayer

/-!
# Rozwiązanie L5 na całej prostej

Przepływ dwugatunkowy v4 dostarcza czterech szukanych funkcji także
w przypadku A₀ o dowolnie wielkiej energii. W drugą stronę jednoznaczność
jest badana bez z góry wybranego rozkładu pól na gałęzie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}
variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n} {A₀ : LinkArray n}

theorem solution_of_l5 (hu : normSq u = 1)
    (hp : P 0 = layerP) (hd : D 0 = layerD) (ha : A 0 = A₀) (he : E 0 = 0)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E) :
    Solution u q A₀ P D A E := by
  have hs : (paired u P D 0, A 0, E 0) = start u A₀ := by
    simp only [paired, hp, hd, ha, he, start]
  have hnorm (t : ℝ) :
      (∑ x, diracDensity (P t x)) = layerSize n ∧
      (∑ x, diracDensity (D t x)) = layerSize n := by
    obtain ⟨hl,hr⟩ := jrBranch_norms hu h.1 t 0
    rw [hl, hr, hp, hd]
    exact ⟨Finset.sum_congr rfl fun x _ => (layer_density x).1,
      Finset.sum_congr rfl fun x _ => (layer_density x).2⟩
  refine ⟨hp,hd,ha,he,h,(embeddedJRMaxwell_iff_twoSpecies hu 0 0 q A E P D).mp h,
    ?_,split_preserved hu h (by rw [hp,hd]; exact layer_split),?_,?_,?_,hnorm,?_,
    mul_pos (by norm_num) layerSize_pos,?_⟩
  · intro s hs₀ hsol
    exact (embeddedJRMaxwell_global hu 0 0 0 q (start u A₀)).unique ⟨hs₀,hsol⟩ ⟨hs,h⟩
  · intro t
    rw [jrGauss_conserved hu h 0 t 0, hs, start_gauss hu]
  · intro t
    rw [jrCharge_conserved hu h.1 t 0]
    simp only [paired, hp, hd, layer_charge hu, Finset.sum_const_zero]
  · intro t
    obtain ⟨hl,hr⟩ := jrBranch_zero_iff hu h.1 t 0
    rw [hp] at hl
    rw [hd] at hr
    exact ⟨mt hl.mp layer_nonzero.1, mt hr.mp layer_nonzero.2⟩
  · intro t
    simp only [jrTotalNorm, paired, join, jrDensity_mix hu, Finset.sum_add_distrib,
      (hnorm t).1, (hnorm t).2, two_mul]
  · intro t
    rw [jrCoupledEnergy_conserved hu h t 0, hs]

theorem solution_exists (hu : normSq u = 1) (q : ℝ) (A₀ : LinkArray n) :
    ∃ (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n), Solution u q A₀ P D A E := by
  obtain ⟨s,⟨hs,hd⟩,_⟩ :=
    twoSpecies_global_well_posed 0 0 q layerD layerP A₀ 0
  refine ⟨fun t => (s t).1.2, fun t => (s t).1.1, fun t => (s t).2.1, fun t => (s t).2.2,
    solution_of_l5 hu ?_ ?_ ?_ ?_ ?_⟩
  · simp only [hs]
  · simp only [hs]
  · simp only [hs]
  · simp only [hs]
  · exact (embeddedJRMaxwell_iff_twoSpecies hu 0 0 q _ _ _ _).mpr hd

theorem Solution.two_gauss (hu : normSq u = 1)
    (h : Solution u q A₀ P D A E) (t : ℝ) : twoSpeciesGauss q (D t) (P t) (E t) = 0 := by
  funext x
  simpa only [twoSpeciesGauss, jrGauss, paired, join, jrChargeDensity_mix hu,
    Pi.zero_apply, mul_zero, sub_zero] using congrFun (h.gauss t) x

theorem Solution.unique_fields (hu : normSq u = 1) (h : Solution u q A₀ P D A E)
    {P' D' : ℝ → DiracField n} {A' E' : ℝ → LinkArray n}
    (h' : Solution u q A₀ P' D' A' E') : P' = P ∧ D' = D ∧ A' = A ∧ E' = E := by
  have hs : (paired u P' D' 0, A' 0, E' 0) = start u A₀ := by
    simp only [paired, h'.initP, h'.initD, h'.initA, h'.initE, start]
  have he := h.unique (fun t => (paired u P' D' t, A' t, E' t)) hs h'.l5
  have eq (t : ℝ) := congrFun he t
  simp only [paired, Prod.mk.injEq, join_inj hu] at eq
  exact ⟨funext fun t => (eq t).1.1, funext fun t => (eq t).1.2,
    funext fun t => (eq t).2.1, funext fun t => (eq t).2.2⟩

end SeedCore.V5.PairN
