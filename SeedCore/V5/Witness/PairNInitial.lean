import SeedCore.V5.Witness.PairNBridge

/-!
# Niezmienniczość bez narzuconej parametryzacji rozwiązania

Pierwsze twierdzenie przyjmuje dowolną trajektorię L5. Równość z dubletem
zapisanym w zadanej bazie jest założona wyłącznie w chwili zerowej.
Drugie twierdzenie wymaga już tylko danych na jednym przekroju i zwraca
oba przebiegi wraz z jednoznacznością w całej przestrzeni stanów.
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
open SeedCore.V5 SeedCore.V5.B1Restrict
open SeedCore.V5.B1YM (Couplings Phase Physical number Gauge gauge)
open SeedCore.V5.B1Bridge (axisState axisPath axis_physical G)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q lam v : ℝ}
variable {X Y : DiracField n} {B F : LinkArray n}

theorem split_of_raw_initial (hu : normSq u = 1) (hv : lam = 0 ∨ v ^ 2 = 1)
    {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}
    (h : embeddedJRMaxwell u 0 0 0 q Ψ A E)
    (hi : Ψ 0 = join u X Y) (hs : Split X Y) :
    ∃ P D : ℝ → DiracField n, P 0 = X ∧ D 0 = Y ∧ Ψ = paired u P D ∧
      ∀ t, Split (P t) (D t) ∧ currentAligned u 0 (embed u q (A t)) (Ψ t) ∧
        densityAligned u (Ψ t) ∧ scalarBalanced u lam v 0 (Ψ t) := by
  let P := fun t => ((fieldEquiv hu).symm (Ψ t)).1
  let D := fun t => ((fieldEquiv hu).symm (Ψ t)).2
  have he : Ψ = paired u P D := funext fun t => ((fieldEquiv hu).apply_symm_apply (Ψ t)).symm
  have hz : join u (P 0) (D 0) = join u X Y := (congrFun he.symm 0).trans hi
  obtain ⟨hp,hd⟩ := (join_inj hu).mp hz
  have hs₀ : Split (P 0) (D 0) := by rwa [hp,hd]
  refine ⟨P,D,hp,hd,he,?_⟩
  rw [he] at h ⊢
  exact fun t => ⟨split_preserved hu h hs₀ t, aligned_of_initial hu hv h hs₀ t⟩

theorem cap_initial_sector (hu : normSq u = 1) (hq : q ≠ 0) (hl : 0 ≤ lam)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : Split X Y)
    (hg : jrGauss u q 0 (join u X Y,B,F) = 0)
    (hc : capSmall u 0 0 0 q (join u X Y,B,F)) :
    ∃ (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      P 0 = X ∧ D 0 = Y ∧ A 0 = B ∧ E 0 = F ∧
      embeddedJRMaxwell u 0 0 0 q (paired u P D) A E ∧
      (∀ t, Split (P t) (D t) ∧ openBranch (2*q) (A t) ∧
        jrGauss u q 0 (paired u P D t, A t, E t) = 0 ∧
        (∀ x, G q (axisPath u q (paired u P D) A E t) x = 0) ∧
        currentAligned u 0 (embed u q (A t)) (paired u P D t) ∧
        densityAligned u (paired u P D t) ∧ scalarBalanced u lam v 0 (paired u P D t)) ∧
      (∀ s : ℝ → JRState n, s 0 = (join u X Y,B,F) →
        embeddedJRMaxwell u 0 0 0 q (fun t => (s t).1) (fun t => (s t).2.1)
          (fun t => (s t).2.2) → s = fun t => (paired u P D t, A t, E t)) ∧
      ∀ z : ℝ → Phase n, (z 0 = axisState u q (join u X Y) B F ∧
        B1General.motion (params lam v hl) (capEnergy q) q z) ↔
        z = axisPath u q (paired u P D) A E := by
  obtain ⟨s,⟨hi,hd,hg',_⟩,_⟩ := embeddedJRMaxwell_Cauchy hu 0 0 0 q 0 _ hg
  have hi₀ : (s 0).1 = join u X Y := congrArg Prod.fst hi
  have ha : (s 0).2.1 = B := congrArg (fun w : JRState n => w.2.1) hi
  have he : (s 0).2.2 = F := congrArg (fun w : JRState n => w.2.2) hi
  let A := fun t => (s t).2.1
  let E := fun t => (s t).2.2
  obtain ⟨P,D,hp,hD,hψ,ha'⟩ := split_of_raw_initial hu hv hd hi₀ hs
  have h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E := by rw [← hψ]; exact hd
  have hz : Split (P 0) (D 0) := (ha' 0).1
  have hs' (t) : (paired u P D t, A t, E t) = s t := Prod.ext (congrFun hψ.symm t) rfl
  have hgc (t) : jrGauss u q 0 (paired u P D t, A t, E t) = 0 := by rw [hs']; exact hg' t
  obtain ⟨hb,hm⟩ := cap_exact_of_initial hu hq hl hv h hz (by rw [hs',hi]; exact hc)
  refine ⟨P,D,A,E,hp,hD,ha,he,h,fun t => ⟨(ha' t).1,hb t,hgc t,
    matrix_gauss hu h hz (hgc 0) t,aligned_of_initial hu hv h hz t⟩,?_,?_⟩
  · intro y hy hy'
    exact (embeddedJRMaxwell_global hu 0 0 0 q (join u X Y,B,F)).unique
      ⟨hy,hy'⟩ ⟨(hs' 0).trans hi,h⟩
  · intro z
    have hm' := hm z
    have h₀ : paired u P D 0 = join u X Y := by rw [paired,hp,hD]
    rw [h₀,show A 0 = B from ha,show E 0 = F from he] at hm'
    exact hm'

end SeedCore.V5.PairN
