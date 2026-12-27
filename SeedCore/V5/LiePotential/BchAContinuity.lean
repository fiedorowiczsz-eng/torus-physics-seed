import SeedCore.V5.LiePotential.BchARecords
import SeedCore.V5.YangMills.B1RestrictCompact

/-!
# Łączna ciągłość działań na osi

Dla potencjałów rzeczywistych parametry są rzeczywiste. Dla par
(łącza, strumień) wraz z materią i pędami parametry należą do U(1).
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

namespace Axis

open SeedCore.V5.B1Restrict (embed_continuous hopf_continuous)
variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

section Component

variable {D : Type*} [TopologicalSpace D] {G : D → Gauge n}

theorem continuous_higgs (hg : ∀ x, Continuous (fun z => (G z).val x))
    {Φ : D → Scalar n} (hΦ : Continuous Φ) :
    Continuous (fun z => moveHiggs (G z) (Φ z)) := by
  refine continuous_pi fun x => ?_
  apply Continuous.subtype_mk
  have hp := continuous_subtypeVal.comp ((continuous_apply x).comp hΦ)
  exact ((hg x).matrix_mul hp).matrix_mul (hg x).matrix_conjTranspose

theorem continuous_spin (hg : ∀ x, Continuous (fun z => (G z).val x))
    {Ψ : D → DoubletField n} (hΨ : Continuous Ψ) :
    Continuous (fun z => moveSpin (G z) (Ψ z)) := by
  refine continuous_pi fun x => ?_
  exact (isoTensor.continuous.comp (hg x)).clm_apply ((continuous_apply x).comp hΨ)

end Component

variable [∀ i, NeZero (n i)]

theorem act_continuous (hu : normSq u = 1) (q : ℝ) :
    Continuous (fun z : (Sites n → ℝ) × State n => act hu q z.1 z.2) := by
  let G := fun z : (Sites n → ℝ) × State n => axialGauge hu q z.1
  have hg (x : Sites n) : Continuous (fun z => (G z).val x) :=
    (hopf_continuous u).comp (continuous_const.mul
      ((continuous_apply x).comp continuous_fst)).neg
  have ht : Continuous (fun z : (Sites n → ℝ) × State n => gaugeLinks z.1 z.2.1.1) := by
    refine continuous_pi fun i => continuous_pi fun x => ?_
    have ha : Continuous (fun z : (Sites n → ℝ) × State n => z.2.1.1 i x) := by fun_prop
    have hh (y : Sites n) : Continuous (fun z : (Sites n → ℝ) × State n => z.1 y) := by fun_prop
    exact ha.add ((hh (after i x)).sub (hh x))
  exact (ht.prodMk (continuous_higgs hg continuous_snd.fst.snd)).prodMk
    ((continuous_spin hg continuous_snd.snd.fst).prodMk
      (continuous_snd.snd.snd.fst.prodMk (continuous_higgs hg continuous_snd.snd.snd.snd)))

theorem observed_continuous (hu : normSq u = 1) (q : ℝ) :
    Continuous (observed (n := n) u q) := by
  have he : Continuous (recordAxis (n := n) u q) := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ ?_
    · simp only [project_axis hu]
      exact embed_continuous u q
    · refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun x => ?_
      have hc (a : Fin 3) (y : Sites n) : Continuous (fun A : LinkArray n => A a y) :=
        (continuous_apply y).comp (continuous_apply a)
      exact (((hc i x).add (hc j (after i x))).sub (hc i (after j x))).sub (hc j x)
  exact ((he.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd

section Families

variable {D : Type*} [TopologicalSpace D] {g : D → Sites n → Circle} {p : D → Records n u q}

omit [∀ i, NeZero (n i)] in
theorem frame_continuous (hu : normSq u = 1) (hg : Continuous g) (x : Sites n) :
    Continuous (fun z => (circleGauge hu (g z)).val x) :=
  (embedCircle_closed hu).continuous.comp ((continuous_apply x).comp hg)

theorem data_family (hu : normSq u = 1) (hq : q ≠ 0) {d : D → AxisData n u q}
    (hg : Continuous g) (hd : Continuous d) :
    Continuous (fun z => turnData hu hq (g z) (d z)) := by
  have he := (turnData_continuous (n := n) hu hq).comp (hg.prodMk hd)
  exact he

theorem turn_config_continuous (hu : normSq u = 1) (hq : q ≠ 0)
    (hg : Continuous g) (hp : Continuous p) :
    Continuous (fun z => (turn hu hq (g z) (p z)).1) := by
  simp only [turn]
  refine Continuous.prodMk ?_ ?_
  · exact data_family hu hq hg (d := fun z => (p z).1.1) hp.fst.fst
  · exact continuous_higgs (frame_continuous hu hg) hp.fst.snd

theorem turn_rest_continuous (hu : normSq u = 1) (hq : q ≠ 0)
    (hg : Continuous g) (hp : Continuous p) :
    Continuous (fun z => (turn hu hq (g z) (p z)).2) := by
  simp only [turn]
  refine Continuous.prodMk ?_ (Continuous.prodMk hp.snd.snd.fst ?_)
  · exact continuous_spin (frame_continuous hu hg) hp.snd.fst
  · exact continuous_higgs (frame_continuous hu hg) hp.snd.snd.snd

/-- Łączna ciągłość w równoważnej postaci po prekompozycji
z dowolną parą ciągłych rodzin, także z obiema projekcjami. -/
theorem turn_continuous (hu : normSq u = 1) (hq : q ≠ 0)
    (hg : Continuous g) (hp : Continuous p) :
    Continuous (fun z => turn hu hq (g z) (p z)) :=
  (turn_config_continuous hu hq hg hp).prodMk (turn_rest_continuous hu hq hg hp)

end Families

end Axis

end SeedCore.V5.BchA
