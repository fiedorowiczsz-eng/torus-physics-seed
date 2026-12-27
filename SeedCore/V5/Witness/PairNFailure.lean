import SeedCore.V5.Witness.PairNBridge
import SeedCore.V5.Witness.PairNHuge

/-!
# Niezgodność energii, siły i całych dróg

Dla danych o ujemnym kosinusie plakietki przeszkoda dotyczy każdej
rzeczywistej reprezentacji tych samych łączy, niezależnie od doboru
początkowej materii. Porównujemy także pełne trajektorie rozwiązań
istniejących z tymi danymi w obu modelach zwartych.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q M : ℝ} {k : ℕ}

structure Mismatch (u : SeedPair) (q : ℝ) (B : LinkArray n) : Prop where
  notHalf : ¬halfBranch q B
  notFlat : flux B ≠ 0
  wilsonForce : wilsonMagnetic q B ≠ magnetic B
  capForce : capMagnetic q B ≠ magnetic B
  wilsonValue : wilsonEnergy q (embed u q B) ≠ emEnergy B 0
  capValue : capEnergy q (embed u q B) ≠ emEnergy B 0

theorem mismatch (hu : normSq u = 1) (hq : q ≠ 0) {B : LinkArray n}
    (hb : ¬halfBranch q B) : Mismatch u q B := by
  have hf : flux B ≠ 0 := by
    intro he
    apply hb
    intro i j x
    rw [he, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, mul_zero, abs_zero]
    positivity
  exact ⟨hb,hf,mt (wilsonMagnetic_eq_iff hq B).mp hf,mt (capMagnetic_iff hq B).mp hb,
    mt (wilsonEnergy_eq_iff hu hq B).mp hf,mt (capEnergy_iff hu hq B).mp hb⟩

theorem Huge.mismatch (hu : normSq u = 1) (hq : q ≠ 0) {B : LinkArray n}
    (h : Huge q M B) : Mismatch u q B := by
  apply PairN.mismatch hu hq
  intro hh
  have hθ := (le_max_right M (2 * Real.pi)).trans_lt h.1
  linarith [hh 2 0 0, Real.pi_pos]

theorem wound_mismatch (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    {B : LinkArray n} (he : embed u q B = embed u q (wound q k)) : Mismatch u q B :=
  mismatch hu hq (wound_no_representative hu hq hn k he)

/-- Zakaz równoczesnej dynamiki Wilsona i L5 dla płaskiego startu obejmuje
wszystkie podniesienia tych samych łączy, dowolne E₀ i dowolne sprzężenia. -/
theorem flat_no_lift (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (c : Couplings) {Ψ : ℝ → DoubletField n} {B F : ℝ → LinkArray n}
    (hi : Ψ 0 = join u layerP layerD) (he : embed u q (B 0) = embed u q 0)
    (h : embeddedJRMaxwell u c.m c.r c.gY q Ψ B F) :
    ¬B1Bridge.motion c q (axisPath u q Ψ B F) := by
  intro hw
  have hf := ((B1Bridge.simultaneous (c := c) hu hq h).mp hw).1
  have hj := ((zero_flux_trajectory_iff (A := B) (E := F)
    (J := fun t => jrChargeCurrent u c.r q (embed u q (B t)) (Ψ t))
    h.2.1 h.2.2).mp hf).2.2 0
  rw [hi, he] at hj
  have hc := layer_curl_zero hu hn c.r q
  rw [hj] at hc
  exact (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hq) hc.symm

theorem no_lift (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (c : Couplings) {Ψ : ℝ → DoubletField n} {B F : ℝ → LinkArray n}
    (he : embed u q (B 0) = embed u q (wound q k))
    (h : embeddedJRMaxwell u c.m c.r c.gY q Ψ B F) :
    ¬B1Bridge.motion c q (axisPath u q Ψ B F) ∧
    ¬B1General.motion c (capEnergy q) q (axisPath u q Ψ B F) := by
  have hb := wound_mismatch hu hq hn he
  exact ⟨fun hw => hb.notFlat (((B1Bridge.simultaneous (c := c) hu hq h).mp hw).1 0),
    fun hc => hb.notHalf (((cap_lift_iff (lam := c.lam) (v := c.v) hu hq h).mp hc).1 0)⟩

/-- Łącza przy starcie ustalają przeszkodę, więc nawet alternatywna
kandydatka L5 ze zmienioną materią nie daje tego samego pełnego ruchu. -/
theorem compact_paths_not_l5 (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (c : Couplings) {z : ℝ → Phase n} (hi : (z 0).1.1 = embed u q (wound q k))
    (hm : B1Bridge.motion c q z ∨ B1General.motion c (capEnergy q) q z) :
    ¬∃ (Ψ : ℝ → DoubletField n) (B F : ℝ → LinkArray n),
      embeddedJRMaxwell u c.m c.r c.gY q Ψ B F ∧ z = axisPath u q Ψ B F := by
  rintro ⟨Ψ,B,F,h,rfl⟩
  have he : embed u q (B 0) = embed u q (wound q k) := hi
  exact hm.elim (no_lift hu hq hn c he h).1 (no_lift hu hq hn c he h).2

def OtherPath (u : SeedPair) (q : ℝ) (c : Couplings) (k : ℕ)
    (motion : (ℝ → Phase n) → Prop) (z : ℝ → Phase n) : Prop :=
  z 0 = axisState u q (join u layerP layerD) (wound q k) 0 ∧ motion z ∧
    (∀ t x, G q (z t) x = 0) ∧
    (∀ t, number (z t).1.2.2 = 2 * layerSize n) ∧
    ¬∃ (Ψ : ℝ → DoubletField n) (B F : ℝ → LinkArray n),
      embeddedJRMaxwell u c.m c.r c.gY q Ψ B F ∧ z = axisPath u q Ψ B F

theorem compact_alternatives (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (c : Couplings) (k : ℕ) :
    (∃! z : ℝ → Phase n, OtherPath u q c k (B1Bridge.motion c q) z) ∧
    (∃! z : ℝ → Phase n, OtherPath u q c k (B1General.motion c (capEnergy q) q) z) := by
  let s : Phase n := axisState u q (join u layerP layerD) (wound q k) 0
  have hp : Physical s := axis_physical hu q _ _ _
  have hg : ∀ x, G q s x = 0 := by
    apply (B1Bridge.G_iff (q := q) s hp).mpr
    have hz : axisSite (n := n) u 0 = 0 := by funext x; simp [axisSite]
    have hh := (gauss_axis_iff hu hq 0 (join u layerP layerD) (wound (n := n) q k) 0).mpr
      ⟨start_gauss hu q _,layer_split.density hu⟩
    rw [hz] at hh
    exact hh
  have hnum : number s.1.2.2 = 2 * layerSize n := by
    change ∑ x : Sites n, jrDensity (join u layerP layerD x) = _
    simp only [join,jrDensity_mix hu,Finset.sum_add_distrib,
      (layer_density (n := n) _).1,(layer_density (n := n) _).2,layerSize,two_mul]
  constructor
  · obtain ⟨z,hi,hm,hu',_,hN,hG,_⟩ := B1Bridge.full_charged hq c 0 s hp
    refine ⟨z,⟨hi,hm,fun t x => (hG t x).trans (hg x),fun t => (hN t).trans hnum,
      compact_paths_not_l5 (k := k) hu hq hn c ?_ (Or.inl hm)⟩,
      fun y hy => hu' y hy.1 hy.2.1⟩
    exact congrArg (fun w : Phase n => w.1.1) hi
  · obtain ⟨z,hi,hm,hu',_,hN,hG,_⟩ := B1Cap.global hq c 0 s hp
    refine ⟨z,⟨hi,hm,fun t x => (hG t x).trans (hg x),fun t => (hN t).trans hnum,
      compact_paths_not_l5 (k := k) hu hq hn c ?_ (Or.inr hm)⟩,
      fun y hy => hu' y hy.1 hy.2.1⟩
    exact congrArg (fun w : Phase n => w.1.1) hi

end SeedCore.V5.PairN
