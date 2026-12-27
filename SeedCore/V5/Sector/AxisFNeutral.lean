import SeedCore.V5.Sector.AxisFLift

/-!
# Neutralność i rozdzielenie ładunków

Gauss bez tła ma tylko jedną niezależną składową w ustalonym sektorze.
Równość gęstości w chwili zerowej wystarcza dla E(0) = 0. Późniejsze
lokalne różnice gęstości są dokładnie wyznaczone przez dywergencję E.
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

variable {u : SeedPair} {hu : normSq u = 1} {c : Couplings} {q : ℝ} {W : Links n → ℝ}
variable {s : Phase n} {z : ℝ → Phase n} {A E : LinkArray n} {P D : DiracField n}

theorem read_initial (hu : normSq u = 1)
    (hi : z 0 = axisState u q (join u P D) A E) :
    readP hu z 0 = P ∧ readD hu z 0 = D ∧ readE u z 0 = E := by
  have he := (fieldEquiv (n := n) hu).symm_apply_apply (P,D)
  simp only [readP, readD, readE, hi]
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he, axisField_axisLinks hu E⟩

variable [∀ a, NeZero (n a)]

theorem FullSector.charge_law (h : FullSector hu c W q s z) (hq : q ≠ 0)
    (hg : ∀ x, B1Bridge.G q s x = 0) (t : ℝ) (x : Sites n) :
    divergence (readE u z t) x =
      q * (diracDensity (readD hu z t x) - diracDensity (readP hu z t x)) := by
  obtain ⟨B,hB⟩ := (h.sector 0).fixed.embed (h.solves.group 0) hq
  rw [h.start] at hB
  refine ((h.separated t).initial_gauss hu hq (readA u B z t) (readE u z t)).mp ?_ x
  have he := congrFun (h.reconstruct hB) t
  change z t = axisState _ _ _ _ _ at he
  rw [← he]
  exact h.zero_gauss hg t

/-- Niezerowość obydwu gałęzi w każdej chwili; dane mogą być niejednorodne. -/
theorem FullSector.both (h : FullSector hu c W q (axisState u q (join u P D) A E) z)
    (hq : q ≠ 0) (hp : P ≠ 0) (hd : D ≠ 0) (t : ℝ) :
    readP hu z t ≠ 0 ∧ readD hu z t ≠ 0 := by
  have he := h.zero_iff hq t 0
  obtain ⟨ep, ed, _⟩ := read_initial hu h.start
  rw [ep, ed] at he
  exact ⟨mt he.1.mp hp, mt he.2.mp hd⟩

structure NeutralPair (P D : DiracField n) : Prop extends Separated P D where
  equal : ∀ x, diracDensity (P x) = diracDensity (D x)
  nonzeroP : P ≠ 0
  nonzeroD : D ≠ 0

theorem NeutralPair.gauss (hp : NeutralPair P D) (hu : normSq u = 1) (hq : q ≠ 0)
    (A : LinkArray n) : ∀ x, B1Bridge.G q (axisState u q (join u P D) A 0) x = 0 := by
  apply (hp.toSeparated.initial_gauss hu hq A 0).mpr
  intro x
  simp [hp.equal, divergence, diff]

structure NeutralMotion (hu : normSq u = 1) (c : Couplings) (W : Links n → ℝ) (q : ℝ)
    (P D : DiracField n) (A : LinkArray n) (z : ℝ → Phase n) : Prop
    extends FullSector hu c W q (axisState u q (join u P D) A 0) z where
  pair : NeutralPair P D
  nonzero : ∀ t, readP hu z t ≠ 0 ∧ readD hu z t ≠ 0
  equal_total : ∀ t, (∑ x, diracDensity (readP hu z t x)) = ∑ x, diracDensity (readD hu z t x)
  no_background : ∀ t x, B1Bridge.G q (z t) x = 0
  divergence_eq : ∀ t x, divergence (readE u z t) x =
    q * (diracDensity (readD hu z t x) - diracDensity (readP hu z t x))

theorem neutral_initial (hu : normSq u = 1) (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hp : NeutralPair P D) (A : LinkArray n) :
    ∃ z, NeutralMotion hu c W q P D A z := by
  obtain ⟨z,h⟩ := axis_initial hu hW hg hq hc hv hp.toSeparated A 0
  have hi := hp.gauss hu hq A
  refine ⟨z,h,hp,h.both hq hp.nonzeroP hp.nonzeroD,?_,h.zero_gauss hi,h.charge_law hq hi⟩
  intro t
  obtain ⟨ep, ed, _⟩ := read_initial hu h.start
  obtain ⟨hnp,hnd⟩ := h.norms hq t 0
  rw [hnp,hnd,ep,ed]
  exact Finset.sum_congr rfl fun x _ => hp.equal x


end SeedCore.V5.AxisF
