import SeedCore.V5.Sector.RadialU

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! Exact tests for a static radial profile. The profile of unit radius is
kept separate from the vacuum condition so that a nonzero Yukawa force
can also balance a nonzero derivative of the potential. -/

variable {n : Fin 3 → ℕ}

/-- The residual at unit radius, with the convention that π̇ is its negative. -/
def Balance (c : Couplings) (b : Mode) (P D : ℝ → DiracField n) : Prop :=
  ∀ t x, slope c 1 + source c b (P t x) (D t x) = 0

theorem balance_vacuum_iff {c : Couplings} (hv : vacuum c) (b : Mode)
    (P D : ℝ → DiracField n) :
    Balance c b P D ↔ c.gY = 0 ∨ ∀ t x, moment b (P t x) = moment b (D t x) := by
  simp only [Balance, (slope_one_iff c).mpr hv, zero_add, source, mul_eq_zero, sub_eq_zero]
  by_cases hg : c.gY = 0 <;> simp [hg]

variable [∀ a, NeZero (n a)]
variable (c : Couplings) (b : Mode) (q : ℝ) (P D : ℝ → DiracField n)
  (A E : ℝ → LinkArray n)

theorem local_static_iff (ψ : Sites n → ℝ) :
    LocalSystem (quartet c b q)
      (fun t => lock (P t) (D t) (A t) (E t) ψ 0) ↔
    DWMaxwell c b q P D A E (fun _ => ψ) ∧
      ∀ t x, source c b (P t x) (D t x) = lap ψ x - slope c (ψ x) := by
  rw [local_lock_iff c b q P D A E (fun _ => ψ) (fun _ => 0), RadialSystem]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h t x
    have hz := (h.2 t x).unique (hasDerivAt_const t (0 : ℝ))
    exact (sub_eq_zero.mp hz).symm
  · intro h
    refine ⟨fun t x => hasDerivAt_const t (ψ x), ?_⟩
    intro t x
    rw [kg, h, sub_self]
    exact hasDerivAt_const _ _

theorem local_frozen_iff :
    LocalSystem (quartet c b q) (fun t => frozen (P t) (D t) (A t) (E t)) ↔
      DWMaxwell c b q P D A E 1 ∧ Balance c b P D := by
  change LocalSystem (quartet c b q) (fun t => lock (P t) (D t) (A t) (E t) 1 0) ↔ _
  rw [local_static_iff]
  refine and_congr_right fun _ => forall_congr' fun t => forall_congr' fun x => ?_
  change source c b (P t x) (D t x) = lap (fun _ => 1) x - slope c 1 ↔
    slope c 1 + source c b (P t x) (D t x) = 0
  rw [lap_const, zero_sub, eq_neg_iff_add_eq_zero, add_comm]

theorem local_frozen_vacuum_iff (hv : vacuum c) :
    LocalSystem (quartet c b q) (fun t => frozen (P t) (D t) (A t) (E t)) ↔
      DWMaxwell c b q P D A E 1 ∧
        (c.gY = 0 ∨ ∀ t x, moment b (P t x) = moment b (D t x)) := by
  rw [local_frozen_iff, balance_vacuum_iff hv]

theorem dw_chiral_iff {u : SeedPair} (hu : normSq u = 1) :
    DWMaxwell c .chiral q P D A E 1 ↔
      embeddedJRMaxwell u c.m c.r c.gY q (fun t => join u (P t) (D t)) A E := by
  rw [embeddedJRMaxwell, jrEvolution_iff hu]
  simp only [DWMaxwell, radialDW_chiral, Pi.one_apply, mul_one, SpinDeriv.iff_vector,
    jrCharge_twoSpecies hu, Pi.smul_apply, smul_eq_mul, and_assoc]

theorem local_chiral_iff {u : SeedPair} (hu : normSq u = 1) :
    LocalSystem (quartet c .chiral q) (fun t => frozen (P t) (D t) (A t) (E t)) ↔
      embeddedJRMaxwell u c.m c.r c.gY q (fun t => join u (P t) (D t)) A E ∧
        Balance c .chiral P D := by
  rw [local_frozen_iff, dw_chiral_iff c q P D A E hu]

/-- Scalar Yukawa gives two *different* real masses and the same Maxwell current. -/
theorem dw_scalar_iff :
    DWMaxwell c .scalar q P D A E 1 ↔
    (∀ t x, HasDerivAt (fun s => P s x)
      ((-Complex.I) • diracWilsonH (c.m + c.gY) c.r (-q) (A t) (P t) x) t) ∧
    (∀ t x, HasDerivAt (fun s => D s x)
      ((-Complex.I) • diracWilsonH (c.m - c.gY) c.r q (A t) (D t) x) t) ∧
    (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
    (∀ t a x, HasDerivAt (fun s => E s a x)
      (magnetic (A t) a x - q * twoSpeciesCurrent c.r q (A t) (D t) (P t) a x) t) := by
  simp only [DWMaxwell, radialDW_scalar, Pi.one_apply, mul_one, sub_eq_add_neg]

theorem dw_zeroY_iff (hg : c.gY = 0) (φ : ℝ → Sites n → ℝ) :
    DWMaxwell c b q P D A E φ ↔ DiracMaxwellTwoSpecies c.m c.r q D P A E := by
  rw [← embeddedJRMaxwell_iff_twoSpecies pole_unit, ← hg,
    ← dw_chiral_iff c q P D A E pole_unit]
  simp only [DWMaxwell, hg, neg_zero, radialDW_zero]

theorem local_zeroY_iff (hg : c.gY = 0) :
    LocalSystem (quartet c b q) (fun t => frozen (P t) (D t) (A t) (E t)) ↔
      DiracMaxwellTwoSpecies c.m c.r q D P A E ∧ vacuum c := by
  rw [local_frozen_iff, dw_zeroY_iff c b q P D A E hg, ← slope_one_iff]
  refine and_congr_right fun _ => ?_
  simp only [Balance, source, hg, zero_mul, add_zero]
  exact ⟨fun h => h 0 0, fun h _ _ => h⟩

theorem local_twoSpecies_iff (hg : c.gY = 0) (hv : vacuum c) :
    LocalSystem (quartet c b q) (fun t => frozen (P t) (D t) (A t) (E t)) ↔
      DiracMaxwellTwoSpecies c.m c.r q D P A E := by
  rw [local_zeroY_iff c b q P D A E hg, and_iff_left hv]

theorem local_embedded_iff {u : SeedPair} (hu : normSq u = 1)
    (hg : c.gY = 0) (hv : vacuum c) :
    LocalSystem (quartet c b q) (fun t => frozen (P t) (D t) (A t) (E t)) ↔
      embeddedJRMaxwell u c.m c.r 0 q (fun t => join u (P t) (D t)) A E := by
  rw [local_twoSpecies_iff c b q P D A E hg hv, embeddedJRMaxwell_iff_twoSpecies hu]

end SeedCore.V5.RadialU
