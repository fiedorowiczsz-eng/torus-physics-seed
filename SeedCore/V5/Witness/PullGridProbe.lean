import SeedCore.V5.Witness.PullGridLaunch
import SeedCore.V5.YangMills.B1RestrictSources
import SeedCore.V5.YangMills.B1RestrictForces
import SeedCore.V5.YangMills.B1RestrictHiggs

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
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.PullGrid

open SeedCore.V5.Slab SeedCore.V5.LightU

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

open SeedCore.V5.B1Restrict (currentAligned densityAligned scalarBalanced transverse
  transverse_alg transverse_axis pole_matrix)

namespace Cover

variable {l : Fin 3 → ℕ} [∀ a, NeZero (l a)] (p : Cover n l)

/-- These predicates commute with pullback. They are not inserted in the
equations of motion. In particular cancellation of a sum of two currents
does not by itself imply either individual alignment. -/
theorem densityAligned_iff (u : SeedPair) (X : DoubletField l) :
    densityAligned u (p.node X) ↔ densityAligned u X := by
  simp only [densityAligned, node, p.onto.forall]

theorem currentAligned_iff (u : SeedPair) (r : ℝ) (U : Links l) (X : DoubletField l) :
    currentAligned u r (p.edge U) (p.node X) ↔ currentAligned u r U X := by
  simp only [currentAligned, p.jrCurrent_site, p.onto.forall]

theorem scalarBalanced_iff (u : SeedPair) (lam v gY : ℝ) (X : DoubletField l) :
    scalarBalanced u lam v gY (p.node X) ↔ scalarBalanced u lam v gY X := by
  simp only [scalarBalanced, SeedCore.V5.B1Restrict.scalarResidual, node, p.onto.forall]

end Cover

def sigmaY : Color := ⟨!![0, -Complex.I; Complex.I, 0], by
  constructor
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · simp [Matrix.trace_fin_two]⟩

def probe (a : Fin 3) : Color :=
  if a = 0 then sigmaY else ⟨transverse, transverse_alg⟩

theorem probe_axis (a : Fin 3) : SeedCore.V5.B1Restrict.axis pole (probe a).val = 0 := by
  by_cases ha : a = 0
  · rw [probe, ite_eq_left ha]
    simp [SeedCore.V5.B1Restrict.axis, SeedCore.V5.B1Restrict.colourPair,
      pole_matrix, sigmaY, diag₂, Matrix.trace_fin_two]
  · rw [probe, ite_eq_right ha]
    exact transverse_axis

/-- Symplectic cross term of the two Weyl amplitudes, between two sites. -/
def skew (v w : SeedPair) : ℝ :=
  2 * (star v.1 * w.2 - star v.2 * w.1).im

theorem probe_bond (r : ℝ) {a : Fin 3} (ha : a ≠ 2) (v w : SeedPair) :
    (Complex.I * jrBond r a ((probe a).val * ((1 : ℂ) • (1 : Mat2))) (both v) (both w)).re =
      skew v w := by
  rw [colour_bond]
  fin_cases a
  · simp [probe, sigmaY, mixedCoeff, diracInner, pairInner, hop, plus, minus,
      pauli, linearStep, skew, Complex.mul_re, Complex.mul_im]
    ring
  · simp [probe, transverse, mixedCoeff, diracInner, pairInner, hop, plus, minus,
      pauli, linearStep, skew, Complex.mul_re, Complex.mul_im]
    ring
  · exact (ha rfl).elim

def component (c : Couplings) (b : Mode) (q : ℝ) (i : Fin 2) (s : Duo n)
    (a : Fin 3) (x : Sites n) (K : Color) : ℝ :=
  jrCurrent K.val c.r (linksAt (duo c b q) s.1 i) (s.1.2.2 i) a x

def Aligned (c : Couplings) (b : Mode) (q : ℝ) (i : Fin 2) (s : Duo n) : Prop :=
  currentAligned pole c.r (linksAt (duo c b q) s.1 i) (s.1.2.2 i)

theorem Aligned.probe_zero {c : Couplings} {b : Mode} {q : ℝ} {i : Fin 2} {s : Duo n}
    (h : Aligned c b q i s) (a : Fin 3) :
    component c b q i s a 0 (probe a) = 0 := by
  have he := h a 0 (probe a).val (probe a).property
  rw [probe_axis, zero_mul] at he
  exact he

theorem component_cancel {c : Couplings} {b : Mode} {q : ℝ} {s : Duo n}
    (h : singletCurrent c b q s) (a : Fin 3) (x : Sites n) (K : Color) :
    component c b q 0 s a x K + component c b q 1 s a x K = 0 := by
  have he := h a x K
  rw [Fin.sum_univ_two] at he
  exact he

theorem component_slab (p : Cover n twoSites) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Variables) (a : Fin 3) (x : Sites n) (K : Color) :
    component c b q 0 (p.slab w) a x K =
      jrCurrent K.val c.r (parallelLink (-q) (fun _ _ => 1) (sheet w.2.1))
        (colours w.1) a (p.site x) := by
  simp only [component, Cover.slab, Cover.world, p.linksAt_edge]
  simp only [Cover.config, p.jrCurrent_site, (phases c b q w).1]
  rfl

theorem probe_slab (h : Even (n 0)) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Variables) {a : Fin 3} (ha : a ≠ 2) :
    component c b q 0 ((parity h).slab w) a 0 (probe a) =
      skew (w.1 0) (w.1 (after a 0)) := by
  rw [component_slab, parity_zero, jrCurrent_eval, parallelLink, trivial_link _ _ ha, star_one]
  exact probe_bond c.r ha _ _

/-- A pure left Weyl input has zero colour current in both flavours.
This includes the initial data for every kick, even if v is nonzero. -/
theorem polar_colour (p : Cover n twoSites) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Variables) (hw : ∀ y, (w.1 y).2 = 0)
    (i : Fin 2) (a : Fin 3) (x : Sites n) (K : Color) :
    component c b q i (p.slab w) a x K = 0 := by
  have he : component c b q 0 (p.slab w) a x K = 0 := by
    rw [component_slab, jrCurrent_eval, parallelLink, colours, colours, colour_bond]
    fin_cases a <;> simp [mixedCoeff, diracInner, pairInner, hop, plus, minus, hw,
      pauli, linearStep]
  have hc := component_cancel (p.cancel_slab c b q w) a x K
  rw [he, zero_add] at hc
  fin_cases i
  · exact he
  · exact hc

theorem initial_colour (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    (i : Fin 2) (a : Fin 3) (x : Sites n) (K : Color) :
    component c b q i (start h v) a x K = 0 :=
  polar_colour (parity h) c b q (kick v) (fun _ => rfl) i a x K

theorem Aligned.of_zero {c : Couplings} {b : Mode} {q : ℝ} {i : Fin 2} {s : Duo n}
    (hz : ∀ a x K, component c b q i s a x K = 0) : Aligned c b q i s := by
  intro a x K hK
  exact (hz a x ⟨K,hK⟩).trans
    ((mul_zero _).symm.trans (congrArg (fun y : ℝ => SeedCore.V5.B1Restrict.axis pole K * y)
      (hz a x (fromSeed pole)).symm))

theorem aligned_start (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ) (i : Fin 2) :
    Aligned c b q i (start h v) := Aligned.of_zero (initial_colour h c b q v i)

end SeedCore.V5.PullGrid
