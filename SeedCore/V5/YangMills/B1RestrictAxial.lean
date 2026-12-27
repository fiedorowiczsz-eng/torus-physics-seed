import SeedCore.V5.YangMills.B1RestrictColour
import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Niezanikające sprzężenie chiralne w dynamice osiowej

Skok Wilsona antykomutuje z operatorem chiralnym. Dla dwóch spinorów
z tej samej dodatniej podprzestrzeni własnej osiowy oraz wszystkie
poprzeczne prądy znikają na dowolnym tle U. W przypadku stałych pól
przestrzennych i zerowej masy dostajemy dokładne mody czasowe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem hop_axial (r s : ℝ) (a : Fin 3) (D : DiracSpinor) :
    axial (hop r s a D) = -hop r s a (axial D) := by
  apply Prod.ext <;> simp only [axial, hop, Prod.fst_neg, Prod.snd_neg, pauli_smul] <;> module

theorem opposite_axial_inner {P D : DiracSpinor} (hP : axial P = P) (hD : axial D = -D) :
    diracInner P D = 0 := by
  have hp : Complex.I • P.1 = P.2 := congrArg Prod.snd hP
  have hd : Complex.I • D.1 = -D.2 := congrArg Prod.snd hD
  have hd' : D.2 = (-Complex.I) • D.1 := by rw [neg_smul, hd, neg_neg]
  rw [diracInner, ← hp, hd', pairInner_smul_left, pairInner_smul_right,
    Complex.star_def, Complex.conj_I, ← mul_assoc, neg_mul_neg, Complex.I_mul_I,
    neg_one_mul, add_neg_cancel]

theorem axial_bond_zero {X Y : IsoSpinor} (hx : onSpin axial X = X)
    (hy : onSpin axial Y = Y) (r : ℝ) (a : Fin 3) (M : Mat2) :
    jrBond r a M X Y = 0 := by
  have hm := (onSpin_comm axial_linear M Y).trans (congrArg (isoActSpinor M) hy)
  rw [jrBond, ← onSpin_comm (hop_linear _ _ _), jrInner]
  refine Finset.sum_eq_zero fun i _ => opposite_axial_inner (congrFun hx i) ?_
  change axial (hop r 1 a (isoActSpinor M Y i)) = -hop r 1 a (isoActSpinor M Y i)
  rw [hop_axial, show axial (isoActSpinor M Y i) = _ from congrFun hm i]

def axialMode (ω : ℝ) (p : SeedPair) (t : ℝ) : DiracSpinor :=
  rot (ω * t) • (p, Complex.I • p)

theorem axialMode_fixed (ω : ℝ) (p : SeedPair) (t : ℝ) :
    axial (axialMode ω p t) = axialMode ω p t := by
  have h : axial (p, Complex.I • p) = (p, Complex.I • p) := by
    simp [axial, smul_smul, Complex.I_mul_I]
  simpa only [axialMode, zero_smul, add_zero, h] using
    axial_linear (rot (ω * t)) 0 (p, Complex.I • p) 0

theorem axialMode_density (ω : ℝ) (p : SeedPair) (t : ℝ) :
    diracDensity (axialMode ω p t) = 2 * normSq p := by
  simp only [axialMode, diracDensity, Prod.smul_fst, Prod.smul_snd, normSq_rot_smul]
  simp [normSq, two_mul]

theorem axialMode_rate (ω : ℝ) (p : SeedPair) (t : ℝ) :
    HasDerivAt (axialMode ω p) ((-Complex.I) • (((-ω : ℝ) : ℂ) • axialMode ω p t)) t := by
  have hd := ((hasDerivAt_rot (ω * t)).scomp t
    ((hasDerivAt_id' t).const_mul ω)).smul_const (p, Complex.I • p)
  refine hd.congr_deriv ?_
  simp only [Complex.real_smul, axialMode, Complex.ofReal_neg, smul_smul, mul_one]
  congr 1
  ring

def axialFamily (u : SeedPair) (gY : ℝ) (p d : SeedPair) (t : ℝ) : DoubletField n :=
  join u (fun _ => axialMode (-gY) p t) (fun _ => axialMode gY d t)

theorem axialFamily_fixed (u : SeedPair) (gY : ℝ) (p d : SeedPair) (t : ℝ) (x : Sites n) :
    onSpin axial (axialFamily u gY p d t x) = axialFamily u gY p d t x := by
  rw [axialFamily, join, onSpin_mix axial_linear, axialMode_fixed, axialMode_fixed]

variable [∀ a, NeZero (n a)]

theorem axial_current_zero {P : DoubletField n} (hP : ∀ x, onSpin axial (P x) = P x)
    (K : Mat2) (r : ℝ) (U : NonAbelianLinks n 2) : jrCurrent K r U P = 0 := by
  funext a x
  rw [jrCurrent_eval, axial_bond_zero (hP x) (hP _), mul_zero, Complex.zero_re]
  rfl

theorem massless_constant (r q : ℝ) (X : DiracSpinor) (x : Sites n) :
    diracWilsonH 0 r q 0 (fun _ => X) x = 0 := by
  have hk (s : ℝ) (v : SeedPair) : weylKin s q 0 (fun _ => v) x = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hd : covDiff q 0 a (fun _ => v) x = 0 := by simp [covDiff, gridLink_zero]
    have hp : pauli a 0 = 0 := by simpa only [sub_self] using pauli_sub a v v
    rw [hd, hp, smul_zero]
  have hw (v : SeedPair) : wilsonLap q 0 (fun _ => v) x = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [gridLink_zero, star_one, one_smul, two_smul]
    abel
  apply Prod.ext <;> simp [diracWilsonH, massWilsonOp, hk, hw]

theorem axialMode_solution (r q ω : ℝ) (p : SeedPair) (t : ℝ) (x : Sites n) :
    SpinDeriv (axialMode ω p) ((-Complex.I) •
      chiralDW 0 r (-ω) q 0 (fun _ => axialMode ω p t) x) t := by
  rw [chiralDW, massless_constant, zero_add, axialMode_fixed]
  exact SpinDeriv.iff_vector.mpr (axialMode_rate _ _ _)

/-- Rodzina dokładna dla dowolnych p,d i dowolnego parametru Wilsona r.
Równania Gaussa i Higgsa zostaną przetestowane niezależnie. -/
theorem axialFamily_solution (hu : normSq u = 1) (r gY q : ℝ) (p d : SeedPair) :
    embeddedJRMaxwell (n := n) u 0 r gY q (axialFamily u gY p d) 0 0 := by
  refine ⟨?_,?_,?_⟩
  · apply (jrEvolution_iff hu 0 r gY q 0 (fun t _ => axialMode (-gY) p t)
      (fun t _ => axialMode gY d t)).mpr
    constructor
    · intro t x
      simpa only [neg_neg, Pi.zero_apply] using! axialMode_solution r (-q) (-gY) p t x
    · intro t x
      exact axialMode_solution r q gY d t x
  · intro t a x
    simp only [Pi.zero_apply, neg_zero]
    exact hasDerivAt_const _ _
  · intro t a x
    rw [jrCharge_eq_axis hu, axial_current_zero (axialFamily_fixed u gY p d t)]
    simp only [Pi.zero_apply, magnetic_zero, smul_zero, sub_zero]
    exact hasDerivAt_const _ _

end SeedCore.V5.B1Restrict
