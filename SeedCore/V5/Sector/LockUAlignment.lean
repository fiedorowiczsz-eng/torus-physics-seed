import SeedCore.V5.Sector.LockUShape
import SeedCore.V5.Sector.LockUMatter
import SeedCore.V5.YangMills.B1RestrictGauss
import SeedCore.V5.YangMills.B1RestrictForces

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.LockU

/-! Alignment is a theorem for every fundamental field separately,
including the charged links actually used by the unrestricted operator.
The first reflection already implies the selection rule. -/

open SeedCore.V5.B1Restrict (densityAligned currentAligned colourDensity axis)

variable {n : Fin 3 → ℕ} {s : World n Four}

/-- The two colour components of the same flavour have disjoint support. -/
theorem Fixed.component_zero (h : Fixed s) (i : Four) (x : Sites n) {j : Fin 2}
    (hj : j ≠ i.2) : s.1.2.2 i x j = 0 := support_of_spinMapF (h.spin .z) i x hj

theorem Fixed.orthogonal (h : Fixed s) (i : Four) (x : Sites n) :
    diracInner (s.1.2.2 i x 0) (s.1.2.2 i x 1) = 0 := by
  by_cases hj : (0 : Fin 2) = i.2
  · have hn : (1 : Fin 2) ≠ i.2 := by rw [← hj]; decide
    rw [h.component_zero i x hn]
    simp [diracInner, pairInner]
  · rw [h.component_zero i x hj]
    simp [diracInner, pairInner]

theorem Fixed.spin_site (h : Fixed s) (k : Mirror) (i : Four) (x : Sites n) :
    isoActSpinor (spinMat k i) (s.1.2.2 (flavour k i) x) = s.1.2.2 i x :=
  congrFun (congrFun (h.spin k) i) x

theorem Fixed.charge_site (h : Fixed s) (k : Mirror) (i : Four) (x : Sites n) :
    rotateC k (charge (s.1.2.2 (flavour k i) x)) = charge (s.1.2.2 i x) := by
  rw [← charge_transform k i, h.spin_site]

theorem Fixed.charge_radial (h : Fixed s) (i : Four) (x : Sites n) :
    charge (s.1.2.2 i x) = coord (charge (s.1.2.2 i x)) • fromSeed pole :=
  radial_of_rotate_z (h.charge_site .z i x)

theorem Fixed.densityAligned (h : Fixed s) (i : Four) : densityAligned pole (s.1.2.2 i) := by
  intro x M hM
  let K : Color := ⟨M,hM⟩
  let A := charge (s.1.2.2 i x)
  change (jrInner (s.1.2.2 i x) (isoActSpinor K.val (s.1.2.2 i x))).re =
    coord K * (jrInner (s.1.2.2 i x)
      (isoActSpinor (fromSeed pole).val (s.1.2.2 i x))).re
  have hp : trPair A.val K.val = coord K * trPair A.val (fromSeed pole).val := by
    change trPair (charge (s.1.2.2 i x)).val K.val = _
    rw [h.charge_radial i x, Submodule.coe_smul, trPair_smul_left, trPair_comm]
    exact mul_comm _ _
  unfold A at hp
  rw [charge_pair, charge_pair, mul_neg, neg_inj] at hp
  exact hp

/-- Selection rule for the entire tensor, in particular both Yukawa sources. -/
theorem Fixed.tensor_transverse (h : Fixed s) (i : Four) (x : Sites n)
    {K : Color} (hK : coord K = 0) {F : DiracSpinor → DiracSpinor} (hF : SpinLinear F) :
    jrInner (s.1.2.2 i x) (isoActSpinor K.val (onSpin F (s.1.2.2 i x))) = 0 := by
  let X := s.1.2.2 i x
  have hx : isoActSpinor (spinMat .z i) X = X := h.spin_site .z i x
  have he := jrInner_unitary (spinMat_unitary .z i) X (isoActSpinor K.val (onSpin F X))
  have hk : rotate .z K.val = -K.val := congrArg Subtype.val (transverse_neg hK)
  rw [← spin_tensor, ← onSpin_comm hF, hx, hk, ← neg_one_smul ℂ K.val, actSpinor_smul,
    jrInner_smul, neg_one_mul] at he
  exact zero_of_neg_fixed he

theorem Fixed.source_transverse (h : Fixed s) (i : Four) (x : Sites n) (b : Mode)
    (y : ℝ) {K : Color} (hK : coord K = 0) : sourceY b y (s.1.2.2 i x) K = 0 := by
  rw [sourceY, h.tensor_transverse i x hK (massOp_linear b), Complex.zero_re, mul_zero]

variable [∀ a, NeZero (n a)]

theorem current_linear (r : ℝ) (U : Links n) (X : DoubletField n)
    (a : Fin 3) (x : Sites n) (A B : Color) (u v : ℝ) :
    jrCurrent (u • A + v • B).val r U X a x =
      u * jrCurrent A.val r U X a x + v * jrCurrent B.val r U X a x := by
  simpa only [Submodule.coe_add, Submodule.coe_smul, Complex.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] using
    congrFun (congrFun (jrCurrent_linear A.val B.val u v r U X) a) x

theorem Fixed.current_site (h : Fixed s) (k : Mirror) (c : Couplings) (b : Mode)
    (q : ℝ) (i : Four) (M : Mat2) :
    jrCurrent (rotate k M) c.r (linksAt (quartet c b q) s.1 i) (s.1.2.2 i) =
    jrCurrent M c.r (linksAt (quartet c b q) s.1 (flavour k i)) (s.1.2.2 (flavour k i)) := by
  have he := jrCurrent_transform k c b q s.1 i M
  rwa [h.config k] at he

theorem Fixed.currentAligned (h : Fixed s) (c : Couplings) (b : Mode) (q : ℝ) (i : Four) :
    currentAligned pole c.r (linksAt (quartet c b q) s.1 i) (s.1.2.2 i) := by
  intro a x M hM
  let K : Color := ⟨M,hM⟩
  let U := linksAt (quartet c b q) s.1 i
  let X := s.1.2.2 i
  have hz : jrCurrent (rotate .z K.val) c.r U X = jrCurrent K.val c.r U X :=
    h.current_site .z c b q i K.val
  have hl := current_linear c.r U X a x K (rotateC .z K) 1 1
  have hr := current_linear c.r U X a x (fromSeed pole) 0 (2 * coord K) 0
  rw [one_smul, one_smul, rotate_z_sum, rotateC_val, hz, one_mul] at hl
  rw [zero_smul, add_zero, zero_mul, add_zero] at hr
  change jrCurrent K.val c.r U X a x = coord K * jrCurrent (fromSeed pole).val c.r U X a x
  linarith only [hl,hr]

theorem Fixed.transverse_zero (h : Fixed s) (c : Couplings) (b : Mode) (q : ℝ)
    (i : Four) (a : Fin 3) (x : Sites n) {K : Color} (hK : coord K = 0) :
    colourDensity K.val (s.1.2.2 i x) = 0 ∧
    jrCurrent K.val c.r (linksAt (quartet c b q) s.1 i) (s.1.2.2 i) a x = 0 ∧
    sourceY b ((quartet c b q).y i) (s.1.2.2 i x) K = 0 := by
  have hk : axis pole K.val = 0 := hK
  rw [h.densityAligned i x K.val K.property, h.currentAligned c b q i a x K.val K.property, hk,
    zero_mul, zero_mul]
  exact ⟨rfl,rfl,h.source_transverse i x _ _ hK⟩

/-- The second reflection cancels the surviving *colour* current in
the sum.  There is no analogous assertion for the real Maxwell current. -/
theorem Fixed.total_current_zero (h : Fixed s) (c : Couplings) (b : Mode)
    (q : ℝ) (a : Fin 3) (x : Sites n) (K : Color) :
    (∑ i, jrCurrent K.val c.r (linksAt (quartet c b q) s.1 i) (s.1.2.2 i) a x) = 0 := by
  let J (i : Four) (M : Mat2) :=
    jrCurrent M c.r (linksAt (quartet c b q) s.1 i) (s.1.2.2 i) a x
  let Z := fromSeed pole
  have hx : rotate .x Z.val = -Z.val := by
    have hh := rotate_pole .x
    rw [parity_x_color] at hh
    exact congrArg Subtype.val hh
  have he (i : Four) : -J i Z.val = J (flavour .x i) Z.val := by
    have ht := congrFun (congrFun (h.current_site .x c b q i Z.val) a) x
    rw [hx] at ht
    have hn := current_linear c.r (linksAt (quartet c b q) s.1 i) (s.1.2.2 i) a x Z 0 (-1) 0
    have hneg : (-1 : ℝ) • Z = -Z := parity_x_color Z
    rw [hneg, zero_smul, add_zero, Submodule.coe_neg, neg_one_mul, zero_mul, add_zero] at hn
    exact hn.symm.trans ht
  have hs : (∑ i, J i Z.val) = 0 := by
    apply zero_of_neg_fixed
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl fun i _ => he i).trans
      (Equiv.sum_comp (flavour .x) (fun i => J i Z.val))
  calc
    _ = ∑ i, coord K * J i Z.val := Finset.sum_congr rfl fun i _ =>
      h.currentAligned c b q i a x K.val K.property
    _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]

end SeedCore.V5.LockU
