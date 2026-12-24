import SeedCore.Spine

/-!
# Geometry of a finite collection of SEED channels
A channel is counted once. A vector sampled at multiple times is not automatically
a collection of independent channels. Everything through `frame_infimum` concerns
a geometric invariant. The identification with energy and momentum adds an explicit
readout and a conversion scale. Units and particle labels do not follow from L0.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.Bridges.Matter_InvariantMass_Bridge
open SeedCore L0_Seed
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def intensity (f : ι → SeedPair) : ℝ := ∑ i, normSq (f i)
def upWeight (f : ι → SeedPair) : ℝ := ∑ i, ‖(f i).1‖ ^ 2
def downWeight (f : ι → SeedPair) : ℝ := ∑ i, ‖(f i).2‖ ^ 2
def coherence (f : ι → SeedPair) : ℂ := ∑ i, (f i).1 * conj (f i).2
def gramDet (f : ι → SeedPair) : ℝ := upWeight f * downWeight f - ‖coherence f‖ ^ 2
def momentumSq (f : ι → SeedPair) : ℝ :=
  (upWeight f - downWeight f) ^ 2 + 4 * ‖coherence f‖ ^ 2

/-- Twice the ordered sum gives four times the unordered sum. -/
def invariantSq (f : ι → SeedPair) : ℝ :=
  2 * ∑ i, ∑ j, ‖canonicalWedge (f i) (f j)‖ ^ 2

def rest (f : ι → SeedPair) : ℝ := Real.sqrt (invariantSq f)

theorem intensity_components (f : ι → SeedPair) :
    intensity f = upWeight f + downWeight f := by
  simp only [intensity, normSq, Finset.sum_add_distrib, upWeight, downWeight]

theorem intensity_nn (f : ι → SeedPair) : 0 ≤ intensity f :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem invariantSq_nn (f : ι → SeedPair) : 0 ≤ invariantSq f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem rest_nn (f : ι → SeedPair) : 0 ≤ rest f := Real.sqrt_nonneg _

theorem sq_rest (f : ι → SeedPair) : rest f ^ 2 = invariantSq f :=
  Real.sq_sqrt (invariantSq_nn f)

private theorem wedge_expansion (u v : SeedPair) :
    ‖canonicalWedge u v‖ ^ 2 =
      ‖u.1‖ ^ 2 * ‖v.2‖ ^ 2 + ‖u.2‖ ^ 2 * ‖v.1‖ ^ 2 -
      2 * ((u.1 * conj u.2).re * (v.1 * conj v.2).re +
           (u.1 * conj u.2).im * (v.1 * conj v.2).im) := by
  simp only [canonicalWedge, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Cauchy–Binet in the two registers, reducing a quadratic calculation to four sums. -/
theorem invariantSq_gram (f : ι → SeedPair) :
    invariantSq f = 4 * gramDet f := by
  have hn : ‖coherence f‖ ^ 2 = (coherence f).re ^ 2 + (coherence f).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  unfold invariantSq gramDet
  rw [hn]
  simp only [wedge_expansion, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, coherence, Complex.re_sum, Complex.im_sum,
    upWeight, downWeight]
  ring

/-- Four-vector convention of L0, expressed with its existing two Bloch observables. -/
theorem hopf_momentum (f : ι → SeedPair) :
    momentumSq f = (∑ i, blochX (f i)) ^ 2 + ‖∑ i, blochC (f i)‖ ^ 2 := by
  have hx : (∑ i, blochX (f i)) = 2 * (coherence f).re := by
    simp only [blochX, coherence, Complex.star_def, Complex.re_sum, Finset.mul_sum]
  have hc : (∑ i, blochC (f i)) =
      ((upWeight f - downWeight f : ℝ) : ℂ) - 2 * Complex.I * ((coherence f).im : ℂ) := by
    unfold upWeight downWeight coherence
    rw [Complex.im_sum, ← Finset.sum_sub_distrib]
    simp only [Complex.ofReal_sum, Complex.ofReal_sub]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Complex.ext <;>
      simp only [blochC, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat] <;> ring
  rw [hx, hc]
  simp only [momentumSq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem dispersion (f : ι → SeedPair) :
    intensity f ^ 2 = momentumSq f + rest f ^ 2 := by
  rw [intensity_components, sq_rest, invariantSq_gram]
  unfold momentumSq gramDet
  ring

theorem rest_le_intensity (f : ι → SeedPair) : rest f ≤ intensity f := by
  have hp : 0 ≤ momentumSq f := by unfold momentumSq; positivity
  nlinarith [dispersion f, intensity_nn f]

theorem rest_eq_intensity_iff (f : ι → SeedPair) :
    rest f = intensity f ↔ momentumSq f = 0 := by
  rw [← sq_eq_sq₀ (rest_nn f) (intensity_nn f), dispersion]
  constructor <;> intro h <;> linarith

theorem rest_zero_iff (f : ι → SeedPair) :
    rest f = 0 ↔ ∀ i j, canonicalWedge (f i) (f j) = 0 := by
  rw [← sq_eq_sq₀ (rest_nn f) le_rfl, sq_rest, zero_pow (by decide : 2 ≠ 0)]
  have he (i : ι) : 0 ≤ ∑ j, ‖canonicalWedge (f i) (f j)‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [invariantSq, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => he i)]
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]

theorem rest_pos_iff (f : ι → SeedPair) :
    0 < rest f ↔ ∃ i j, canonicalWedge (f i) (f j) ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (rest_nn f), ne_comm, Ne, rest_zero_iff]
  push Not
  rfl

theorem single_null (u : SeedPair) : rest (fun _ : Unit => u) = 0 :=
  (rest_zero_iff _).mpr fun _ _ => wedge_self_zero _

theorem two_channels (u v : SeedPair) :
    rest (![u,v] : Fin 2 → SeedPair) = 2 * ‖canonicalWedge u v‖ := by
  rw [← sq_eq_sq₀ (rest_nn _) (by positivity), sq_rest, invariantSq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    wedge_self_zero, norm_zero]
  rw [wedge_antisymm v u, norm_neg]
  ring

theorem common_clock (ω : ℝ) (f : ι → SeedPair) :
    rest (fun i => Q ω (f i)) = rest f := by
  simp only [rest, invariantSq, Q_preserves_wedge]

theorem common_cayley (a : ℝ) (f : ι → SeedPair) :
    rest (fun i => cayleyQ a (f i)) = rest f := by
  simp only [rest, invariantSq, cayleyQ_preserves_wedge]

theorem local_gauge (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (f : ι → SeedPair) :
    rest (fun i => (z i * (f i).1, z i * (f i).2)) = rest f := by
  have h (i j : ι) : canonicalWedge (z i * (f i).1, z i * (f i).2)
      (z j * (f j).1, z j * (f j).2) = z i * z j * canonicalWedge (f i) (f j) := by
    unfold canonicalWedge
    ring
  simp only [rest, invariantSq, h, norm_mul, hz, one_mul]

theorem sl2c_invariant (a b c d : ℂ) (h : a * d - b * c = 1) (f : ι → SeedPair) :
    rest (fun i => linearStep a b c d (f i)) = rest f := by
  simp only [rest, invariantSq, linearStep_wedge, h, one_mul]

end SeedCore.Bridges.Matter_InvariantMass_Bridge
