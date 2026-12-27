import SeedCore.V5.Sector.AxisFInstant
import SeedCore.V5.YangMills.B1RestrictCoordinates
import SeedCore.V5.YangMills.B1RestrictDeparture

/-!
# Chiralna Yukawa wyprowadza Higgsa z osi

Dla danych w Fix i Φ = H badamy oddzielnie każdy węzeł. Jeśli ocalałe
dwuspinary nie są ortogonalne, wykazujemy przy gY ≠ 0 rzeczywiste
wyjście Φ z prostej ℝH. Potencjał radialny, masa i r są tu dowolne.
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

open Filter Topology
variable {u : SeedPair} {hu : normSq u = 1} {c : Couplings} {q : ℝ} {W : Links n → ℝ}
variable {z : ℝ → Phase n} {P D : DiracField n}

def Radial (u : SeedPair) (M : Mat2) : Prop :=
  ∃ a : ℝ, M = (a : ℂ) • blochHiggs u

/-- Sonda niewrażliwa na składową wzdłuż H. -/
def side (u : SeedPair) (K M : Mat2) : ℝ :=
  colourPair K M - axis u K * colourPair (blochHiggs u) M

theorem side_zero (hu : normSq u = 1) (K : Mat2) {M : Mat2} (h : Radial u M) :
    side u K M = 0 := by
  obtain ⟨a, rfl⟩ := h
  rw [side, colourPair_smul_right, colourPair_smul_right,
    show colourPair (blochHiggs u) (blochHiggs u) = 1 from axis_self hu]
  unfold axis
  ring

theorem side_rate {A : ℝ → Mat2} {V : Mat2} {t : ℝ}
    (h : MRate A V t) (u : SeedPair) (K : Mat2) :
    HasDerivAt (fun s => side u K (A s)) (side u K V) t := by
  have he (L : Mat2) : HasDerivAt (fun s => colourPair L (A s)) (colourPair L V) t := by
    simp only [colourPair_symm L]
    exact (h.mul_const L).trace_re.div_const 2
  exact (he K).sub ((he (blochHiggs u)).const_mul (axis u K))

def overlap (P D : DiracField n) (x : Sites n) : ℂ :=
  -Complex.I * pairInner (P x).1 (D x).2

theorem Separated.axial_source (hs : Separated P D) (hu : normSq u = 1)
    {K : Mat2} (hK : IsSu2Alg K) (x : Sites n) :
    axialSource K (join u P D x) = 2 * (inFrame u K 0 1 * overlap P D x).re := by
  have hp : diracInner (P x) (axial (P x)) = 0 := by
    simp [diracInner, axial, hs.right x, pairInner]
  have hd : diracInner (D x) (axial (D x)) = 0 := by
    simp [diracInner, axial, hs.left x, pairInner]
  have hx : diracInner (P x) (axial (D x)) = overlap P D x := by
    simp only [diracInner, axial, pairInner_smul_right, hs.right x, overlap]
    simp [pairInner]
  rw [SeedCore.L5_HopfEmbedding.join, axial_mixed hu hK, hp, hd, hx, sub_self, mul_zero, zero_add]

variable [∀ a, NeZero (n a)]

theorem component_rate (h : motion c W q z) (h₀ : Fix hu (z 0))
    (hf : (z 0).1.2.1 = fun _ => fromSeed u)
    {K : Mat2} (hK : IsSu2Alg K) (x : Sites n) :
    HasDerivAt (fun s => colourPair K ((z s).2.2 x).val)
      (-scalarResidual u c.lam c.v c.gY (z 0).1.2.2 x K) 0 := by
  have hd := momentum_rate h h₀ hf (siteTest_alg x hK)
  simp only [Regular.site_coordinate, siteTest_residual] at hd
  exact hd

theorem transverse_rate (h : motion c W q z) (h₀ : Fix hu (z 0))
    (hf : (z 0).1.2.1 = fun _ => fromSeed u)
    (hy : (z 0).1.2.2 = join u P D) {K : Mat2} (hK : IsSu2Alg K) (x : Sites n) :
    HasDerivAt (fun s => side u K ((z s).2.2 x).val)
      (-(c.gY * (2 * (inFrame u K 0 1 * overlap P D x).re))) 0 := by
  have hs : Separated P D := by
    apply (reflectSpin_join_iff hu _ _).mp
    rw [← hy]
    exact h₀.data.spin
  have hd := (component_rate h h₀ hf hK x).sub
    ((component_rate h h₀ hf (axis_alg u) x).const_mul (axis u K))
  refine hd.congr_deriv ?_
  rw [hy, scalarResidual, scalarResidual, hs.axial_source hu hK,
    hs.axial_source hu (axis_alg u), axis_self hu, inFrame_higgs hu]
  rw [show diag₂ 1 (-1) 0 1 = (0 : ℂ) from rfl, zero_mul, Complex.zero_re]
  ring

theorem transverse_momentum (h : motion c W q z) (h₀ : Fix hu (z 0))
    (hf : (z 0).1.2.1 = fun _ => fromSeed u) (hp : (z 0).2.2 = 0)
    (hy : (z 0).1.2.2 = join u P D) (hg : c.gY ≠ 0)
    {x : Sites n} (hx : pairInner (P x).1 (D x).2 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬Radial u ((z t).2.2 x).val := by
  have ho : overlap P D x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hx
  have hn := mt (offdiag_zero_iff hu _).mp ho
  push Not at hn
  obtain ⟨K, hK, hne⟩ := hn
  have hd := transverse_rate h h₀ hf hy hK x
  have hm := neg_ne_zero.mpr (mul_ne_zero hg (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne))
  filter_upwards [hd.tendsto_slope.eventually_ne hm] with t ht ht'
  apply ht
  have hz : side u K ((z 0).2.2 x).val = 0 := by rw [hp]; simp [side, colourPair]
  simp [slope, hz, side_zero hu K ht']

/-- Przemieszczenie jest poprzeczne również dla samego pola, nie
ograniczamy się do wartości jego pędu. -/
theorem transverse_higgs (h : motion c W q z) (h₀ : Fix hu (z 0))
    (hf : (z 0).1.2.1 = fun _ => fromSeed u)
    (hy : (z 0).1.2.2 = join u P D) (hg : c.gY ≠ 0)
    {x : Sites n} (hx : pairInner (P x).1 (D x).2 ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, 0 < t ∧ t < δ ∧ ¬Radial u ((z t).1.2.1 x).val := by
  have ho : overlap P D x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hx
  have hn := mt (offdiag_zero_iff hu _).mp ho
  push Not at hn
  obtain ⟨K, hK, hne⟩ := hn
  let f : ℝ → ℝ := fun s => side u K ((z s).1.2.1 x).val
  have hz : f 0 = 0 := by
    apply side_zero hu
    rw [hf]
    exact ⟨1,by rw [Complex.ofReal_one, one_smul]; rfl⟩
  have hd := transverse_rate h h₀ hf hy hK x
  have hm := neg_ne_zero.mpr (mul_ne_zero hg (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne))
  have hs (b : ℝ) (hb : 0 < b) : ¬∀ s ∈ Set.Icc 0 b, f s = 0 := by
    intro he
    have hv (t) (ht : t ∈ Set.Icc 0 b) : side u K ((z t).2.2 x).val = 0 :=
      stationary_test hb ht (side_rate (h.higgsVelocity t x) u K) he
    exact hm (stationary_test hb ⟨le_rfl,hb.le⟩ hd hv)
  obtain ⟨t,ht,ht',he⟩ := positive_departure hz hs hδ
  exact ⟨t, ht, ht', fun hr => he (side_zero hu K hr)⟩


end SeedCore.V5.AxisF
