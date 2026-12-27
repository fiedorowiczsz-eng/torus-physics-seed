import SeedCore.V5.YangMills.B1YMTilt
import SeedCore.V5.Unification.GaugeUFrame
import SeedCore.V5.Unification.GaugeUAction
import SeedCore.V5.Unification.GaugeUMatter
import SeedCore.V5.Unification.GaugeUGauss
import SeedCore.V5.Unification.GaugeUForce
import SeedCore.V5.Unification.GaugeUMotion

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
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.GaugeU

/-!
Testy na torusie 2 × 2 × 2. Warstwę x₀ = 0 obracamy przez iσ₁,
drugą przesuwamy w czynniku rzeczywistym. Ładunki dwóch smaków
są przeciwne. Wartość B na sprawdzanej ścianie jest dowolna.
-/

namespace Tests
open SeedCore.V5.B1YM.Tilt

abbrev box : Fin 3 → ℕ := fun _ => 2
def origin : Sites box := fun _ => 0
def ramp (r : ℝ) (x : Sites box) : ℝ := if x 0 = 0 then 0 else r

theorem ramp_start (r : ℝ) : ramp r origin = 0 := rfl

theorem ramp_end (r : ℝ) : ramp r (after 0 origin) = r :=
  ite_eq_right (by decide : (after 0 origin) 0 ≠ 0)

def slice (M : Mat2) (hm : IsSU2Mat M) : Gauge box :=
  ⟨fun x => if x 0 = 0 then M else 1, fun x => by
    change IsSU2Mat (if x 0 = 0 then M else 1)
    split
    · exact hm
    · simp [IsSU2Mat]⟩

theorem slice_start (M : Mat2) (hm : IsSU2Mat M) : (slice M hm).val origin = M :=
  rfl

theorem slice_end (M : Mat2) (hm : IsSU2Mat M) : (slice M hm).val (after 0 origin) = 1 :=
  ite_eq_right (t := M) (by decide : (after 0 origin) 0 ≠ 0)

def sx : Gauge box := slice xLink xLink_su2
def sz : Gauge box := slice (Complex.I • axisZ.val) (group_axis axisZ_sq)

def pairModel (b : Mode) : Model Bool where
  c := ⟨1, 1, 3, 1, 1, by norm_num⟩
  mode := b
  Q := fun i => if i then 1 else -1
  orientation := fun i => if i then -1 else 1
  weight := 1 / 2
  positive := by norm_num

def spin : IsoSpinor := fun i => if i = 0 then ((1, 0), (2 + Complex.I, 0)) else 0
def field (B : ℝ) : LinkArray box := fun a => if a = 1 then ramp B else 0
def sample (B : ℝ) : World box Bool :=
  ((((fun _ _ => 1), fun _ => axisZ), field B, fun _ _ => spin),
    0, fun a => if a = 0 then ramp 1 else 0)

theorem sample_valid (B : ℝ) : valid (sample B) := by
  intro a x
  change IsSU2Mat 1
  simp [IsSU2Mat]

theorem real_flux_exact (b : Mode) (B r : ℝ) :
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux
      (transform (pairModel b) sx (ramp r) (sample B)).1.2.1 0 1 origin = B := by
  rw [flux_invariant]
  simp [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux, sample, field,
    ramp_start, ramp_end]

theorem sample_invariants (b : Mode) (B r : ℝ) :
    let d := pairModel b
    let s := transform d sx (ramp r) (sample B)
    valid s ∧ energy d s = energy d (sample B) ∧ particles d s = particles d (sample B) ∧
    currentR d s.1 = currentR d (sample B).1 :=
  ⟨valid_transform (pairModel b) sx (ramp r) (sample_valid B),
    energy_invariant (pairModel b) sx (ramp r) (sample B),
    particles_invariant (pairModel b) sx (ramp r) (sample B),
    currentR_invariant (pairModel b) sx (ramp r) (sample B).1⟩

theorem combined_link (b : Mode) (B r : ℝ) (i : Bool) :
    linksAt (pairModel b) (transformConfig (pairModel b) sx (ramp r) (sample B).1) i 0 origin =
      star (fourierPhase ((pairModel b).Q i * r)) • xLink := by
  simp [linksAt, parallelLink, transformConfig, nonAbelianGaugeTransform, sample, field,
    gridLink, gaugeLinks, sx, slice_start, slice_end, ramp_start, ramp_end]

/-- Brak gwiazdki albo wspólna faza dla przeciwnych ładunków dałyby zły transport. -/
theorem signed_transport (b : Mode) (B : ℝ) :
    let d := pairModel b
    let w := transformConfig d sx (ramp (Real.pi / 2)) (sample B).1
    linksAt d w true 0 origin 0 1 = 1 ∧ linksAt d w false 0 origin 0 1 = -1 := by
  have hp : fourierPhase (Real.pi / 2) = Complex.I := by
    simp [fourierPhase_eq, rot, Real.cos_pi_div_two, Real.sin_pi_div_two]
  dsimp only
  rw [combined_link, combined_link]
  norm_num [pairModel, phase_neg, hp, xLink, axisX, Complex.I_mul_I]

/-- Konkretny transport materii jest unitarny z wyznacznikiem −1.
Narzucenie SU(2) również na V wykluczałoby tę dozwoloną konfigurację. -/
theorem effective_transport_det (b : Mode) (B : ℝ) :
    let d := pairModel b
    let w := transformConfig d sx (ramp (Real.pi / 2)) (sample B).1
    (linksAt d w true 0 origin).det = -1 := by
  have hp : fourierPhase (Real.pi / 2) = Complex.I := by
    simp [fourierPhase_eq, rot, Real.cos_pi_div_two, Real.sin_pi_div_two]
  dsimp only
  rw [combined_link, Matrix.det_smul, xLink_su2.2.2]
  norm_num [pairModel, hp, pow_two, Complex.I_mul_I]

theorem effective_transport_unitary (b : Mode) (B r : ℝ) (i : Bool) :
    IsUnitaryMat (linksAt (pairModel b) (transform (pairModel b) sx (ramp r) (sample B)).1
      i 0 origin) :=
  linksAt_unitary (pairModel b)
    (valid_transform (pairModel b) sx (ramp r) (sample_valid B)) i 0 origin

/-- Dwa lokalne obroty SU(2) nie komutują na tym stanie, chociaż
każdy z nich osobno komutuje z przesunięciem abelowym. -/
theorem colour_actions_do_not_commute (b : Mode) (B : ℝ) :
    transform (pairModel b) sx 0 (transform (pairModel b) sz 0 (sample B)) ≠
      transform (pairModel b) sz 0 (transform (pairModel b) sx 0 (sample B)) := by
  rw [transform_comp, transform_comp]
  intro he
  have hc := congrArg (fun s : World box Bool => s.1.1.1 0 origin 0 1) he
  simp only [transform, transformConfig, nonAbelianGaugeTransform, gComp, sample, sx, sz,
    slice_start, slice_end, Matrix.mul_one, conjTranspose_one] at hc
  norm_num [xLink, axisX, axisZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] at hc

/-- Niezerowe źródła w obu trybach, rozróżniane przez ten sam spinor. -/
theorem source_values :
    sourceY .chiral 3 spin axisZ = 6 ∧ sourceY .scalar 3 spin axisZ = 12 := by
  norm_num [sourceY, massOp, spin, axisZ, onSpin, axial, betaSpin, jrInner,
    Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply, Complex.mul_re, Complex.mul_im]

theorem source_values_transformed (h : Sites box → ℝ) :
    let X := isoActSpinor (matterFrame (-1) sx h origin) spin
    let K := adj (sx.unitary origin) axisZ
    sourceY .chiral 3 X K = 6 ∧ sourceY .scalar 3 X K = 12 := by
  dsimp only
  rw [sourceY_invariant, sourceY_invariant]
  exact source_values

theorem nonzero_gaussR (b : Mode) (B r : ℝ) :
    gaussR (pairModel b) (transform (pairModel b) sx (ramp r) (sample B)) origin = -1 := by
  rw [gaussR_invariant]
  have hb : ramp 1 (before 0 origin) = 1 :=
    ite_eq_right (by decide : (before 0 origin) 0 ≠ 0)
  norm_num [gaussR, sample, divergence, diff, Fin.sum_univ_three, ramp_start, hb,
    Fintype.sum_bool, pairModel]

theorem gaussSU_projection (b : Mode) (B : ℝ) :
    trPair (gaussSU (pairModel b) (sample B) origin) axisZ.val = 6 := by
  have hc : trPair (charge spin).val axisZ.val = -6 := by
    rw [charge_pair]
    norm_num [spin, axisZ, jrInner, Fin.sum_univ_two, diracInner, pairInner,
      actSpinor_apply, Complex.mul_re, Complex.mul_im]
  have he : covDivE (sample B).1.1.1 (sample B).2.1.1 origin = 0 := by
    simp [sample, covDivE]
  have ht : (bracket ((sample B).1.1.2 origin) ((sample B).2.1.2 origin)).val = 0 := by
    simp [sample, bracket]
  have hs : (∑ i, (charge ((sample B).1.2.2 i origin)).val) =
      (charge spin).val + (charge spin).val := Fintype.sum_bool _
  rw [gaussSU, he, ht, hs, trPair_sub_left, trPair_smul_left, trPair_add_left, hc]
  norm_num [pairModel, trPair]

theorem rotate_axisZ : sx.val origin * axisZ.val * (sx.val origin)ᴴ = -axisZ.val := by
  rw [sx, slice_start]
  have ha : xLink * axisZ.val = -(axisZ.val * xLink) := by
    rw [xLink, Matrix.smul_mul, Matrix.mul_smul, axes_anti, smul_neg]
  rw [ha, neg_mul, Matrix.mul_assoc, xLink_su2.2.1, Matrix.mul_one]

/-- Ta sama składowa G_SU zmienia znak. Samo twierdzenie o zachowaniu
zera nie wykryłoby błędu polegającego na pominięciu sprzężenia. -/
theorem gaussSU_projection_rotated (b : Mode) (B r : ℝ) :
    trPair (gaussSU (pairModel b) (transform (pairModel b) sx (ramp r) (sample B)) origin)
      axisZ.val = -6 := by
  have ht := trPair_conjugate (sx.unitary origin) (gaussSU (pairModel b) (sample B) origin)
    axisZ.val
  have hn (M : Mat2) : trPair M (-axisZ.val) = -trPair M axisZ.val := by
    simp [trPair, neg_div]
  rw [rotate_axisZ, hn, gaussSU_projection] at ht
  rw [gaussSU_covariant]
  exact neg_eq_iff_eq_neg.mp ht

/-- Tylko równanie potencjału abelowego jest tu potrzebne. -/
theorem sample_A_rate (d : Model Bool) {z : ℝ → World box Bool} (hz : Motion d z) :
    HasDerivAt (fun t => (z t).1.2.1 0 origin) (-(z 0).2.2 0 origin) 0 := by
  have hc := ((derivative_prod_iff _ _ _).mp (hz 0)).1
  have ha := ((derivative_prod_iff _ _ _).mp hc).2
  have hA := ((derivative_prod_iff _ _ _).mp ha).1
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA 0) origin

/-- Test negatywny. Zastąpienie stałego h przez h(t,x) = ramp t x
dodaje 1 do pochodnej A₀ przy niezmienionym polu elektrycznym. -/
theorem moving_phase_breaks_temporal_gauge (d : Model Bool) {z : ℝ → World box Bool}
    (hz : Motion d z) : ¬ Motion d (fun t => transform d sx (ramp t) (z t)) := by
  intro he
  have hv := sample_A_rate d he
  change HasDerivAt (fun t => (z t).1.2.1 0 origin +
    (ramp t (after 0 origin) - ramp t origin)) (-(z 0).2.2 0 origin) 0 at hv
  simp only [ramp_end, ramp_start, sub_zero] at hv
  have hx := ((sample_A_rate d hz).add (hasDerivAt_id' (0 : ℝ))).unique hv
  linarith

end Tests

end SeedCore.V5.GaugeU
