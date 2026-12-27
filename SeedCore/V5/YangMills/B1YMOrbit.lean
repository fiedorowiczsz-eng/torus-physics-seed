import SeedCore.V5.YangMills.B1YMGauge
import SeedCore.V5.YangMills.B1YMConservation

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Tożsamość Noether dla dowolnego, niezależnego w każdym punkcie
generatora. Krzywa próbna pozostaje w SU(2) dla wszystkich wartości
parametru. Nie ograniczamy wariacji do stabilizatora Higgsa. -/

variable {n : Fin 3 → ℕ}

theorem orbit_link_rate {G H : ℝ → Mat2} {K L : Color}
    (hg : G 0 = 1) (hh : H 0 = 1) (dg : HasDerivAt G (Complex.I • K.val) 0)
    (dh : HasDerivAt H (Complex.I • L.val) 0) {U : Mat2} (hu : IsUnitaryMat U) :
    HasDerivAt (fun t => G t * U * (H t)ᴴ) (linkSpeed U (adj hu L - K)) 0 := by
  have ha : HasDerivAt (fun t => (H t)ᴴ) (Complex.I • L.val)ᴴ 0 := dh.star
  refine ((dg.mul_const U).mul ha).congr_deriv ?_
  rw [hg, hh, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.conjTranspose_smul, herm, Complex.star_def, Complex.conj_I]
  simp only [linkSpeed, Submodule.coe_sub, adj, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [Matrix.mul_assoc (U * L.val),hu.1,Matrix.mul_one]
  module

theorem orbit_spin_rate {G : ℝ → Mat2} {K : Color}
    (dg : HasDerivAt G (Complex.I • K.val) 0) (X : IsoSpinor) :
    HasDerivAt (fun t => isoActSpinor (G t) X) (Complex.I • isoActSpinor K.val X) 0 := by
  refine ((isoTensor.hasFDerivAt.comp_hasDerivAt 0 dg).clm_apply
    (hasDerivAt_const (0 : ℝ) X)).congr_deriv ?_
  rw [map_zero,add_zero]
  exact actSpinor_smul Complex.I K.val X

def spinAction (K : Scalar n) (ψ : DoubletField n) : DoubletField n :=
  fun x => isoActSpinor (K x).val (ψ x)

variable [∀ a, NeZero (n a)]

/-- Parametry ruchu wzdłuż orbity. Składowa łącza to Ad(U)K(x+a) − K(x),
bo w definicji tangent występuje −i, zaś cechowanie generuje +iK. -/
def orbitMom (w : Fields n) (h : ∀ a x, IsUnitaryMat (w.1 a x)) (K : Scalar n) : Mom n :=
  (fun a x => adj (h a x) (K (after a x)) - K x, fun x => bracket (K x) (w.2.1 x))

theorem gaugeFields_at_one (g : Gauge n) (h : ∀ x, g.val x = 1) (w : Fields n) :
    gaugeFields g w = w := by
  rw [gaugeFields_apply]
  apply Prod.ext
  · funext a x
    simp [nonAbelianGaugeTransform, h]
  · apply Prod.ext
    · funext x
      apply Subtype.ext
      change g.val x * (w.2.1 x).val * (g.val x)ᴴ = _
      rw [h, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    · funext x
      exact (congrArg (fun M => isoActSpinor M (w.2.2 x)) (h x)).trans (actSpinor_one _)

theorem orbit_path (w : Fields n) (h : ∀ a x, IsUnitaryMat (w.1 a x)) (K : Scalar n) :
    ∃ g : ℝ → Gauge n, gaugeFields (g 0) w = w ∧
      HasDerivAt (fun t => gaugeFields (g t) w)
        (tangent w (orbitMom w h K) + spinDir (Complex.I • spinAction K w.2.2)) 0 := by
  choose Γ h0 hu hd using fun x => generator_curve (K x)
  let g : ℝ → Gauge n :=
    fun t => ⟨fun x => Γ x t, fun x => hu x t⟩
  refine ⟨g,gaugeFields_at_one _ h0 w,?_⟩
  have hv : tangent w (orbitMom w h K) + spinDir (Complex.I • spinAction K w.2.2) =
      ((fun a x => linkSpeed (w.1 a x) (adj (h a x) (K (after a x)) - K x)),
        fun x => bracket (K x) (w.2.1 x), Complex.I • spinAction K w.2.2) := by
    simp [tangent_apply, orbitMom, spinDir]
  rw [hv]
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,(derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩⟩
  · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
      orbit_link_rate (h0 x) (h0 (after a x)) (hd x) (hd (after a x)) (h a x)
  · exact hasDerivAt_pi.mpr fun x =>
      adj_rate (fun t => adjoint_unitary (hu x t)) (h0 x) (hd x) (w.2.1 x)
  · exact hasDerivAt_pi.mpr fun x => orbit_spin_rate (hd x) (w.2.2 x)

/-- Zasada prac wirtualnych dla źródła z dowolnego kierunku su(2). -/
theorem noether_work (c : Couplings) (w : Fields n)
    (h : ∀ a x, IsUnitaryMat (w.1 a x)) (K : Scalar n) :
    metric (force c w) (orbitMom w h K) =
      2 * ∑ x, (jrInner (isoActSpinor (K x).val (w.2.2 x)) (dirac c w x)).im := by
  obtain ⟨g,hg,hd⟩ := orbit_path w h K
  have he := (potential_deriv c (gaugeFields (g 0) w)).comp_hasDerivAt 0 hd
  have hc : potential c ∘ (fun t => gaugeFields (g t) w) = fun _ => potential c w :=
    funext fun t => potential_gauge c (g t) w
  rw [hc, hg, map_add, spin_variation] at he
  have hz := he.unique (hasDerivAt_const (0 : ℝ) (potential c w))
  have hi (x : Sites n) :
      (jrInner ((Complex.I • spinAction K w.2.2) x) (dirac c w x)).re =
      (jrInner (isoActSpinor (K x).val (w.2.2 x)) (dirac c w x)).im := by
    rw [Pi.smul_apply, ← jrInner_conj, jrInner_smul, ← jrInner_conj (spinAction K w.2.2 x)]
    simp [spinAction]
  simp only [hi] at hz
  rw [force_pair]
  exact neg_eq_of_add_eq_zero_right hz

end SeedCore.V5.B1YM
