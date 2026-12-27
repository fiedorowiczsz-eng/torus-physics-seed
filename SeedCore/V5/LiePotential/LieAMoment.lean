import SeedCore.V5.LiePotential.LieAGauss
import SeedCore.V5.LiePotential.LieAHamilton
import SeedCore.V5.YangMills.B1YMMomentumMap

/-!
# Gauss jako generator rzeczywistej grupy cechowania

Znak pędu −E wymaga przesunięcia A o gradient w przód. W grupie
stabilizatora odpowiada temu obrót z kątem −qh. Różniczka sumy hG
jest dokładnie kontrakcją formy kanonicznej z prędkością tego działania.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (sum_diff_by_parts linkPair linkDeriv_vector)

variable {n : Fin 3 → ℕ} {u : SeedPair}

/-- Część liniowa afinicznego osadzenia stanu osiowego. -/
def axisVariation (u : SeedPair) (Y : JRState n) : Space n :=
  state (paint u Y.2.1) 0 Y.1 (paint u Y.2.2) 0

theorem axisLift_rate (u : SeedPair) {y : ℝ → JRState n} {Y : JRState n} {t : ℝ}
    (hd : HasDerivAt y Y t) :
    HasDerivAt (fun s => axisLift u (y s)) (axisVariation u Y) t := by
  obtain ⟨hψ,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  obtain ⟨ha,he⟩ := (derivative_prod_iff _ _ _).mp hp
  exact (((paint_rate u ha).prodMk (hasDerivAt_const _ _)).prodMk hψ).prodMk
    ((paint_rate u he).neg.prodMk (hasDerivAt_const _ _))

def gaugeColor (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) : Scalar n :=
  fun x => (-(q * h x)) • fromSeed u

theorem residual_rate (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (x : Sites n) :
    HasDerivAt (fun t : ℝ => SeedCore.L5_HopfEmbedding.residual u q (t • h) x)
      (Complex.I • (gaugeColor u q h x).val) 0 := by
  have he (t : ℝ) : SeedCore.L5_HopfEmbedding.residual u q (t • h) x = transport t (gaugeColor u q h x) := by
    rw [gaugeColor, transport_scale, transport_seed hu, SeedCore.L5_HopfEmbedding.residual, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  simp only [he]
  simpa only [transport_zero, Matrix.mul_one] using transport_rate (gaugeColor u q h x) 0

variable [∀ a, NeZero (n a)]

def gradient (h : Sites n → ℝ) : LinkArray n := fun a x => h (after a x) - h x

def gaugeVelocity (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) (y : JRState n) : JRState n :=
  (Complex.I • spinAction (gaugeColor u q h) y.1, gradient h, 0)

theorem gauge_rate (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (y : JRState n) :
    HasDerivAt (fun t : ℝ => axisGauge u q (t • h) y) (gaugeVelocity u q h y) 0 := by
  have hs : HasDerivAt (fun t : ℝ => (axisGauge u q (t • h) y).1)
      (Complex.I • spinAction (gaugeColor u q h) y.1) 0 :=
    hasDerivAt_pi.mpr fun x => orbit_spin_rate (residual_rate hu q h x) (y.1 x)
  have he (t : ℝ) : gaugeLinks (t • h) y.2.1 = y.2.1 + t • gradient h := by
    funext a x
    simp only [gaugeLinks, Pi.smul_apply, Pi.add_apply, smul_eq_mul, gradient, mul_sub]
  have ha : HasDerivAt (fun t : ℝ => gaugeLinks (t • h) y.2.1) (gradient h) 0 := by
    simp only [he]
    exact affine_path_rate _ _
  exact hs.prodMk (ha.prodMk (hasDerivAt_const _ _))

theorem gauge_lift_rate (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (y : JRState n) :
    HasDerivAt (fun t : ℝ => axisLift u (axisGauge u q (t • h) y))
      (axisVariation u (gaugeVelocity u q h y)) 0 :=
  axisLift_rate u (gauge_rate hu q h y)

def gaugeDifferential (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) (Y : JRState n) : JRState n :=
  ((axisGauge u q h Y).1, Y.2)

theorem gauge_affine (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) (s Y : JRState n)
    (r : ℝ) : axisGauge u q h (s + r • Y) =
      axisGauge u q h s + r • gaugeDifferential u q h Y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext x
    change isoTensor (SeedCore.L5_HopfEmbedding.residual u q h x) (s.1 x + r • Y.1 x) =
      isoTensor (SeedCore.L5_HopfEmbedding.residual u q h x) (s.1 x) + r • isoTensor (SeedCore.L5_HopfEmbedding.residual u q h x) (Y.1 x)
    rw [map_add,map_smul]
  · funext a x
    simp only [axisGauge,gaugeDifferential,gaugeLinks,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem gauge_symplectic (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ)
    (X Y : JRState n) :
    symp (axisVariation u (gaugeDifferential u q h X))
      (axisVariation u (gaugeDifferential u q h Y)) =
    symp (axisVariation u X) (axisVariation u Y) := by
  have hh (x : Sites n) := adjoint_unitary (residual_stabilizes hu q h x).1
  simp only [symp,axisVariation,state,gaugeDifferential,axisGauge,spinArea_apply,
    jrInner_unitary (hh _)]

def gaussIntegral (u : SeedPair) (q : ℝ) (h b : Sites n → ℝ) (y : JRState n) : ℝ :=
  ∑ x, h x * jrGauss u q b y x

theorem gauss_integral_formula (u : SeedPair) (q : ℝ) (h b : Sites n → ℝ) (y : JRState n) :
    gaussIntegral u q h b y = -linkPair (gradient h) y.2.2 -
      (∑ x, (jrInner (y.1 x) (isoActSpinor (gaugeColor u q h x).val (y.1 x))).re) +
      (∑ x, h x * (q * b x)) := by
  have he : (∑ x, h x * divergence y.2.2 x) = -linkPair (gradient h) y.2.2 := by
    simp only [divergence, Finset.mul_sum]
    rw [Finset.sum_comm, linkPair, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_diff_by_parts, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [gradient, ← neg_mul, neg_sub]
  rw [← he, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [jrGauss, jrChargeDensity, gaugeColor, Submodule.coe_smul, ← Complex.coe_smul,
    actSpinor_smul, jrInner_smul, Complex.re_ofReal_mul]
  change h x * (_ - (-q * (jrInner (y.1 x) (isoActSpinor (blochHiggs u) (y.1 x))).re - _)) =
    _ - -(q * h x) * (jrInner (y.1 x) (isoActSpinor (blochHiggs u) (y.1 x))).re + _
  ring

omit [∀ a, NeZero (n a)] in
theorem metric_paint (hu : normSq u = 1) (A E : LinkArray n) :
    metric (paint u A,0) (-paint u E,0) = -linkPair A E := by
  rw [← paint_neg, metric_comm]
  have hz : trPair 0 0 = 0 := by simp [trPair]
  simp only [metric_apply, momentumForm, paint, Submodule.coe_smul, trPair_smul_left,
    trPair_smul, seed_length hu, mul_one, Pi.zero_apply, Submodule.coe_zero, hz,
    Finset.sum_const_zero, add_zero, linkPair, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

/-- Mapa momentu dla przesunięć rzeczywistych. Dowolne tło zmienia tylko stałą. -/
theorem gauss_moment (hu : normSq u = 1) (q : ℝ) (h b : Sites n → ℝ)
    {y : ℝ → JRState n} {Y : JRState n} {t : ℝ} (hd : HasDerivAt y Y t) :
    HasDerivAt (fun s => gaussIntegral u q h b (y s))
      (symp (axisVariation u (gaugeVelocity u q h (y t))) (axisVariation u Y)) t := by
  obtain ⟨hψ,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  have he := ((derivative_prod_iff _ _ _).mp hp).2
  have hl : HasDerivAt (fun s => linkPair (gradient h) (y s).2.2)
      (linkPair (gradient h) Y.2.2) t :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun x _ =>
      ((linkDeriv_vector.mpr he) a x).const_mul _
  have hs := field_observable_rate hψ (gaugeColor u q h)
  simp only [gauss_integral_formula]
  refine ((hl.neg.sub hs).add_const _).congr_deriv ?_
  have hz : paint (n := n) u 0 = 0 := by funext a x; simp [paint]
  have hm (p : Mom n) : metric (0,0) p = 0 := by
    change metric (0 : Mom n) p = 0
    rw [map_zero]
    rfl
  simp only [symp, axisVariation, gaugeVelocity, state, metric_paint hu, hz, neg_zero, hm, sub_zero]
  rw [spinArea_skew Y.1, sub_neg_eq_add]

end SeedCore.V5.LieA
