import SeedCore.V5.Sector.AxisFLayer
import SeedCore.V5.Sector.AxisFScale

/-!
# Ten sam niezerowy dublet dla Wilsona i capEnergy

Dla każdego q ≠ 0 wybieramy dodatnią amplitudę neutralnej warstwy.
Oba pełne ruchy wzbudzają rzeczywisty strumień w podniesieniu A(0)=0.
W przypadku capEnergy równanie Maxwella zachodzi na całej prostej czasu.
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

variable [∀ b, NeZero (n b)] {u : SeedPair} {hu : normSq u = 1}
variable {c : Couplings} {q a : ℝ} {W : Links n → ℝ} {z : ℝ → Phase n}

structure LayerMotion (hu : normSq u = 1) (c : Couplings) (W : Links n → ℝ)
    (q a : ℝ) (z : ℝ → Phase n) : Prop
    extends NeutralMotion hu c W q (a • chargeLayer) (a • secondLayer) 0 z where
  current : jrChargeCurrent u c.r q (z 0).1.1 (z 0).1.2.2 =
    (2*q) • diracWilsonCurrent c.r q 0 (a • secondLayer)
  zero : face u z 2 0 0 0 = 0
  curl : sourceCurl u c q (z 0) 2 0 0 = a^2 * (-2*q)
  speed : HasDerivAt (face u z 2 0 0) 0 0
  acceleration : HasDerivAt (deriv (face u z 2 0 0)) (a^2 * (-2*q)) 0
  excited : ∀ δ : ℝ, 0 < δ → ∃ t, 0 < t ∧ t < δ ∧ face u z 2 0 0 t ≠ 0

theorem layer_motion (hu : normSq u = 1) (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (hn : 1 < n 0)
    (ha : a ≠ 0) (hgrad : ActionGradient u q W 0 0) :
    ∃ z, LayerMotion hu c W q a z := by
  obtain ⟨z,h⟩ := neutral_initial hu hW hg hq hc hv (layer_pair.scale ha) 0
  have hh : sourceCurl u c q (axisState (n := n) u q
      (join u (a • chargeLayer) (a • secondLayer)) 0 0) 2 0 0 = a^2 * (-2*q) := by
    rw [scale_curl hu, layer_curl hu hn hc.wilson]
  have hj := hh.trans_ne (mul_ne_zero (pow_ne_zero 2 ha) (mul_ne_zero (by norm_num) hq))
  refine ⟨z,h,?_,?_,by rw [h.start,hh],?_,?_,fun _ => h.immediate hq hgrad rfl hj⟩
  · rw [h.start, hc.wilson]
    exact twice_scaled_current hu q a
  · rw [face,readA_start,SeedCore.L4_DiracWilsonConservation.flux_zero]
  · have hs := h.face_rate 2 0 0 0
    rwa [(read_initial hu h.start).2.2, SeedCore.L4_DiracWilsonConservation.flux_zero, neg_zero] at hs
  · rw [← hh]
    exact h.face_acceleration hq hgrad rfl 2 0 0

/-- Wzbudzenie jest widoczne na zwartych łączach w każdym cechowaniu.
Ciągłość podniesienia wyklucza zmianę wyłącznie o cały okres. -/
theorem LayerMotion.curvature (h : LayerMotion hu c W q a z) (hq : q ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, 0 < t ∧ t < δ ∧ face u z 2 0 0 t ≠ 0 ∧
      ∀ g : B1YM.Gauge n, 0 < wilsonPlaquetteAction (gauge g (z t)).1.1 2 0 0 := by
  have hc : ContinuousAt (fun t => q * face u z 2 0 0 t) 0 :=
    continuousAt_const.mul (h.face_rate 2 0 0 0).continuousAt
  obtain ⟨r,hr,hd⟩ := Metric.continuousAt_iff.mp hc Real.pi Real.pi_pos
  obtain ⟨t,ht,ht',hn⟩ := h.excited (min δ r) (lt_min hδ hr)
  have he : dist t 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht]
    exact (lt_min_iff.mp ht').2
  have ha : |q * face u z 2 0 0 t| < Real.pi := by
    simpa only [Real.dist_eq,h.zero,mul_zero,sub_zero] using hd he
  have hb : Real.cos (q * face u z 2 0 0 t) < 1 := by
    apply lt_of_le_of_ne (Real.cos_le_one _)
    intro ho
    exact mul_ne_zero hq hn ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [(abs_lt.mp ha).1,Real.pi_pos])
      (by linarith [(abs_lt.mp ha).2,Real.pi_pos] :
        q * face u z 2 0 0 t < 2 * Real.pi)).mp ho)
  refine ⟨t,ht,(lt_min_iff.mp ht').1,hn,?_⟩
  intro g
  change 0 < wilsonPlaquetteAction (nonAbelianGaugeTransform g.val (z t).1.1) 2 0 0
  rw [wilsonPlaquetteAction_gauge_invariant g.val g.unitary,
    ← h.links (B := 0) rfl t, wilsonAction_embed hu, abelian_wilsonAction_eq_one_sub_cos]
  exact mul_pos (by norm_num) (sub_pos.mpr hb)

theorem same_layer (hu : normSq u = 1) (hq : q ≠ 0) (hc : Chiral c)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (hn : 1 < n 0) :
    ∃ (a : ℝ) (y z : ℝ → Phase n), 0 < a ∧
      LayerMotion hu c (wilsonEnergy q) q a y ∧
      LayerMotion hu c (capEnergy q) q a z ∧ y 0 = z 0 ∧
      ¬MaxwellPair hu c q 0 y ∧ MaxwellPair hu c q 0 z ∧
      (∀ t, halfBranch q (readA u 0 z t)) := by
  obtain ⟨a,ha,hs⟩ := small_amplitude hc.yukawa u q
    (join (n := n) u chargeLayer secondLayer)
  obtain ⟨y,hy⟩ := layer_motion hu (B1General.regular_wilson q)
    (B1Restrict.Gauge.wilson_invariant q) hq hc hv hn ha.ne' (wilson_gradient_zero hu hq)
  obtain ⟨z,hz⟩ := layer_motion hu (B1General.regular_cap q)
    (B1Restrict.Gauge.cap_invariant q) hq hc hv hn ha.ne' (cap_gradient_zero hu hq)
  have hc' : MaxwellPair hu c q 0 z := by
    apply hz.cap_small hq hc.yukawa rfl
    change capSmall u c.m c.r c.gY q
      (join u (a • chargeLayer) (a • secondLayer), 0, axisField u (axisLinks u 0))
    rwa [scale_join, axisField_axisLinks hu]
  refine ⟨a, y, z, ha, hy, hz, hy.start.trans hz.start.symm, ?_, hc',
    (hz.cap_maxwell_iff hq hc.yukawa (B := 0) rfl).mp hc'⟩
  intro hm
  obtain ⟨t,_,_,ht⟩ := hy.excited 1 one_pos
  have hb := (hy.wilson_maxwell_iff hq hc.yukawa (B := 0) rfl).mp hm t
  apply ht
  rw [face,hb]
  rfl


end SeedCore.V5.AxisF
