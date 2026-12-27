import SeedCore.V5.Green.B8Physical
import Mathlib.Analysis.Calculus.Deriv.Pow
import SeedCore.L6_VariantB



/-!
Long time estimate without exponential loss in T. The derivative of the
Maxwell flow is uniformly bounded, including for longitudinal data. The
potential itself can grow linearly. We therefore control every transported
one-step defect, including transport over arbitrarily large times.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

variable {ι κ : Type} [Fintype ι] [Fintype κ]


open NormedSpace

section ScalarSegment
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem increment {f g : ℝ → E} (hd : ∀ u, HasDerivAt f (g u) u) (t : ℝ)
    {C : ℝ} (h : ∀ u, |u| ≤ |t| → ‖g u‖ ≤ C) :
    ‖f t - f 0‖ ≤ |t| * C := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => f (t*s)) (f' := fun s : ℝ => t • g (t*s))
    (C := |t| * C) (fun s _ => by
      have hl := (hd (t*s)).scomp s ((hasDerivAt_id' s).const_mul t)
      rw [mul_one] at hl
      exact hl.hasDerivWithinAt)
  simp only [mul_one, mul_zero] at hh
  apply hh
  intro s hs
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _ (by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hs.2.le)) (abs_nonneg _)

end ScalarSegment

section Propagator
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def Speed (G : E →L[ℂ] E) (x : E) (b : ℝ) : Prop := ∀ u, ‖G (flow G u x)‖ ≤ b

theorem flow_shift (G : E →L[ℂ] E) (t s : ℝ) (x : E) :
    flow G t (flow G s x) = flow G (t+s) x := (flow_add G t s x).symm

omit [CompleteSpace E] in
theorem flow_map (G : E →L[ℂ] E) (t : ℝ) (x : E) :
    flow G t (G x) = G (flow G t x) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℂ] E)
  have hc : Commute (t • G) G := (Commute.refl G).smul_left t
  exact DFunLike.congr_fun hc.exp_left.eq x

omit [CompleteSpace E] in
theorem flow_diff (G : E →L[ℂ] E) (t : ℝ) (x y : E) :
    flow G t (x-y) = flow G t x - flow G t y := map_sub _ _ _

omit [CompleteSpace E] in
theorem flow_scale (G : E →L[ℂ] E) (t a : ℝ) (x : E) :
    flow G t (a • x) = a • flow G t x := (exp (t • G)).map_smul_of_tower _ _

omit [CompleteSpace E] in
theorem flow_quad (G : E →L[ℂ] E) (s t : ℝ) (x : E) :
    flow G s (quadratic G t x) = quadratic G t (flow G s x) := by
  have ha (u v : E) : flow G s (u+v) = flow G s u + flow G s v := map_add _ _ _
  rw [quadratic, quadratic, ha, ha, flow_scale, flow_scale, flow_map, flow_map, flow_map]

theorem stable_quadratic (G : E →L[ℂ] E) (x : E) {b g : ℝ} (hv : Speed G x b)
    (hg : ‖G‖ ≤ g) (t : ℝ) :
    ‖flow G t x - quadratic G t x‖ ≤ g^2 * |t|^3 * b := by
  have hg0 := (norm_nonneg _).trans hg
  have hb := (norm_nonneg _).trans (hv 0)
  have hop (y : E) : ‖G y‖ ≤ g * ‖y‖ :=
    (G.le_opNorm y).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have h₁ (u : ℝ) : ‖flow G u x - x‖ ≤ |u| * b := by
    simpa only [flow_zero] using increment (fun v => flow_deriv G v x) u (fun v _ => hv v)
  let r₂ := fun v : ℝ => flow G v x - (x + v • G x)
  have hr₂ (v : ℝ) : HasDerivAt r₂ (G (flow G v x - x)) v := by
    rw [map_sub]
    simpa only [one_smul] using! (flow_deriv G v x).fun_sub
      (((hasDerivAt_id' v).smul_const (G x)).const_add x)
  have h₂ (u : ℝ) : ‖r₂ u‖ ≤ |u| * (g * (|u| * b)) := by
    have hr : r₂ 0 = 0 := by simp [r₂]
    have h := increment hr₂ u (C := g * (|u| * b)) (fun v he => (hop _).trans <|
      mul_le_mul_of_nonneg_left ((h₁ v).trans (mul_le_mul_of_nonneg_right he hb)) hg0)
    rwa [hr, sub_zero] at h
  let r₃ := fun v : ℝ => flow G v x - quadratic G v x
  have hr₃ (v : ℝ) : HasDerivAt r₃ (G (r₂ v)) v := by
    have hs : HasDerivAt (fun w : ℝ => w^2/2) v v :=
      (((hasDerivAt_id' v).pow 2).div_const 2).congr_deriv (by norm_num)
    have hQ := ((((hasDerivAt_id' v).smul_const (G x)).const_add x).fun_add
      (hs.smul_const (G (G x))))
    unfold r₂
    rw [map_sub, map_add, G.map_smul_of_tower]
    simpa only [one_smul] using! (flow_deriv G v x).fun_sub hQ
  have h₃ := increment hr₃ t (C := g * (|t| * (g * (|t| * b)))) fun v he =>
    (hop _).trans (mul_le_mul_of_nonneg_left ((h₂ v).trans (by gcongr)) hg0)
  have hr : r₃ 0 = 0 := by simp [r₃,quadratic]
  rw [hr, sub_zero] at h₃
  exact h₃.trans_eq (by ring)

/-- Solving the exact equation after each local defect, in the *unbounded*
time variable s, makes the accumulated estimate linear in the time window. -/
def Transported (G : E →L[ℂ] E) (S : E → E) (t c : ℝ) : Prop :=
  ∀ x b, Speed G x b → ∀ s,
    ‖flow G s (S x) - flow G (s+t) x‖ ≤ c * |t|^3 * b

theorem transport_defect (G : E →L[ℂ] E) (S : E → E) {g t a : ℝ} (hg : ‖G‖ ≤ g)
    (h : ∀ x b, Speed G x b → ∀ s,
      ‖flow G s (S x - quadratic G t x)‖ ≤ a * |t|^3 * b) :
    Transported G S t (a + g^2) := by
  intro x b hv s
  have h₁ := h x b hv s
  rw [flow_diff, flow_quad] at h₁
  have h₂ := stable_quadratic G (flow G s x) (b := b)
    (fun u => by rw [flow_shift]; exact hv _) hg t
  rw [flow_shift, add_comm t s, norm_sub_rev] at h₂
  rw [add_mul, add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

omit [CompleteSpace E] in
theorem accumulated (G : E →L[ℂ] E) (S : E → E) {g t c b : ℝ}
    (hg : ‖G‖ ≤ g) (hc : 0 ≤ c) (h : Transported G S t c) (x : E) (hv : Speed G x b)
    (n : ℕ) (hn : 2 * g * n * c * |t|^3 ≤ 1) (s : ℝ) :
    ‖flow G s (S^[n] x) - flow G (s+n*t) x‖ ≤ 2 * n * c * |t|^3 * b := by
  have hg0 := (norm_nonneg _).trans hg
  have hb := (norm_nonneg _).trans (hv 0)
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have hp : 2 * g * n * c * |t|^3 ≤ 1 := by
      apply le_trans _ hn
      gcongr
      exact Nat.le_succ _
    have hi (u : ℝ) := ih hp u
    have hspeed : Speed G (S^[n] x) (2*b) := by
      intro u
      apply (norm_le_norm_sub_add _ (G (flow G (u+n*t) x))).trans
      rw [← map_sub, two_mul]
      refine add_le_add (((G.le_opNorm _).trans (mul_le_mul hg (hi u) (norm_nonneg _) hg0)).trans ?_)
        (hv _)
      rw [show g * (2 * n * c * |t|^3 * b) = (2 * g * n * c * |t|^3) * b by ring]
      exact mul_le_of_le_one_left hb hp
    rw [Function.iterate_succ_apply', Nat.cast_succ, show s + ((n:ℝ)+1)*t = s+t+n*t by ring]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (h _ _ hspeed s) (hi (s+t))).trans_eq (by ring))

omit [CompleteSpace E] in
theorem long_time (G : E →L[ℂ] E) (S : E → E) {g t c b T : ℝ}
    (hg : ‖G‖ ≤ g) (hc : 0 ≤ c) (h : Transported G S t c) (x : E) (hv : Speed G x b)
    (n : ℕ) (hn : n * |t| ≤ T) (hsmall : 2 * g * c * (T * t^2) ≤ 1) :
    ‖S^[n] x - flow G (n*t) x‖ ≤ 2 * c * b * (T * t^2) := by
  have hg0 := (norm_nonneg _).trans hg
  have hb := (norm_nonneg _).trans (hv 0)
  have h3 : n * |t|^3 ≤ T * t^2 := by
    rw [pow_succ, sq_abs, mul_comm (t^2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have hz : 2 * g * n * c * |t|^3 ≤ 1 :=
    (show 2 * g * n * c * |t|^3 = 2 * g * c * (n * |t|^3) by ring).trans_le
      ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans hsmall)
  have hacc := accumulated G S hg hc h x hv n hz 0
  rw [flow_zero, zero_add] at hacc
  exact hacc.trans ((show 2 * n * c * |t|^3 * b = 2 * c * b * (n * |t|^3) by ring).trans_le
    (mul_le_mul_of_nonneg_left h3 (by positivity)))

end Propagator

end SeedCore.V5.B8Time
end


/-!
Mode-dependent constants for long time bounds. The longitudinal projection
is never inverted. Hence the same proof covers p=0 and aliased modes.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

variable {ι κ : Type} [Fintype ι] [Fintype κ]


open NormedSpace

section CayleyShift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def cnLocal (g : ℝ) := g^2/4 + g^3/8 + g^2

theorem cn_cost_nonneg {g : ℝ} (hg : 0 ≤ g) : 0 ≤ cnLocal g := by
  unfold cnLocal
  positivity

theorem shift_cn (G : E →L[ℂ] E) {g b t : ℝ} (hg : ‖G‖ ≤ g) (hb : 0 ≤ b)
    (hs : ∀ x, G (G x) = (-b) • x) (ht : |t| ≤ 1) :
    Transported G (cayley G b t) t (cnLocal g) := by
  refine transport_defect G _ (a := g^2/4 + g^3/8) hg ?_
  intro x B hv s
  have hg0 := (norm_nonneg _).trans hg
  have hB := (norm_nonneg _).trans (hv s)
  have hop (y : E) : ‖G y‖ ≤ g * ‖y‖ :=
    (G.le_opNorm y).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have h3 : ‖flow G s (G (G (G x)))‖ ≤ g^2 * B := by
    rw [flow_map, flow_map, flow_map, sq, mul_assoc]
    exact (hop _).trans (mul_le_mul_of_nonneg_left ((hop _).trans
      (mul_le_mul_of_nonneg_left (hv s) hg0)) hg0)
  have h4 : ‖flow G s (G (G (G (G x))))‖ ≤ g^3 * B := by
    rw [flow_map, pow_succ', mul_assoc]
    exact (hop _).trans (mul_le_mul_of_nonneg_left h3 hg0)
  have hpow : |t|^4 ≤ |t|^3 := pow_le_pow_of_le_one (abs_nonneg t) ht (by decide)
  have hadd (y z : E) : flow G s (y+z) = flow G s y + flow G s z := map_add _ _ _
  let e := cayley G b t x - quadratic G t x
  calc
    ‖flow G s e‖ ≤ ‖(1+t^2*b/4) • flow G s e‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
    _ ≤ ‖(t^3/4) • flow G s (G (G (G x)))‖ +
        ‖(t^4/8) • flow G s (G (G (G (G x))))‖ := by
      unfold e
      rw [← flow_scale, cayley_remainder G hb hs, hadd, flow_scale, flow_scale]
      exact norm_add_le _ _
    _ ≤ |t|^3/4 * (g^2 * B) + |t|^3/8 * (g^3 * B) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (show (0:ℝ)<4 by norm_num),
        abs_of_pos (show (0:ℝ)<8 by norm_num)]
      gcongr
    _ = _ := by ring

end CayleyShift

theorem dirac_speed (m r : ℝ) (N : ℕ) (k : K) (x : DiracSpinor) :
    Speed (dMode m r N k) x (dSize m r k * (2 * ‖x‖)) := by
  intro u
  have hg := dSize_bound m r N k
  refine ((dMode m r N k).le_opNorm _).trans (mul_le_mul hg ?_ (norm_nonneg _)
    ((norm_nonneg _).trans hg))
  exact ((exp (u • dMode m r N k)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (dirac_exp_bound _ _ u) (norm_nonneg _))

/-- Uniform bound for ‖(−E, curl*curl A)‖. The free affine potential
may be arbitrarily large, so it must not be used on the right. -/
def speedCost (F : ℝ) := (1 + 2*F) * 3 * (1 + 2*F)

theorem speedCost_nonneg {F : ℝ} (hf : 0 ≤ F) : 0 ≤ speedCost F := by
  unfold speedCost
  positivity

theorem maxwell_speed (p : Y) {F : ℝ} (hp : ∀ a, |p a| ≤ F) (x : EM) :
    Speed (mGen p) x (speedCost F * ‖x‖) := by
  intro s
  have hf := (abs_nonneg _).trans (hp 0)
  let y := flow (mGen p) s x
  have ht : ‖transport p y‖ ≤ 3 * ((1+2*F) * ‖x‖) := by
    unfold y
    rw [field_flow]
    exact ((exp (s • ebGen p)).le_opNorm _).trans (mul_le_mul (eb_exp_bound p s)
      (transport_bound p x hp) (norm_nonneg _) (by norm_num))
  calc
    _ ≤ (1+2*F) * ‖transport p y‖ := by
      change ‖mGen p y‖ ≤ _
      rw [mGen_apply, mRhs, Prod.norm_def, max_le_iff, norm_neg, ← rotor_square, norm_neg]
      refine ⟨(norm_fst_le (transport p y)).trans ?_,(rotor_bound _ _ hp).trans ?_⟩
      · exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
      · exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (norm_snd_le (transport p y))
          (norm_nonneg _) (by positivity)
    _ ≤ (1+2*F) * (3 * ((1+2*F) * ‖x‖)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by unfold speedCost; ring

def yyLocal (g F : ℝ) := speedCost F * g / 4 + g^2

theorem yy_cost_nonneg {g F : ℝ} (hg : 0 ≤ g) (hf : 0 ≤ F) : 0 ≤ yyLocal g F := by
  unfold yyLocal speedCost
  positivity

theorem shift_yee (p : Y) {g F : ℝ} (hg : ‖mGen p‖ ≤ g) (hp : ∀ a, |p a| ≤ F) (t : ℝ) :
    Transported (mGen p) (mStep p t) t (yyLocal g F) := by
  refine transport_defect _ _ (a := speedCost F * g / 4) hg ?_
  intro x b hv s
  have hg0 := (norm_nonneg _).trans hg
  have hf := (abs_nonneg _).trans (hp 0)
  have hc := speedCost_nonneg hf
  have hb : ‖x.2‖ ≤ b := by
    have h := (norm_fst_le _).trans (hv 0)
    rwa [flow_zero, mGen_apply, mRhs, norm_neg] at h
  have hp' : ‖curlSq p x.2‖ ≤ g * b := by
    refine (norm_snd_le (mGen p (x.2,0))).trans (((mGen p).le_opNorm _).trans ?_)
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact mul_le_mul hg hb (norm_nonneg _) hg0
  let z : EM := (0, -curlSq p x.2)
  have hz : ‖z‖ ≤ g * b := by
    unfold z
    rwa [Prod.norm_def, norm_zero, norm_neg, max_eq_right (norm_nonneg _)]
  have he : mGen p z = (curlSq p x.2,0) := by
    simp [mGen_apply,mRhs,z,← rotor_square]
  have hid : mStep p t x - quadratic (mGen p) t x = (t^3/4) • mGen p z := by
    rw [m_remainder, he, Prod.smul_mk, smul_zero]
  rw [hid, flow_scale, flow_map, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (show (0:ℝ)<4 by norm_num)]
  exact (mul_le_mul_of_nonneg_left ((maxwell_speed p hp z s).trans
    (mul_le_mul_of_nonneg_left hz hc)) (by positivity : 0 ≤ |t|^3/4)).trans_eq (by ring)

def dUnit (m r : ℝ) (k : K) := 2 * dSize m r k * cnLocal (dSize m r k)
def mUnit (k : K) := 2 * mSize k * yyLocal (mSize k) ‖freq k‖
def dSlope (m r : ℝ) (k : K) (x : DiracSpinor) :=
  2 * cnLocal (dSize m r k) * (dSize m r k * (2 * ‖x‖))
def mDrift (k : K) (b : ℝ) :=
  2 * yyLocal (mSize k) ‖freq k‖ * (speedCost ‖freq k‖ * b)

theorem dirac_long (m r : ℝ) (N : ℕ) (k : K) (x : DiracSpinor) {t T : ℝ}
    (ht : |t| ≤ 1) (n : ℕ) (hn : n * |t| ≤ T) (hz : dUnit m r k * (T * t^2) ≤ 1) :
    ‖(dStep m r N k t)^[n] x - flow (dMode m r N k) (n * t) x‖ ≤
      dSlope m r k x * (T * t^2) := by
  have hg := dSize_bound m r N k
  exact long_time _ _ hg (cn_cost_nonneg ((norm_nonneg _).trans hg))
    (shift_cn _ hg (dFreq_nonneg m r N k) (d_square m r N k) ht)
    _ (dirac_speed m r N k x) n hn hz

theorem maxwell_long (N : ℕ) (k : K) (x : EM) {t T b : ℝ}
    (hx : ‖x‖ ≤ b) (n : ℕ) (hn : n * |t| ≤ T) (hz : mUnit k * (T * t^2) ≤ 1) :
    ‖(mStep (sim N k) t)^[n] x - flow (mMode N k) (n * t) x‖ ≤
      mDrift k b * (T * t^2) := by
  have hg := mSize_bound N k
  have hp (a : Fin 3) : |sim N k a| ≤ ‖freq k‖ := (m_sim_abs _ _ _).trans (m_freq_le k a)
  have hs : Speed (mMode N k) x (speedCost ‖freq k‖ * b) := fun s =>
    (maxwell_speed (sim N k) hp x s).trans
      (mul_le_mul_of_nonneg_left hx (speedCost_nonneg (norm_nonneg _)))
  exact long_time _ _ hg (yy_cost_nonneg ((norm_nonneg _).trans hg) (norm_nonneg _))
    (shift_yee _ hg hp t) _ hs n hn hz

end SeedCore.V5.B8Time
end


/-!
Accumulation on moving time windows. The restriction on T t² becomes
automatic when that product tends to zero, at every rate, because the
Fourier support is fixed independently of the grid.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

variable {ι κ : Type} [Fintype ι] [Fintype κ]


open Filter Topology

def Small (d : Data ι κ) (m r w : ℝ) : Prop :=
  (∀ i, dUnit m r (d.kd i) * w ≤ 1) ∧ (∀ i, mUnit (d.km i) * w ≤ 1)

theorem eventually_small (d : Data ι κ) (m r : ℝ) {z : ℕ → ℝ}
    (h : Tendsto z atTop (𝓝 0)) : ∀ᶠ N in atTop, Small d m r (z N) := by
  have he (c : ℝ) : ∀ᶠ N in atTop, c * z N ≤ 1 := by
    have hc : Tendsto (fun N => c * z N) atTop (𝓝 0) := by simpa using h.const_mul c
    exact (hc.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hv => hv.le
  exact (eventually_all.mpr fun i => he (dUnit m r (d.kd i))).and
    (eventually_all.mpr fun i => he (mUnit (d.km i)))

def longCost (d : Data ι κ) (m r : ℝ) (D : κ → ℝ) : ℝ :=
  max (∑ i, dSlope m r (d.kd i) (d.spin i)) (∑ i, mDrift (d.km i) (‖d.em i‖ + |D i|))

/-- The constant multiplying T t² has no T, N, or t dependence. -/
theorem accumulated_error (d : Data ι κ) (m r : ℝ) (N : ℕ) (v : κ → EM) (D : κ → ℝ)
    (h : ∀ i, ‖v i - d.em i‖ ≤ D i * meshH N^2) {t T : ℝ} (ht : |t| ≤ 1) (n : ℕ)
    (hn : n * |t| ≤ T) (hz : Small d m r (T*t^2)) (x : X N) :
    let a := discrete d m r N v t n
    let b := d.lattice m r N v (n*t / meshH N)
    dist (readState N a x) (readState N b x) ≤ longCost d m r D * (T*t^2) ∧
    dist (centeredRead N a x) (centeredRead N b x) ≤ longCost d m r D * (T*t^2) := by
  let c (i : κ) := mDrift (d.km i) (‖d.em i‖ + |D i|)
  let y := physCoord N x
  let w := fieldStep d N v t n
  let z := d.fieldN N v (n*t)
  have he (i : κ) : ‖w i - z i‖ ≤ c i * (T*t^2) :=
    maxwell_long N (d.km i) (v i) (corrected_size N _ _ _ (h i)) n hn (hz.2 i)
  have ha (a : Fin 3) := compare_links N d.km (fun i => (w i).1) (fun i => (z i).1)
    y a c (T*t^2) (fun i => (norm_fst_le (w i - z i)).trans (he i))
  have hb (a : Fin 3) := compare_links N d.km (fun i => (w i).2) (fun i => (z i).2)
    y a c (T*t^2) (fun i => (norm_snd_le (w i - z i)).trans (he i))
  have hs := spin_nonexpanding d.kd (psiStep d m r N t n) (d.psiN m r N (n*t)) y
    (fun i => dSlope m r (d.kd i) (d.spin i)) (T*t^2)
    (fun i => dirac_long m r N (d.kd i) (d.spin i) ht n hn (hz.1 i))
  have hT : 0 ≤ T := le_trans (by positivity) hn
  dsimp only
  rw [intertwining, read_pack, centered_pack, Data.lattice, read_grid, read_average, longCost,
    max_mul_of_nonneg _ _ (mul_nonneg hT (sq_nonneg t))]
  constructor
  · rw [Prod.dist_eq]
    exact max_le_max hs (pair_dist (fun a => (ha a).1) (fun a => (hb a).1))
  · rw [Prod.dist_eq]
    exact max_le_max hs (pair_dist (fun a => (ha a).2) (fun a => (hb a).2))

abbrev Reader := (N : ℕ) → State (uniformDims N) → X N → Sample
abbrev History := (N : ℕ) → ℕ → State (uniformDims N)

def TickWindow (T t : ℕ → ℝ) (read : Reader) (path : History) (g : ℝ → Y → Sample) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ n : ℕ, n * |t N| ≤ T N → ∀ x : X N,
    dist (read N (path N n) x) (g (n*t N) (physCoord N x)) < ε

def Read (center : Bool) : Reader := if center then centeredRead else readState

theorem growing_clock (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T t : ℕ → ℝ) (ht : ∀ᶠ N in atTop, |t N| ≤ 1)
    (hz : Tendsto (fun N => T N * t N^2) atTop (𝓝 0)) (center : Bool)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, n * |t N| ≤ T N → ∀ x : X N,
    dist (Read center N (discrete d m r N (v N) (t N) n) x)
      (Read center N (d.lattice m r N (v N) (n*t N / meshH N)) x) < ε := by
  have hc : Tendsto (fun N => longCost d m r D * (T N * t N^2)) atTop (𝓝 0) := by
    simpa using hz.const_mul (longCost d m r D)
  filter_upwards [h, ht, eventually_small d m r hz, hc.eventually (gt_mem_nhds he)]
    with N hN h1 hsmall he' n hn x
  have hb := accumulated_error d m r N (v N) D hN h1 n hn hsmall x
  cases center
  · exact hb.1.trans_lt he'
  · exact hb.2.trans_lt he'

theorem lift_window (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T t : ℕ → ℝ) (ht : ∀ᶠ N in atTop, |t N| ≤ 1)
    (hz : Tendsto (fun N => T N * t N^2) atTop (𝓝 0)) (center : Bool)
    (hw : Window T (Read center) (fun N => d.lattice m r N (v N)) (d.limit m)) :
    TickWindow T t (Read center) (fun N => discrete d m r N (v N) (t N)) (d.limit m) := by
  intro ε he
  obtain ⟨j,hj⟩ := hw (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop j, growing_clock d m r v D h T t ht hz center _ (half_pos he)]
    with N hN hc n hn x
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hc n hn x) (hj N hN (n*t N) (clock hn) x)).trans_eq (add_halves ε))

theorem growing_raw (d : Data ι κ) (m r : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T t : ℕ → ℝ) (ht : ∀ᶠ N in atTop, |t N| ≤ 1)
    (hz : Tendsto (fun N => T N * t N^2) atTop (𝓝 0))
    (hw : Tendsto (fun N => T N * meshH N) atTop (𝓝 0)) :
    TickWindow T t readState (fun N => discrete d m r N (v N) (t N)) (d.limit m) :=
  lift_window d m r v D h T t ht hz false (d.growing m r v D h T hw)

theorem growing_centered (d : Data ι κ) (m : ℝ) (v : ℕ → κ → EM) (D : κ → ℝ)
    (h : ∀ᶠ N in atTop, ∀ i, ‖v N i - d.em i‖ ≤ D i * meshH N^2)
    (T t : ℕ → ℝ) (ht : ∀ᶠ N in atTop, |t N| ≤ 1)
    (hz : Tendsto (fun N => T N * t N^2) atTop (𝓝 0))
    (hw : Tendsto (fun N => T N * meshH N^2) atTop (𝓝 0)) :
    TickWindow T t centeredRead (fun N => discrete d m 0 N (v N) (t N)) (d.limit m) :=
  lift_window d m 0 v D h T t ht hz true (d.growing_centered_zero m v D h T hw)

end SeedCore.V5.B8Time
end



/-!
Sharp window for the complete variant B data. The secular error from
unreconstructed links persists in the actual integrator, even when the time
steps are chosen independently at each resolution. A zero step has no later
observation times and is excluded explicitly from the converse.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

variable {ι κ : Type} [Fintype ι] [Fintype κ]


open Filter Topology
open SeedCore.L6_VariantB.Fourier.VariantB

def fullSteps (m r : ℝ) (t : ℕ → ℝ) : History :=
  fun N n => (strangStep1 (meshH N*m) r 0 (t N / meshH N))^[n]
    (sampledInitPsi N, sampledInitA N, sampledInitEB N)

theorem full_eq (m r : ℝ) (t : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (n : ℕ) :
    fullSteps m r t N n = discrete full m r N (emN N) (t N) n := by
  rw [fullSteps, ← path_init m r N, path, ite_eq_left hN]
  rfl

theorem full_gauss_iff (m r : ℝ) (t : ℕ → ℝ) (N n : ℕ) (bg : X N → ℝ) :
    gaussDW 0 bg (fullSteps m r t N n).1 (fullSteps m r t N n).2.2 = 0 ↔ N < 2 := by
  let z := (sampledInitPsi N, sampledInitA N, sampledInitEB N)
  have he := (invariants m r N (t N) z n).2.2 bg
  change gaussDW 0 bg ((splitStep m r N (t N))^[n] z).1
    ((splitStep m r N (t N))^[n] z).2.2 = 0 ↔ N < 2
  rw [he]
  exact free_gauss_grid_iff N (sampledInitPsi N) bg

theorem neutral_gauss (m r : ℝ) (N : ℕ) (t : ℝ) (n : ℕ) (bg : X N → ℝ) :
    let z := (strangStep1 (meshH N*m) r 0 (t / meshH N))^[n]
      (sampledInitPsi N, sampledInitA N, sampledInitE N)
    gaussDW 0 bg z.1 z.2.2 = 0 :=
  ((invariants m r N t (sampledInitPsi N, sampledInitA N, sampledInitE N) n).2.2 bg).trans
    (free_gauss_grid_transverse _ _ _)

theorem mesh_product (T t : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N)
    (ht : ∀ N, |t N| ≤ meshH N) (hw : Tendsto (fun N => T N * meshH N) atTop (𝓝 0)) :
    Tendsto (fun N => T N * t N^2) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
    (fun N => mul_nonneg (hT N) (sq_nonneg _)) ?_
  intro N
  refine mul_le_mul_of_nonneg_left ?_ (hT N)
  rw [← sq_abs]
  exact (pow_le_of_le_one (abs_nonneg _) ((ht N).trans (hle N)) (by decide)).trans (ht N)

theorem cut_product (T t : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N)
    (ht : ∀ N, |t N| ≤ meshH N) :
    Tendsto (fun N => min (T N) (meshH N)⁻¹ * t N^2) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro N
    exact mul_nonneg (le_min (hT N) (inv_nonneg.mpr (hpos N).le)) (sq_nonneg _)
  · intro N
    have hh := hpos N
    change min (T N) (meshH N)⁻¹ * t N^2 ≤ meshH N
    rw [← sq_abs (t N)]
    calc
      _ ≤ (meshH N)⁻¹ * meshH N^2 := mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (abs_nonneg _) (ht N) 2)
        (sq_nonneg _) (by positivity)
      _ = _ := by rw [sq, inv_mul_cancel_left₀ hh.ne']

theorem floor_cut {T d h ε : ℝ} (hT : 0 ≤ T) (hh : 0 < h) (hd : 0 < d)
    (hd1 : d ≤ 1) (he1 : ε ≤ 1) (hs : h < ε/2)
    (hz : ∀ n : ℕ, n * d ≤ min T h⁻¹ → n*d*(h/2) < ε/4) : T*h < ε := by
  let n := ⌊min T h⁻¹ / d⌋₊
  have hn : n * d ≤ min T h⁻¹ := (le_div_iff₀ hd).mp
    (Nat.floor_le (div_nonneg (le_min hT (inv_nonneg.mpr hh.le)) hd.le))
  have hl : min T h⁻¹ < (n+1 : ℝ) * d :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hmin : min T h⁻¹ * h < ε := by
    have ha := mul_lt_mul_of_pos_right hl hh
    have hb := mul_le_of_le_one_left hh.le hd1
    linarith [hz n hn]
  rw [min_mul_of_nonneg _ _ hh.le, inv_mul_cancel₀ hh.ne'] at hmin
  exact (min_lt_iff.mp hmin).resolve_right (not_lt.mpr he1)

theorem sharp_window (m r : ℝ) (T t : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N)
    (ht : ∀ N, 0 < |t N|) (hstep : ∀ N, |t N| ≤ meshH N) :
    TickWindow T t readState (fullSteps m r t) (full.limit m) ↔
      Tendsto (fun N => T N * meshH N) atTop (𝓝 0) := by
  have h1 : ∀ᶠ N in atTop, |t N| ≤ 1 :=
    Eventually.of_forall fun N => (hstep N).trans (hle N)
  have hb : ∀ᶠ N in atTop, ∀ i, ‖emN N i - full.em i‖ ≤ C * meshH N^2 :=
    (eventually_ge_atTop 7).mono fun N h => em_bound N h
  constructor
  · intro hw
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    let a := min ε 1
    have ha : 0 < a := lt_min he zero_lt_one
    have he8 : 0 < a/8 := by positivity
    have hc := growing_clock full m r emN (fun _ => C) hb (fun N => min (T N) (meshH N)⁻¹)
      t h1 (cut_product T t hT hstep) false (a/8) he8
    filter_upwards [eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds (half_pos ha)),
      hc, hw (a/8) he8] with N hN hδ htime hraw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hT N) (hpos N).le)]
    refine lt_of_lt_of_le (floor_cut (hT N) (hpos N) (ht N) ((hstep N).trans (hle N))
      (min_le_right _ _) hδ ?_) (min_le_left _ _)
    intro n hn
    have hl := path_distance_lower m r (n*t N) N hN
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), path, ite_eq_left hN] at hl
    have hr := hraw n (hn.trans (min_le_left _ _)) 0
    rw [full_eq m r t N hN] at hr
    exact hl.trans_lt ((dist_triangle _ _ _).trans_lt ((add_lt_add
      ((dist_comm _ _).trans_lt (htime n hn 0)) hr).trans_eq (by ring)))
  · intro hw ε he
    have hv := growing_raw full m r emN (fun _ => C) hb T t h1 (mesh_product T t hT hstep hw) hw ε he
    filter_upwards [eventually_ge_atTop 2, hv] with N hN h n hn x
    rw [full_eq m r t N hN]
    exact h n hn x

end SeedCore.V5.B8Time
end
